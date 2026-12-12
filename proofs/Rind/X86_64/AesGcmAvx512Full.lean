module
public import Rind.X86_64.AesGcmAvx512Tail
public import Rind.X86_64.AesGcmAvx512Rounds
public import Rind.X86_64.AesGcmAvx2Passes
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale
open rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr readW_writeW_apart inRegions_wr loop_run)

/-!
# A full AVX-512 tail vector

After the main loop, both AVX-512 kernels cipher and hash what remains a
whole 64-byte vector at a time: the counter lanes' last AES round, the
input XORed in and the result stored, and the four ciphertext blocks'
products with the powers at `r8` added to the three unreduced accumulators,
the first vector carrying the GHASH accumulator in.
-/

namespace rind.x86_64.aesgcmavx512asm

/-- A register's 512 bits are its four lanes. -/
theorem zmm_ofLanes (g : G) (r : XReg) : g.zmm r = ofLanes128 (g.zlane r) := by
  rw [zmm_lanes]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes128]
  simp only [BitVec.getLsbD_append]
  by_cases h0 : k < 128
  · simp [h0, hk, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; intro; omega
  by_cases h1 : k < 256
  · simp [h0, h1, hk, show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]
  by_cases h2 : k < 384
  · simp [h1, hk, show k / 128 = 2 by omega, show k % 128 = k - 256 by omega]; intro; omega
  · simp [h1, hk, show k / 128 = 3 by omega, show k % 128 = k - 256 - 128 by omega]; intro; omega

theorem vz_setMem (g : G) (M : Mem) (r : VReg) (i : Nat) : (setMem g M).vz r i = g.vz r i := by
  cases g; cases r <;> rfl

theorem setZH_mem (g : G) (r : HReg) (a b c d : Quad32) : (g.setZH r a b c d).mem = g.mem := by
  cases g; rfl

/-- The full tail vector's loads, store, and hashing inputs, before its products. -/
def fullInputs (ENC : Bool) : List Ins :=
  (if ENC then EncUpdate.vaesencLoopTailFullVec_1 else DecUpdate.vaesencLoopTailFullVec_1).take 7

set_option maxHeartbeats 800000 in
/-- A full tail vector finishes its four AES lanes, writes them XORed with
the input, and sets up the byte-reversed ciphertext, the accumulator XORed
into it, and the four powers from `r8` for the products. -/
theorem full_inputs (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 64)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 64)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 64)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let tab := s.vg.ea (m .r8 0)
    let input := s.vg.mem.readW src 512
    let lane := fun i => (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ lane128 input i
    let mem := s.vg.mem.writeW dst (ofLanes128 lane)
    let ct := if ENC then ofLanes128 lane else input
    ∃ out, execBlock I (fullInputs ENC) s = some (out, [.addr src, .addr dst, .addr tab]) ∧
      Keeps s out ∧ out.k = s.k ∧ out.vg.mem = mem ∧
      (∀ r ∉ [r0, r1, r30], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, out.vg.vz r0 i = reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i ∧
        out.vg.vz r30 i = lane128 (mem.readW tab 512) i := by
  intro src dst tab input lane mem ct
  obtain ⟨a, fin, ka, akm, amem, aframe, alane⟩ := last_round s
  have aea (r : Reg) : a.vg.ea (m r 0) = s.vg.ea (m r 0) := by simp only [State.ea, ka.gpr]
  -- The source vector.
  let b : S := { a with vg := Rind.X86_64.setZv a.vg r1 input }
  have hload : execBlock I [.vmovdqu8Load r1 (m .rdi 0)] a = some (b, [.addr src]) := by
    have l : a.vg.load512 (s.vg.ea (m .rdi 0)) = some input := by
      simp only [State.load512, ka.rd, ka.wr, hr, ite_true, amem, input, src]
    run_block [aea, l]
    rfl
  -- XOR it into the keystream.
  let c : S := { b with vg := (Rind.X86_64.ZVOp.bin .vpxord r0 r0 r1).exec b.vg }
  have hxor : execBlock I [.zv (.bin .vpxord r0 r0 r1)] b = some (c, []) := rfl
  have clane (i : Nat) (hi : i < 4) : c.vg.vz r0 i = lane i := by
    have l1 : b.vg.vz r1 i = lane128 input i := by
      interval_cases i <;> simp only [b, Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, lane128]
    have l0 : b.vg.vz r0 i = a.vg.vz r0 i := by
      simp (disch := reg_ne) only [b, Rind.X86_64.setZv, vz_set_ne]
    have hc : c.vg.vz r0 i = b.vg.vz r0 i ^^^ b.vg.vz r1 i := by
      interval_cases i <;> simp only [c, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3,
        zbin_pxord, eval_pxor]
    rw [hc, l0, l1, alane i hi]
  have cframe (r : VReg) (h₀ : r ≠ r0) (h₁ : r ≠ r1) (i : Nat) : c.vg.vz r i = s.vg.vz r i := by
    have : c.vg.vz r i = a.vg.vz r i := by
      simp (disch := reg_ne) only [c, b, Rind.X86_64.ZVOp.exec, Rind.X86_64.setZv, vz_set_ne]
    rw [this, aframe r h₀ i]
  -- Store the result.
  have result : c.vg.zmm .xmm0 = ofLanes128 lane := by
    rw [zmm_ofLanes]
    exact ofLanes128_ext _ _ clane
  let d : S := { c with vg := setMem c.vg mem }
  have hstore : execBlock I [.vmovdqu8Store (m .rsi 0) .xmm0] c = some (d, [.addr dst]) := by
    have cea : c.vg.ea (m .rsi 0) = dst := aea .rsi
    have st : c.vg.store512 dst (c.vg.zmm .xmm0) = some (setMem c.vg mem) := by
      rw [store512_of _ (by rw [show c.vg.wr = s.vg.wr from ka.wr]; exact hw), result]
      simp only [mem, show c.vg.mem = s.vg.mem from amem]
    run_block [cea, st]
    rfl
  have kab : Keeps a b := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have kbc : Keeps b c := ⟨rfl, zvexec_gpr _ _, zvexec_rd _ _, zvexec_wr _ _, zvexec_mxcsr _ _⟩
  have kcd : Keeps c d := ⟨rfl, gpr_setMem' _ _, rd_setMem' _ _, wr_setMem' _ _, mxcsr_setMem' _ _⟩
  have ksd := ka.trans (kab.trans (kbc.trans kcd))
  -- The powers for the four blocks.
  let e : S := { d with vg := Rind.X86_64.setZv d.vg r30 (mem.readW tab 512) }
  have hpow : execBlock I [.vmovdqu8Load r30 (m .r8 0)] d = some (e, [.addr tab]) := by
    have dea : d.vg.ea (m .r8 0) = s.vg.ea (m .r8 0) := by simp only [State.ea, ksd.gpr]
    have l : d.vg.load512 (s.vg.ea (m .r8 0)) = some (mem.readW tab 512) := by
      have hp' : InRegions (d.vg.rd ++ d.vg.wr) (s.vg.ea (m .r8 0)) 64 := by
        rw [ksd.rd, ksd.wr]; exact hp
      simp only [State.load512, hp', ite_true, d, mem_setMem']
      rfl
    run_block [dea, l]
    rfl
  -- Reverse the ciphertext's bytes and XOR in the accumulator.
  let src' : VReg := if ENC then r0 else r1
  have ect (i : Nat) (hi : i < 4) : e.vg.vz src' i = lane128 ct i := by
    have de : e.vg.vz src' i = c.vg.vz src' i := by
      cases ENC <;> simp (disch := reg_ne) only [src', e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem,
        Bool.false_eq_true, ite_false, ite_true]
    rw [de]
    cases ENC
    · simp only [src', Bool.false_eq_true, ite_false, ct]
      interval_cases i <;> simp only [c, b, Rind.X86_64.ZVOp.exec, Rind.X86_64.setZv, vz_set_ne _
        (show r1 ≠ r0 by decide), vz_set0, vz_set1, vz_set2, vz_set3, lane128]
    · simp only [src', ite_true, ct, clane i hi, lane128_ofLanes128 _ _ hi]
  let lane' := fun i => reverseBytesQuad32 (lane128 ct i)
  let f : S := { e with vg := e.vg.setVz r0 (lane' 0) (lane' 1) (lane' 2) (lane' 3) }
  have hshuf : execBlock I [.zv (.bin .vpshufb r0 src' r8)] e = some (f, []) := by
    have he8 (i : Nat) (hi : i < 4) : e.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128 := by
      simp (disch := reg_ne) only [e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
      rw [cframe r8 (by decide) (by decide), hb i hi]
    have shuf (x : Quad32) :
        ZBinOp.vpshufb.sse.eval x 0x000102030405060708090a0b0c0d0e0f#128 = reverseBytesQuad32 x :=
      vaes.pshufb_bswap x
    run_block
    simp only [f, Rind.X86_64.ZVOp.exec, he8 0 (by decide), he8 1 (by decide), he8 2 (by decide),
      he8 3 (by decide), shuf, ect 0 (by decide), ect 1 (by decide), ect 2 (by decide), ect 3 (by decide),
      lane']
  let term := fun i => lane' i ^^^ s.vg.vz r10 i
  let out : S := { f with vg := f.vg.setVz r0 (term 0) (term 1) (term 2) (term 3) }
  have hacc : execBlock I [.zv (.bin .vpxord r0 r0 r10)] f = some (out, []) := by
    have f10 (i : Nat) : f.vg.vz r10 i = s.vg.vz r10 i := by
      simp (disch := reg_ne) only [f, e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
      exact cframe r10 (by decide) (by decide) i
    run_block
    simp (disch := reg_ne) only [out, f, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3,
      zbin_pxord, eval_pxor, f10, term]
  have hcode : fullInputs ENC = [.zv (.bin .vaesenclast r0 r0 r14)] ++ [.vmovdqu8Load r1 (m .rdi 0)] ++
      [.zv (.bin .vpxord r0 r0 r1)] ++ [.vmovdqu8Store (m .rsi 0) .xmm0] ++ [.vmovdqu8Load r30 (m .r8 0)] ++
      [.zv (.bin .vpshufb r0 src' r8)] ++ [.zv (.bin .vpxord r0 r0 r10)] := by
    cases ENC <;> rfl
  have kdo : Keeps d out := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hcode]
  refine ⟨out, execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app
    (execBlock_app fin hload) hxor) hstore) hpow) hshuf) hacc, ka.trans (kab.trans (kbc.trans
    (kcd.trans kdo))), akm, ?_, ?_, ?_⟩
  · simp only [out, f, e, Rind.X86_64.setZv, State.setVz, setZ_mem, setZH_mem, d, mem_setMem']
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₃₀⟩ := hr
    simp (disch := reg_ne) only [out, f, e, Rind.X86_64.setZv, vz_set_ne, d, vz_setMem]
    exact cframe r h₀ h₁ i
  · intro i hi
    constructor
    · interval_cases i <;> simp only [out, vz_set0, vz_set1, vz_set2, vz_set3, term, lane']
    · simp (disch := reg_ne) only [out, f, vz_set_ne]
      interval_cases i <;> simp only [e, Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, lane128]

/-- The full tail vector's last instructions, after its products. -/
def fullAdvance : List Ins := EncUpdate.vaesencLoopTailFullVec_1.drop 14

theorem full_advance_blocks : fullAdvance = DecUpdate.vaesencLoopTailFullVec_1.drop 14 := rfl

/-- A full tail vector clears the accumulator, advances the table, source,
and destination by a vector, and compares what remains with a vector. -/
theorem full_advance (s : S) : ∃ out, execBlock I fullAdvance s = some (out, []) ∧
    out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
    out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
    (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
    out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
    out.lo = s.lo ∧ out.k = s.k ∧
    (∀ r ≠ r10, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧ (∀ i, out.vg.vz r10 i = 0) ∧
    I.eval (.vg .ae) out = some (decide (64 ≤ (s.vg.gpr .rdx - 64#64).toNat)) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [fullAdvance, EncUpdate.vaesencLoopTailFullVec_1, List.drop_succ_cons, List.drop_zero,
      readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, reduceCtorEq, ite_false, ite_true]; rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
      simp only [gpr_setReg, gpr_arithFlags, vexec_gpr, h₁, h₂, h₃, h₄, ite_false]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro r hr i
      change (VOp.exec (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10) s.vg).vz r i = s.vg.vz r i
      cases r with
      | lo x =>
        have hx : x ≠ .xmm10 := fun h => hr (by rw [h])
        simp (disch := reg_ne) only [State.vz, VOp.exec, VBinOp.sse, zlane_setV_ne]
      | hi x => rfl
    · intro i
      change (VOp.exec (.vbin .vpxor .l128 .xmm10 .xmm10 .xmm10) s.vg).vz r10 i = 0
      simp only [State.vz, VOp.exec, VBinOp.sse, eval_pxor, BitVec.xor_self, State.zlane, State.lane,
        State.setV, ite_true]
      split_ifs <;> simp
    · simp only [Rind.X86_64.eval, VG.X86_64.eval]
      change Option.map (fun b => !b) (some (decide ((s.vg.gpr .rdx - 64#64).toNat < 64))) = _
      simp only [Option.map_some, Option.some.injEq]
      simp

/-- One full tail vector: the AES output of four counter lanes XORed with
the input is written over the destination, and the GHASH products of the
ciphertext blocks, byte-reversed, with the four powers at `r8` are added to
the unreduced accumulators, the accumulator in `xmm10` folded into the
first lane and then cleared. -/
theorem full_vector (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 64)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 64)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 64)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let tab := s.vg.ea (m .r8 0)
    let input := s.vg.mem.readW src 512
    let lane := fun i => (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ lane128 input i
    let mem := s.vg.mem.writeW dst (ofLanes128 lane)
    let ct := if ENC then ofLanes128 lane else input
    ∃ out tr, execBlock I (if ENC then EncUpdate.vaesencLoopTailFullVec_1
        else DecUpdate.vaesencLoopTailFullVec_1) s = some (out, tr) ∧
      out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
      (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.k = s.k ∧
      (∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, r10, r30], ∀ i,
        out.vg.vz r i = s.vg.vz r i) ∧
      (∀ i, out.vg.vz r10 i = 0) ∧
      (∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i) (lane128 (mem.readW tab 512) i)) ∧
      I.eval (.vg .ae) out = some (decide (64 ≤ (s.vg.gpr .rdx - 64#64).toNat)) := by
  intro src dst tab input lane mem ct
  obtain ⟨a, ha, ka, akm, amem, aframe, alanes⟩ := full_inputs ENC s hr hw hp hb
  obtain ⟨b, hb', kb, bkm, bmem, bframe, btail⟩ := accumulate_tail a
  obtain ⟨out, ho, o8, odi, osi, odx, ogpr, omem, ord, owr, omx, olo, okm, oframe, o10, oeval⟩ :=
    full_advance b
  have hcode : (if ENC then EncUpdate.vaesencLoopTailFullVec_1 else DecUpdate.vaesencLoopTailFullVec_1) =
      fullInputs ENC ++ tailProducts ++ fullAdvance := by
    cases ENC <;> rfl
  have g : b.vg.gpr = s.vg.gpr := kb.gpr.trans ka.gpr
  rw [hcode]
  refine ⟨out, _, execBlock_app (execBlock_app ha hb') ho, by rw [o8, g], by rw [odi, g], by rw [osi, g],
    by rw [odx, g], fun r hr => by rw [ogpr r hr, g], by rw [omem, bmem, amem], by rw [ord, kb.rd, ka.rd],
    by rw [owr, kb.wr, ka.wr], by rw [omx, kb.mxcsr, ka.mxcsr], by rw [olo, kb.lo, ka.lo],
    by rw [okm, bkm, akm], ?_, o10, ?_, by rw [oeval, congrFun g .rdx]⟩
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₁₀, h₃₀⟩ := hr
    rw [oframe r h₁₀ i, bframe r (by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇]) i,
      aframe r (by simp [h₀, h₁, h₃₀]) i]
  · intro i hi
    have keep : reduceTail out.vg i = reduceTail b.vg i := by
      simp only [reduceTail, oframe r4 (by decide) i, oframe r5 (by decide) i, oframe r6 (by decide) i]
    have before : reduceTail a.vg i = reduceTail s.vg i := by
      simp only [reduceTail, aframe r4 (by decide) i, aframe r5 (by decide) i, aframe r6 (by decide) i]
    rw [keep, btail i hi, before, (alanes i hi).1, (alanes i hi).2]

/-! ## One pass of the full-vector loop -/

/-- A pass of either kernel's full-vector loop: the counter lanes, the
middle rounds, and `full_vector`. -/
def fullBody (ENC : Bool) : Prog I :=
  seqs [.block EncUpdate.cryptLoop1x, .loop (.block (roundBody false)) (.vg .ne),
    .block (if ENC then EncUpdate.vaesencLoopTailFullVec_1 else DecUpdate.vaesencLoopTailFullVec_1)]

theorem seq_inv {P Q : Prog I} {s s' : S} {t : List Leak} (h : Exec I (.seq P Q) s t s') :
    ∃ mid t₁ t₂, Exec I P s t₁ mid ∧ Exec I Q mid t₂ s' := by
  cases h with
  | seq h₁ h₂ => exact ⟨_, _, _, h₁, h₂⟩

theorem ea_zero (g : G) (r : Reg) : g.ea (m r 0) = g.gpr r := by simp [m, State.ea]

set_option maxHeartbeats 800000 in
/-- One pass of the full-vector loop ciphers the four blocks at `rdi` from
the counter lanes into `rsi` and adds their GHASH products with the powers
at `r8`, the accumulator in `xmm10` folded into the first. -/
theorem full_step (ENC : Bool) (s : S) (icb : Quad32) (j : Nat) (base : Addr)
    (alg : Algorithm) (kw : List (BitVec 32))
    (hbase : s.vg.gpr .rcx = base) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (hkey : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (hm : ∀ i < 4, s.vg.vz r8 i = counterMask)
    (hc : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32)
    (hk₀ : ∀ i < 4, s.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!)
    (hkf : ∀ i < 4, s.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 64)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 64)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 64) :
    let input := s.vg.mem.readW (s.vg.gpr .rdi) 512
    let result := ofLanes128 fun i =>
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + i))) ^^^ lane128 input i
    let mem := s.vg.mem.writeW (s.vg.gpr .rsi) result
    let ct := if ENC then result else input
    ∃ out tr, Exec I (fullBody ENC) s tr out ∧
      out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
      (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx, .rax] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.k = s.k ∧
      (∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, .lo .xmm9, r10, .lo .xmm12, r30], ∀ i,
        out.vg.vz r i = s.vg.vz r i) ∧
      (∀ i < 4, out.vg.vz (.lo .xmm12) i = inc32 icb (j + 4 + i)) ∧
      (∀ i, out.vg.vz r10 i = 0) ∧
      (∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i)
          (lane128 (mem.readW (s.vg.gpr .r8) 512) i)) ∧
      I.eval (.vg .ae) out = some (decide (64 ≤ (s.vg.gpr .rdx - 64#64).toNat)) := by
  intro input result mem ct
  obtain ⟨mid, aes, -, mg, mmem, mrd, mwr, mframe, mlanes, mctr, mks⟩ :=
    tail_rounds true s icb j base alg kw hbase hlast hread hkey hm hc hd hk₀ hkf
  simp only [tailRoundProgram, ↓reduceIte] at aes
  have ga (r : Reg) (h : r ≠ .rax) : mid.vg.gpr r = s.vg.gpr r := mg r h
  have mz (r : Reg) (h : r ≠ .rax) : mid.vg.ea (m r 0) = s.vg.gpr r := by rw [ea_zero, ga r h]
  have m8 (i : Nat) (hi : i < 4) : mid.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128 :=
    (mlanes .xmm8 (by decide) i).trans (hm i hi)
  obtain ⟨out, tv, hv, o8, odi, osi, odx, ogpr, omem, ord, owr, omx, olo, okm, oframe, o10, otail, oeval⟩ :=
    full_vector ENC mid (by rw [mz .rdi (by decide), mrd, mwr]; exact hr)
      (by rw [mz .rsi (by decide), mwr]; exact hw) (by rw [mz .r8 (by decide), mrd, mwr]; exact hp) m8
  have midLane (i : Nat) (hi : i < 4) :
      (subBytes (shiftRows (mid.vg.vz r0 i)) ^^^ mid.vg.vz r14 i) ^^^
        lane128 (mid.vg.mem.readW (mid.vg.ea (m .rdi 0)) 512) i =
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + i))) ^^^ lane128 input i := by
    rw [show mid.vg.vz r0 i = mid.vg.zlane .xmm0 i from rfl, show mid.vg.vz r14 i = mid.vg.zlane .xmm14 i from rfl,
      mks i hi, mz .rdi (by decide), mmem]
  have hres : ofLanes128 (fun i => (subBytes (shiftRows (mid.vg.vz r0 i)) ^^^ mid.vg.vz r14 i) ^^^
      lane128 (mid.vg.mem.readW (mid.vg.ea (m .rdi 0)) 512) i) = result := ofLanes128_ext _ _ midLane
  have hmem : mid.vg.mem.writeW (mid.vg.ea (m .rsi 0)) (ofLanes128 fun i =>
      (subBytes (shiftRows (mid.vg.vz r0 i)) ^^^ mid.vg.vz r14 i) ^^^
        lane128 (mid.vg.mem.readW (mid.vg.ea (m .rdi 0)) 512) i) = mem := by
    rw [hres, mz .rsi (by decide), mmem]
  have hframe (r : VReg) (hr0 : r ≠ r0) (hr9 : r ≠ .lo .xmm9) (hr12 : r ≠ .lo .xmm12) (i : Nat) :
      mid.vg.vz r i = s.vg.vz r i := by
    cases r with
    | lo x => exact mlanes x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact
        ⟨fun h => hr0 (by rw [h]), fun h => hr9 (by rw [h]), fun h => hr12 (by rw [h])⟩) i
    | hi x => exact vz_hi_of_frame mframe x i
  have mk : mid.k = s.k := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.2.1
  have mlo : mid.lo = s.lo := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.1
  have mmx : mid.vg.mxcsr = s.vg.mxcsr := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.2.2.1
  obtain ⟨_, _, _, e₁, e₂⟩ := seq_inv aes
  have rt (i : Nat) : reduceTail mid.vg i = reduceTail s.vg i := by
    simp only [reduceTail, hframe r4 (by decide) (by decide) (by decide) i,
      hframe r5 (by decide) (by decide) (by decide) i, hframe r6 (by decide) (by decide) (by decide) i]
  have hct : (if ENC then ofLanes128 (fun i => (subBytes (shiftRows (mid.vg.vz r0 i)) ^^^ mid.vg.vz r14 i) ^^^
      lane128 (mid.vg.mem.readW (mid.vg.ea (m .rdi 0)) 512) i)
      else mid.vg.mem.readW (mid.vg.ea (m .rdi 0)) 512) = ct := by
    cases ENC
    · simp only [Bool.false_eq_true, ite_false, ct, mz .rdi (by decide), mmem, input]
    · simp only [ite_true, ct, hres]
  refine ⟨out, _, Exec.seq e₁ (Exec.seq e₂ (Exec.block hv)), by rw [o8, ga .r8 (by decide)],
    by rw [odi, ga .rdi (by decide)], by rw [osi, ga .rsi (by decide)], by rw [odx, ga .rdx (by decide)],
    ?_, omem.trans hmem, by rw [ord, mrd], by rw [owr, mwr], omx.trans mmx, olo.trans mlo, okm.trans mk,
    ?_, ?_, o10, ?_, by rw [oeval, ga .rdx (by decide)]⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₈, hdi, hsi, hdx, hax⟩ := hr
    rw [ogpr r (by simp [h₈, hdi, hsi, hdx]), ga r hax]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₉, h₁₀, h₁₂, h₃₀⟩ := hr
    rw [oframe r (by simp [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₁₀, h₃₀]) i, hframe r h₀ h₉ h₁₂ i]
  · intro i hi
    rw [oframe _ (by decide) i]
    exact (mctr i hi).trans (by rw [ite_eq_left rfl])
  · intro i hi
    rw [otail i hi, rt, hframe r10 (by decide) (by decide) (by decide) i, hmem, mz .r8 (by decide), hct]

/-! ## The full-vector loop -/

/-- Memory after `t` full tail vectors written at `buf`. -/
def writeVectors (mem₀ : Mem) (buf : Addr) (f : Nat → BitVec 512) : Nat → Mem
  | 0 => mem₀
  | t + 1 => (writeVectors mem₀ buf f t).writeW (buf + BitVec.ofNat 64 (64 * t)) (f t)

/-- Reads at or above the vectors written are of the original memory. -/
theorem readW_writeVectors (mem₀ : Mem) (buf : Addr) (f : Nat → BitVec 512) (t o w : Nat)
    (ht : 64 * t ≤ o) (hw : 0 < w / 8) (ho : o + w / 8 ≤ 2 ^ 64) :
    (writeVectors mem₀ buf f t).readW (buf + BitVec.ofNat 64 o) w = mem₀.readW (buf + BitVec.ofNat 64 o) w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [writeVectors, readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho, ih (by omega)]

/-- The `u`th full tail vector's output: its blocks' GCTR from the counter
blocks `j + 4u` on. -/
def fullOut (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem) (buf : Addr)
    (u : Nat) : BitVec 512 :=
  ofLanes128 fun i => aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * u + i))) ^^^
    lane128 (mem₀.readW (buf + BitVec.ofNat 64 (64 * u)) 512) i

/-- The ciphertext of the `u`th full tail vector: its output when encrypting, its input when decrypting. -/
def fullCt (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem)
    (buf : Addr) (u : Nat) : BitVec 512 :=
  if ENC then fullOut alg kw icb j mem₀ buf u else mem₀.readW (buf + BitVec.ofNat 64 (64 * u)) 512

/-- Lane `i`'s product for the `u`th full tail vector: its byte-reversed
ciphertext block, the accumulator `acc` XORed into the first vector's, times
its power from the table at `tab`. -/
def fullTerm (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem)
    (buf tab : Addr) (acc : Nat → Quad32) (u i : Nat) : Quad32 :=
  mulModel (reverseBytesQuad32 (lane128 (fullCt ENC alg kw icb j mem₀ buf u) i) ^^^ (if u = 0 then acc i else 0))
    (lane128 (mem₀.readW (tab + BitVec.ofNat 64 (64 * u)) 512) i)

/-- What the full-vector loop reads from its start `s₀`, for `n` passes over
the buffer at `buf` with the powers at `tab`: the key schedule and the table
past the vectors written, and the constant lanes. -/
structure FullCtx (s₀ : S) (buf tab base : Addr) (alg : Algorithm) (kw : List (BitVec 32)) (n : Nat) : Prop where
  rcx : s₀.vg.gpr .rcx = base
  r11 : s₀.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s₀.vg.rd ++ s₀.vg.wr) (roundAddr base k) 16
  keyAt : ∀ k, 1 ≤ k → k < nr alg → s₀.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ 64 * n ≤ o ∧ o + 16 ≤ 2 ^ 64
  tabOff : ∃ o, tab = buf + BitVec.ofNat 64 o ∧ 64 * n ≤ o ∧ o + 64 * n ≤ 2 ^ 64
  room : 64 * n ≤ 2 ^ 64
  vecs : ∀ u < n, InRegions s₀.vg.wr (buf + BitVec.ofNat 64 (64 * u)) 64
  tabs : ∀ u < n, InRegions (s₀.vg.rd ++ s₀.vg.wr) (tab + BitVec.ofNat 64 (64 * u)) 64
  mask : ∀ i < 4, s₀.vg.vz r8 i = counterMask
  inc : ∀ i < 4, s₀.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32
  key0 : ∀ i < 4, s₀.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!
  keyN : ∀ i < 4, s₀.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!

/-- The state after `t` passes of the full-vector loop from `s₀`. -/
structure FullPass (ENC : Bool) (s₀ : S) (buf tab : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j t : Nat) (s : S) : Prop where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (64 * t)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (64 * t)
  r8 : s.vg.gpr .r8 = tab + BitVec.ofNat 64 (64 * t)
  rdx : s.vg.gpr .rdx = s₀.vg.gpr .rdx - BitVec.ofNat 64 (64 * t)
  gpr : ∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx, .rax] → s.vg.gpr r = s₀.vg.gpr r
  mem : s.vg.mem = writeVectors s₀.vg.mem buf (fullOut alg kw icb j s₀.vg.mem buf) t
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  k : s.k = s₀.k
  frame : ∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, .lo .xmm9, r10, .lo .xmm12, r30], ∀ i,
    s.vg.vz r i = s₀.vg.vz r i
  ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + 4 * t + i)
  acc : ∀ i, s.vg.vz r10 i = if t = 0 then s₀.vg.vz r10 i else 0
  tail : ∀ i < 4, reduceTail s.vg i = (List.range t).foldl
    (fun x u => x ^^^ fullTerm ENC alg kw icb j s₀.vg.mem buf tab (s₀.vg.vz r10) u i) (reduceTail s₀.vg i)

set_option maxHeartbeats 800000 in
/-- A pass of the full-vector loop takes the state after `t` passes to the
state after `t + 1`. -/
theorem full_pass (ENC : Bool) {s₀ : S} {buf tab base : Addr} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb : Quad32} {j n : Nat} (C : FullCtx s₀ buf tab base alg kw n) (t : Nat) (s : S)
    (hs : FullPass ENC s₀ buf tab alg kw icb j t s) (ht : t < n) :
    ∃ s' tr, Exec I (fullBody ENC) s tr s' ∧
      I.eval (.vg .ae) s' = some (decide (64 ≤ (s₀.vg.gpr .rdx - BitVec.ofNat 64 (64 * (t + 1))).toNat)) ∧
      FullPass ENC s₀ buf tab alg kw icb j (t + 1) s' := by
  obtain ⟨ot, htab, hot, hot'⟩ := C.tabOff
  have frame (r : VReg) (h : r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, .lo .xmm9, r10,
      .lo .xmm12, r30]) (i : Nat) : s.vg.vz r i = s₀.vg.vz r i := hs.frame r h i
  have keyMem (k : Nat) (h₁ : 1 ≤ k) (h₂ : k < nr alg) :
      s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]! := by
    obtain ⟨o, ho, hno, ho'⟩ := C.keyOff k h₁ h₂
    rw [hs.mem, ho, readW_writeVectors _ _ _ _ _ _ (by omega) (by decide) (by omega), ← ho, C.keyAt k h₁ h₂]
  obtain ⟨out, tr, hx, o8, odi, osi, odx, ogpr, omem, ord, owr, omx, olo, okm, oframe, octr, o10, otail, oeval⟩ :=
    full_step ENC s icb (j + 4 * t) base alg kw
      (by rw [hs.gpr .rcx (by decide), C.rcx]) (by rw [hs.gpr .r11 (by decide), C.r11])
      (fun k h₁ h₂ => by rw [hs.rd, hs.wr]; exact C.keyRegion k h₁ h₂) keyMem
      (fun i hi => (frame r8 (by decide) i).trans (C.mask i hi)) hs.ctr
      (fun i hi => (frame _ (by decide) i).trans (C.inc i hi))
      (fun i hi => (frame _ (by decide) i).trans (C.key0 i hi))
      (fun i hi => (frame r14 (by decide) i).trans (C.keyN i hi))
      (by rw [hs.rdi, hs.rd, hs.wr]; exact inRegions_wr (C.vecs t ht))
      (by rw [hs.rsi, hs.wr]; exact C.vecs t ht)
      (by rw [hs.r8, hs.rd, hs.wr]; exact C.tabs t ht)
  have adv (a : Addr) : a + BitVec.ofNat 64 (64 * t) + 64#64 = a + BitVec.ofNat 64 (64 * (t + 1)) := by
    bv_omega
  have hin : s.vg.mem.readW (s.vg.gpr .rdi) 512 = s₀.vg.mem.readW (buf + BitVec.ofNat 64 (64 * t)) 512 := by
    rw [hs.rdi, hs.mem, readW_writeVectors _ _ _ _ _ _ (Nat.le_refl _) (by decide) (by have := C.room; omega)]
  have addr : tab + BitVec.ofNat 64 (64 * t) = buf + BitVec.ofNat 64 (ot + 64 * t) := by
    rw [htab]; bv_omega
  have hpow : (s.vg.mem.writeW (s.vg.gpr .rsi) (fullOut alg kw icb j s₀.vg.mem buf t)).readW (s.vg.gpr .r8) 512 =
      s₀.vg.mem.readW (tab + BitVec.ofNat 64 (64 * t)) 512 := by
    rw [hs.r8, hs.rsi, hs.mem, addr, readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega)
      (by omega), readW_writeVectors _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  refine ⟨out, tr, hx, by rw [oeval, hs.rdx, BitVec.sub_sub, show BitVec.ofNat 64 (64 * t) + 64#64 =
      BitVec.ofNat 64 (64 * (t + 1)) by bv_omega], ?_⟩
  have hres : (ofLanes128 fun i => aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * t + i))) ^^^
      lane128 (s.vg.mem.readW (s.vg.gpr .rdi) 512) i) = fullOut alg kw icb j s₀.vg.mem buf t := by
    rw [hin]; rfl
  exact {
    rdi := by rw [odi, hs.rdi, adv]
    rsi := by rw [osi, hs.rsi, adv]
    r8 := by rw [o8, hs.r8, adv]
    rdx := by rw [odx, hs.rdx, BitVec.sub_sub, show BitVec.ofNat 64 (64 * t) + 64#64 =
      BitVec.ofNat 64 (64 * (t + 1)) by bv_omega]
    gpr := fun r hr => by
      rw [ogpr r hr, hs.gpr r hr]
    mem := by rw [omem, hres, hs.rsi, hs.mem]; rfl
    rd := ord.trans hs.rd
    wr := owr.trans hs.wr
    mxcsr := omx.trans hs.mxcsr
    lo := olo.trans hs.lo
    k := okm.trans hs.k
    frame := fun r hr i => (oframe r hr i).trans (hs.frame r hr i)
    ctr := fun i hi => by rw [octr i hi, show j + 4 * t + 4 + i = j + 4 * (t + 1) + i by omega]
    acc := fun i => by rw [o10, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    tail := fun i hi => by
      rw [otail i hi, hs.tail i hi, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hs.acc,
        hres, hpow]
      cases ENC <;> simp only [fullTerm, fullCt, Bool.false_eq_true, ite_false, ite_true, hin] }

/-- The full-vector loop's start: nothing written, the counter lanes at `j`. -/
theorem full_start (ENC : Bool) (s₀ : S) (buf tab : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j : Nat) (hdi : s₀.vg.gpr .rdi = buf) (hsi : s₀.vg.gpr .rsi = buf)
    (h8 : s₀.vg.gpr .r8 = tab) (hc : ∀ i < 4, s₀.vg.vz (.lo .xmm12) i = inc32 icb (j + i)) :
    FullPass ENC s₀ buf tab alg kw icb j 0 s₀ where
  rdi := by rw [hdi]; simp
  rsi := by rw [hsi]; simp
  r8 := by rw [h8]; simp
  rdx := by simp
  gpr _ _ := rfl
  mem := rfl
  rd := rfl
  wr := rfl
  mxcsr := rfl
  lo := rfl
  k := rfl
  frame _ _ _ := rfl
  ctr i hi := by rw [hc i hi, Nat.mul_zero, Nat.add_zero]
  acc _ := by simp
  tail _ _ := rfl

/-- The full-vector loop, entered with at least one whole vector left,
runs a pass for each and leaves fewer than 64 bytes. -/
theorem full_passes (ENC : Bool) {s₀ : S} {buf tab base : Addr} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb : Quad32} {j n : Nat} (C : FullCtx s₀ buf tab base alg kw n)
    (hn : n = (s₀.vg.gpr .rdx).toNat / 64) (h1 : 1 ≤ n) (hs₀ : FullPass ENC s₀ buf tab alg kw icb j 0 s₀) :
    ∃ s tr, Exec I (.loop (fullBody ENC) (.vg .ae)) s₀ tr s ∧ FullPass ENC s₀ buf tab alg kw icb j n s := by
  obtain ⟨s, tr, hx, hI⟩ := loop_run (FullPass ENC s₀ buf tab alg kw icb j) (fun t => t < n)
    (fun t => decide (64 ≤ (s₀.vg.gpr .rdx - BitVec.ofNat 64 (64 * (t + 1))).toNat))
    (fun t s hs ht => full_pass ENC C t s hs ht) (n - 1) 0 s₀ hs₀
    (fun i hi => by omega)
    (fun i hi => by simp only [decide_eq_true_eq, Nat.zero_add]; bv_omega)
    (by simp only [decide_eq_false_iff_not, not_le, Nat.zero_add]; bv_omega)
  exact ⟨s, tr, hx, by rwa [show 0 + (n - 1) + 1 = n by omega] at hI⟩
