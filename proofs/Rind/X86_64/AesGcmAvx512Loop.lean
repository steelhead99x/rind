module
public import Rind.X86_64.AesGcmAvx512Bulk
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr foldLane foldLane_xor evalRounds_add round_at inRegions_wr ea_congr
  shiftRows_subBytes)

/-!
# A pass of the AVX-512 kernels' main loop

Each pass of either AVX-512 kernel's main loop (`mainBody`) loads the four
input vectors it hashes when decrypting, prepares sixteen counter blocks,
runs the extra rounds AES-192 and AES-256 take from memory, the interleaved
part (`interleaved_run`) with the nine round keys held in registers, and the
last round, which XORs the input and stores over it. `main_body` proves the
pass: the sixteen blocks' GCTR output written in place, and GHASH from the
accumulator over the sixteen blocks `ghIn` names, the last ciphertext when
encrypting and the input when decrypting.
-/

namespace rind.x86_64.aesgcmavx512asm

/-- `cmp r10d, 24` on the key's length: below for AES-128, equal for AES-192. -/
theorem key_cmp (s : S) (alg : Algorithm) (h : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)) :
    ∃ out, execBlock I [.vg (.alu32 .cmp .r10 (.imm 24))] s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ (∀ r i, out.vg.vz r i = s.vg.vz r i) ∧
      I.eval .l out = some (decide (alg = .AES_128)) ∧
      (alg ≠ .AES_128 → I.eval (.vg .e) out = some (decide (alg = .AES_192))) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [execAlu32, readSrc32]
    rfl
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun r i => by cases r <;> rfl, ?_, ?_⟩
    · cases alg <;> simp [Rind.X86_64.eval, h, arithFlags, State.setFlags, nk, subOverflow] <;> decide
    · cases alg <;> simp [Rind.X86_64.eval, VG.X86_64.eval, h, arithFlags, State.setFlags, nk]

/-- The counter batch's vector instructions. -/
def counterOps : List ZV := counterBatch.filterMap zvOf

theorem counter_ops : counterBatch = counterOps.map .zv := by decide

theorem counter_dsts : ∀ op ∈ counterOps, zdst op ∈ [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm12] := by
  decide

/-- The counter batch, with what it leaves alone. -/
theorem counter_run (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 4, s.vg.vz r8 i = counterMask)
    (hc : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32)
    (hk : ∀ i < 4, s.vg.vz (.lo .xmm13) i = key) :
    ∃ out, execBlock I counterBatch s = some (out, []) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm12], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ i < 4, out.vg.vz (.lo .xmm12) i = inc32 icb (j + 16 + i)) ∧
      ∀ k < 4, ∀ i < 4, out.vg.vz (.lo counterRegs[k]!) i = reverseBytesQuad32 (inc32 icb (j + 4 * k + i)) ^^^ key := by
  obtain ⟨out, ho, ko, mo, c12, cl⟩ := bulk_counter_batch s icb j key hm hc hd hk
  have e : out = { s with vg := zrun counterOps s.vg } := by
    have h := ho
    rw [counter_ops, execBlock_zv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  refine ⟨out, ho, ko, mo, fun r hr i => ?_, c12, cl⟩
  rw [e]
  exact zrun_ne _ _ _ (fun op hop (h : zdst op = r) => hr (h ▸ counter_dsts op hop)) i

/-- `xmm9` broadcast from `k`. -/
def setKey (g : G) (k : Quad32) : G := g.setZ .xmm9 k k k k

theorem broadcast_run (s : S) (d : Int) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16) :
    execBlock I [.vg (.vbroadcasti32x4 .xmm9 (m .r11 d))] s =
      some ({ s with vg := setKey s.vg (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) }, [.addr (s.vg.ea (m .r11 d))]) := by
  have l : s.vg.load128 (s.vg.ea (m .r11 d)) = some (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) := by
    simp [State.load128, hr]
  run_block [l, setKey]

/-- A round of the counter vectors under the key at `r11 + d`. -/
def keyRound (d : Int) : List Ins := [.vg (.vbroadcasti32x4 .xmm9 (m .r11 d))] ++ (roundOps (.lo .xmm9)).map .zv

theorem key_round (s : S) (d : Int) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16) :
    ∃ out, execBlock I (keyRound d) s = some (out, [.addr (s.vg.ea (m .r11 d))]) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ .lo .xmm9 :: aesRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ j < 4, ∀ i < 4, out.vg.vz (.lo counterRegs[j]!) i =
        evalRound (s.vg.vz (.lo counterRegs[j]!) i) (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) := by
  let k := s.vg.mem.readW (s.vg.ea (m .r11 d)) 128
  let a : S := { s with vg := setKey s.vg k }
  have run := execBlock_app (broadcast_run s d hr) (execBlock_zv (roundOps (.lo .xmm9)) a)
  obtain ⟨f, l⟩ := round_ops (.lo .xmm9) (by decide) a.vg
  have ka : Keeps s a := ⟨rfl, setZ_gpr _ _ _ _ _ _, setZ_rd _ _ _ _ _ _, setZ_wr _ _ _ _ _ _,
    setZ_mxcsr _ _ _ _ _ _⟩
  have va (r : VReg) (hr : r ≠ .lo .xmm9) (i : Nat) : a.vg.vz r i = s.vg.vz r i := by
    cases r with
    | hi x => rfl
    | lo x => exact zlane_setZ_ne (g := s.vg) _ _ _ _ _ (fun h => hr (by rw [h]))
  have v9 (i : Nat) (hi : i < 4) : a.vg.vz (.lo .xmm9) i = k := by
    interval_cases i <;> simp only [a, setKey, State.vz, zlane_setZ_0, zlane_setZ_1, zlane_setZ_2, zlane_setZ_3]
  refine ⟨_, run, ka.trans (zrun_keeps _ a), (zrun_frame _ _).2.1.trans (setZ_mem _ _ _ _ _ _),
    fun r hr i => ?_, fun j hj i hi => ?_⟩
  · rw [f r (fun h => hr (List.mem_cons_of_mem _ h)) i, va r (fun h => hr (h ▸ List.mem_cons_self ..)) i]
  · rw [l j hj i hi, v9 i hi, va _ (by interval_cases j <;> decide) i]

theorem extra_rounds : EncUpdate.cryptLoop4x_2 = keyRound (-208) ++ keyRound (-192) ∧
    EncUpdate.aes192 = keyRound (-176) ++ keyRound (-160) := by decide

theorem key_rounds2 (s : S) (d₁ d₂ : Int) (h₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d₁)) 16)
    (h₂ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d₂)) 16) :
    ∃ out tr, execBlock I (keyRound d₁ ++ keyRound d₂) s = some (out, tr) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ .lo .xmm9 :: aesRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ j < 4, ∀ i < 4, out.vg.vz (.lo counterRegs[j]!) i =
        evalRound (evalRound (s.vg.vz (.lo counterRegs[j]!) i) (s.vg.mem.readW (s.vg.ea (m .r11 d₁)) 128))
          (s.vg.mem.readW (s.vg.ea (m .r11 d₂)) 128) := by
  obtain ⟨a, ha, ka, ma, fa, la⟩ := key_round s d₁ h₁
  have ea (d : Int) : a.vg.ea (m .r11 d) = s.vg.ea (m .r11 d) := by simp only [State.ea, ka.gpr]
  obtain ⟨b, hb, kb, mb, fb, lb⟩ := key_round a d₂ (by rw [ka.rd, ka.wr, ea]; exact h₂)
  refine ⟨b, _, execBlock_app ha hb, ka.trans kb, mb.trans ma, fun r hr i => (fb r hr i).trans (fa r hr i),
    fun j hj i hi => ?_⟩
  rw [lb j hj i hi, la j hj i hi, ea, ma]

/-- The rounds ahead of the nine interleaved ones: none for AES-128, two for
AES-192, and four for AES-256. -/
def roundPrefix : Prog I :=
  .ite .l (.block []) (seqs [.ite (.vg .e) (.block []) (.block EncUpdate.cryptLoop4x_2), .block EncUpdate.aes192])

theorem round_prefix (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hl : I.eval .l s = some (decide (alg = .AES_128)))
    (he : alg ≠ .AES_128 → I.eval (.vg .e) s = some (decide (alg = .AES_192)))
    (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = ks[k]!) :
    ∃ out tr, Exec I roundPrefix s tr out ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ .lo .xmm9 :: aesRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ j < 4, ∀ i < 4, out.vg.vz (.lo counterRegs[j]!) i =
        evalRounds (s.vg.vz (.lo counterRegs[j]!) i) ks (nr alg - 10) := by
  have at_ (g : G) (h : g.gpr .r11 = roundAddr base (nr alg)) (k : Nat) (d : Int) (hd : d = -(16 * k : Int))
      (hk : k ≤ nr alg) : g.ea (m .r11 d) = roundAddr base (nr alg - k) :=
    round_at g base _ k d hd hk (by cases alg <;> decide) h
  cases alg with
  | AES_128 =>
    exact ⟨s, _, Exec.iteT hl (Exec.block rfl), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | AES_192 =>
    have e₁ : s.vg.ea (m .r11 (-176)) = roundAddr base 1 := at_ s.vg hlast 11 (-176) (by decide) (by decide)
    have e₂ : s.vg.ea (m .r11 (-160)) = roundAddr base 2 := at_ s.vg hlast 10 (-160) (by decide) (by decide)
    obtain ⟨out, tr, ho, ko, mo, fo, lo⟩ := key_rounds2 s (-176) (-160)
      (by rw [e₁]; exact keyRegion 1 (by decide) (by decide)) (by rw [e₂]; exact keyRegion 2 (by decide) (by decide))
    rw [← extra_rounds.2] at ho
    refine ⟨out, _, Exec.iteF hl (Exec.seq (Exec.iteT (he (by decide)) (Exec.block rfl)) (Exec.block ho)),
      ko, mo, fo, fun j hj i hi => ?_⟩
    rw [lo j hj i hi, e₁, e₂, keyAt 1 (by decide) (by decide), keyAt 2 (by decide) (by decide)]
    rfl
  | AES_256 =>
    have e₁ : s.vg.ea (m .r11 (-208)) = roundAddr base 1 := at_ s.vg hlast 13 (-208) (by decide) (by decide)
    have e₂ : s.vg.ea (m .r11 (-192)) = roundAddr base 2 := at_ s.vg hlast 12 (-192) (by decide) (by decide)
    obtain ⟨a, ta, ha, ka, ma, fa, la⟩ := key_rounds2 s (-208) (-192)
      (by rw [e₁]; exact keyRegion 1 (by decide) (by decide)) (by rw [e₂]; exact keyRegion 2 (by decide) (by decide))
    rw [← extra_rounds.1] at ha
    have e₃ : a.vg.ea (m .r11 (-176)) = roundAddr base 3 :=
      at_ a.vg (by rw [ka.gpr]; exact hlast) 11 (-176) (by decide) (by decide)
    have e₄ : a.vg.ea (m .r11 (-160)) = roundAddr base 4 :=
      at_ a.vg (by rw [ka.gpr]; exact hlast) 10 (-160) (by decide) (by decide)
    obtain ⟨out, tr, ho, ko, mo, fo, lo⟩ := key_rounds2 a (-176) (-160)
      (by rw [e₃, ka.rd, ka.wr]; exact keyRegion 3 (by decide) (by decide))
      (by rw [e₄, ka.rd, ka.wr]; exact keyRegion 4 (by decide) (by decide))
    rw [← extra_rounds.2] at ho
    refine ⟨out, _, Exec.iteF hl (Exec.seq (Exec.iteF (he (by decide)) (Exec.block ha)) (Exec.block ho)),
      ka.trans ko, mo.trans ma, fun r hr i => (fo r hr i).trans (fa r hr i), fun j hj i hi => ?_⟩
    rw [lo j hj i hi, la j hj i hi, e₁, e₂, e₃, e₄, ma, keyAt 1 (by decide) (by decide),
      keyAt 2 (by decide) (by decide), keyAt 3 (by decide) (by decide), keyAt 4 (by decide) (by decide)]
    rfl

/-- The nine interleaved rounds finish the middle rounds, given the round
keys `keyRegs` hold. -/
theorem key_regs_rounds (g : G) (alg : Algorithm) (ks : List Quad32) (i : Nat)
    (hkeys : ∀ t < 9, g.vz (keyRegs.getD t r0) i = ks[nr alg - 9 + t]!) (x : Quad32) :
    keyRegs.foldl (fun y k => evalRound y (g.vz k i)) (evalRounds x ks (nr alg - 10)) =
      evalRounds x ks (nr alg - 1) := by
  have hn : 10 ≤ nr alg := by cases alg <;> decide
  have e : keyRegs = (List.range 9).map fun t => keyRegs.getD t r0 := by decide
  rw [e, List.foldl_map, show nr alg - 1 = nr alg - 10 + 9 by omega, evalRounds_add]
  apply List.foldl_ext
  intro y t ht
  rw [List.mem_range] at ht
  rw [hkeys t ht, show nr alg - 9 + t = nr alg - 10 + t + 1 by omega]

/-- The decrypting kernel's loads of the four input vectors it hashes. -/
def decLoads : List Ins := DecUpdate.cryptLoop4x.take 4

/-- The loads ahead of either kernel's counter batch: the decrypting kernel's input. -/
def loads (ENC : Bool) : List Ins := if ENC then [] else decLoads

/-- What a pass hashes from vector `v`'s lane `i`: the encrypting kernel's
last ciphertext, in its registers, or the decrypting kernel's input. -/
def ghIn (ENC : Bool) (g : G) (v i : Nat) : Quad32 :=
  if ENC then g.vz (.lo cipherRegs[v]!) i else lane128 (g.mem.readW (g.ea (m .rdi (vectorOffset v))) 512) i

theorem loads_run (ENC : Bool) (s : S)
    (hr : ∀ v < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (vectorOffset v))) 64) :
    ∃ out tr, execBlock I (loads ENC) s = some (out, tr) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ cipherRegs.map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ v < 4, ∀ i < 4, out.vg.vz (.lo cipherRegs[v]!) i = ghIn ENC s.vg v i := by
  cases ENC with
  | true => exact ⟨s, [], rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | false =>
    have l (v : Nat) (hv : v < 4) : s.vg.load512 (s.vg.ea (m .rdi (vectorOffset v))) =
        some (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset v))) 512) := by simp [State.load512, hr v hv]
    have l0 := l 0 (by decide)
    have l1 := l 1 (by decide)
    have l2 := l 2 (by decide)
    have l3 := l 3 (by decide)
    change s.vg.load512 (s.vg.ea (m .rdi 0)) = some (s.vg.mem.readW (s.vg.ea (m .rdi 0)) 512) at l0
    change s.vg.load512 (s.vg.ea (m .rdi 64)) = some (s.vg.mem.readW (s.vg.ea (m .rdi 64)) 512) at l1
    change s.vg.load512 (s.vg.ea (m .rdi 128)) = some (s.vg.mem.readW (s.vg.ea (m .rdi 128)) 512) at l2
    change s.vg.load512 (s.vg.ea (m .rdi 192)) = some (s.vg.mem.readW (s.vg.ea (m .rdi 192)) 512) at l3
    have ea (g : G) (r : VReg) (x : BitVec 512) (p : MemOp) : (Rind.X86_64.setZv g r x).ea p = g.ea p := by
      cases r <;> rfl
    have step (g : G) (r : VReg) (x : BitVec 512) (p : Addr) :
        (Rind.X86_64.setZv g r x).load512 p = g.load512 p := by cases r <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    pick_goal 3
    · run_block [loads, decLoads, DecUpdate.cryptLoop4x, List.take_succ_cons, List.take_zero, ea, step, l0, l1, l2,
        l3, Bool.false_eq_true, ite_false]
      rfl
    · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro r hr i
        simp only [cipherRegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or] at hr
        obtain ⟨h4, h5, h6, h7⟩ := hr
        simp (disch := reg_ne) only [Rind.X86_64.setZv, vz_set_ne]
      · intro v hv i hi
        interval_cases v <;> interval_cases i <;>
          simp (disch := reg_ne) only [Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, vz_set_ne, lane128,
            ghIn, cipherRegs, List.getElem!_cons_zero, List.getElem!_cons_succ, Bool.false_eq_true, ite_false,
            vectorOffset] <;> rfl

theorem eval_ae (s : S) (x : Bool) (h : I.eval (.vg .b) s = some x) : I.eval (.vg .ae) s = some (!x) := by
  simp only [Rind.X86_64.eval, VG.X86_64.eval] at h ⊢
  rw [h]
  rfl

/-- The last round, stores, and pointer updates of a pass, in place. -/
theorem finish_run (s : S) (hio : s.vg.gpr .rsi = s.vg.gpr .rdi)
    (hw : ∀ v < 4, InRegions s.vg.wr (s.vg.ea (m .rdi (vectorOffset v))) 64) :
    ∃ out tr, execBlock I EncUpdate.vaesencLoopFirst4Vecs_1 s = some (out, tr) ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 256#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 256#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 256#64 ∧ (∀ r ∉ [Reg.rdi, .rsi, .rdx], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ cipherRegs.map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ v < 4, ∀ i < 4, out.vg.vz (.lo cipherRegs[v]!) i =
        (subBytes (shiftRows (s.vg.vz (.lo counterRegs[v]!) i)) ^^^ s.vg.vz r14 i) ^^^
          lane128 (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset v))) 512) i) ∧
      out.vg.mem = (List.range 4).foldl (fun mem v =>
        mem.writeW (s.vg.ea (m .rdi (vectorOffset v))) (ofLanes128 fun i => out.vg.vz (.lo cipherRegs[v]!) i))
          s.vg.mem ∧
      I.eval (.vg .ae) out = some (decide (256 ≤ (s.vg.gpr .rdx - 256#64).toNat)) := by
  have dst (d : Int) : s.vg.ea (m .rsi d) = s.vg.ea (m .rdi d) := by simp only [State.ea, m, hio]
  obtain ⟨b, hb, kb, vb, lb, mb⟩ := first_bulk_cipher s (fun v hv => inRegions_wr (hw v hv))
    (fun v hv => by rw [dst]; exact hw v hv)
  obtain ⟨out, ho, di, si, dx, go, mo, rdo, wro, mxo, loo, vo, eo⟩ := first_bulk_advance b
  have run := execBlock_app hb ho
  rw [List.take_append_drop] at run
  rw [kb.gpr] at di si dx
  refine ⟨out, _, run, di, si, dx, fun r hr => by rw [go r hr, kb.gpr], rdo.trans kb.rd, wro.trans kb.wr,
    mxo.trans kb.mxcsr, loo.trans kb.lo, fun r hr i => by rw [vo, vb r hr], fun v hv i hi => ?_, ?_, ?_⟩
  · rw [vo]
    exact lb v hv i hi
  · have hz (r : XReg) : b.vg.zmm r = ofLanes128 fun i => out.vg.vz (.lo r) i := by
      rw [zmm_ofLanes]
      exact congrArg ofLanes128 (funext fun i => (vo (.lo r) i).symm)
    rw [mo, mb]
    simp only [dst, hz]
  · rw [eval_ae out _ eo, dx]
    simp

/-- The registers a pass writes. -/
def bodyRegs : List VReg :=
  [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm4, .lo .xmm5, .lo .xmm6, .lo .xmm7, .lo .xmm9, .lo .xmm10,
    .lo .xmm12, .hi .xmm24, .hi .xmm25, .hi .xmm26]

/-- The GHASH data registers, in order. -/
def dataRegs : List VReg := [r4, r5, r6, r7]

/-- The registers holding the sixteen powers, four to each. -/
def powRegs : List VReg := [.hi .xmm27, .hi .xmm28, .hi .xmm29, r30]

theorem ghashSum_poly (g : G) (h c : Quad32) (acc₀ : g.vz r10 0 = c) (acc : ∀ i, 1 ≤ i → i < 4 → g.vz r10 i = 0)
    (powers : ∀ k < 16, g.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k)) :
    toPoly (ghashSum g) = ghashPoly (toPoly h) (toPoly c)
      ((List.range 16).map fun k => toPoly (reverseBytesQuad32 (g.vz (dataRegs.getD (k / 4) r0) (k % 4)))) := by
  rw [← tail_ghash h c _ 16 (by decide)]
  have e : ((List.range 16).map fun k => toPoly (mulModel
      (reverseBytesQuad32 (g.vz (dataRegs.getD (k / 4) r0) (k % 4)) ^^^ (if k = 0 then c else 0)) (pz h (16 - k)))) =
      (List.range 16).map fun k => toPoly (mulModel
        (reverseBytesQuad32 (g.vz (dataRegs.getD (k / 4) r0) (k % 4)) ^^^ (if k / 4 = 0 then g.vz r10 (k % 4) else 0))
        (g.vz (powRegs.getD (k / 4) r0) (k % 4))) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have ha : (if k = 0 then c else 0) = (if k / 4 = 0 then g.vz r10 (k % 4) else 0) := by
      by_cases h0 : k = 0
      · subst h0; simp [acc₀]
      · by_cases h4 : k / 4 = 0
        · rw [ite_eq_right h0, ite_eq_left h4, acc _ (by omega) (by omega)]
        · rw [ite_eq_right h0, ite_eq_right h4]
    rw [powers k hk, ha]
  rw [e]
  have x0 (y : Quad32) : y ^^^ 0 = y := by simp
  simp only [ghashSum, ghashLane, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, toPoly_xor, Nat.reduceDiv,
    Nat.reduceMod, dataRegs, powRegs, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff, ite_true,
    ite_false, x0]
  ring

/-- A pass of either kernel's main loop. -/
def mainBody (ENC : Bool) : Prog I :=
  seqs [.block (if ENC then EncUpdate.cryptLoop4x else DecUpdate.cryptLoop4x), roundPrefix,
    .block (if ENC then EncUpdate.aes128 else DecUpdate.aes128)]

theorem crypt_loop (ENC : Bool) : (if ENC then EncUpdate.cryptLoop4x else DecUpdate.cryptLoop4x) =
    loads ENC ++ counterBatch ++ [.vg (.alu32 .cmp .r10 (.imm 24))] := by
  cases ENC <;> decide

theorem aes128_split (ENC : Bool) : (if ENC then EncUpdate.aes128 else DecUpdate.aes128) =
    interleaved ++ EncUpdate.vaesencLoopFirst4Vecs_1 := by
  cases ENC
  · show DecUpdate.aes128 = _
    rw [dec_aes128]; exact aes128_eq
  · exact aes128_eq

theorem pow_regs (v : Nat) (hv : v < 4) : powRegs.getD v r0 ∉ bodyRegs := by
  interval_cases v <;> decide

theorem sub_cipher : cipherRegs.map .lo ⊆ bodyRegs := by decide
theorem sub_counter : [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm12] ⊆ bodyRegs := by decide
theorem sub_prefix : .lo .xmm9 :: aesRegs ⊆ bodyRegs := by decide
theorem sub_inter : aesRegs ++ ghashRegs ⊆ bodyRegs := by decide

/-- Block `k` of a pass's sixteen is lane `k % 4` of vector `k / 4`. -/
theorem data_reg (v : Nat) (hv : v < 4) : dataRegs.getD v r0 = .lo cipherRegs[v]! := by
  interval_cases v <;> rfl

set_option maxHeartbeats 1600000 in
/-- One pass of either AVX-512 kernel's main loop: it ciphers the sixteen
counter blocks from `j` over the 256 bytes at `rdi`, in place, and folds the
sixteen blocks `ghIn` names into GHASH, comparing what remains with 256. -/
theorem main_body (ENC : Bool) (s : S) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j : Nat) (h c : Quad32)
    (hr10 : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg))
    (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keys : ∀ t < 9, ∀ i < 4, s.vg.vz (keyRegs.getD t r0) i = (keyToRoundKeys alg kw)[nr alg - 9 + t]!)
    (key0 : ∀ i < 4, s.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!)
    (keyN : ∀ i < 4, s.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!)
    (mask : ∀ i < 4, s.vg.vz r8 i = counterMask) (poly : ∀ i < 4, s.vg.vz r31 i = gfv)
    (inc : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32)
    (ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + i))
    (hio : s.vg.gpr .rsi = s.vg.gpr .rdi)
    (hw : ∀ v < 4, InRegions s.vg.wr (s.vg.ea (m .rdi (vectorOffset v))) 64)
    (acc₀ : s.vg.vz r10 0 = c) (acc : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0)
    (powers : ∀ k < 16, s.vg.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k)) :
    ∃ out tr, Exec I (mainBody ENC) s tr out ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 256#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 256#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 256#64 ∧ (∀ r ∉ [Reg.rdi, .rsi, .rdx], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ bodyRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ i < 4, out.vg.vz (.lo .xmm12) i = inc32 icb (j + 16 + i)) ∧
      toPoly (out.vg.vz r10 0) = ghashPoly (toPoly h) (toPoly c)
        ((List.range 16).map fun k => toPoly (reverseBytesQuad32 (ghIn ENC s.vg (k / 4) (k % 4)))) ∧
      (∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0) ∧
      (∀ v < 4, ∀ i < 4, out.vg.vz (.lo cipherRegs[v]!) i =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * v + i))) ^^^
          lane128 (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset v))) 512) i) ∧
      out.vg.mem = (List.range 4).foldl (fun mem v =>
        mem.writeW (s.vg.ea (m .rdi (vectorOffset v))) (ofLanes128 fun i => out.vg.vz (.lo cipherRegs[v]!) i))
          s.vg.mem ∧
      I.eval (.vg .ae) out = some (decide (256 ≤ (s.vg.gpr .rdx - 256#64).toNat)) := by
  obtain ⟨d, td, hd, kd, md, fd, ld⟩ := loads_run ENC s (fun v hv => inRegions_wr (hw v hv))
  have vd (r : VReg) (hr : r ∉ bodyRegs) (i : Nat) : d.vg.vz r i = s.vg.vz r i :=
    fd r (fun h => hr (sub_cipher h)) i
  obtain ⟨a, ha, ka, ma, fa, ca, la⟩ := counter_run d icb j _
    (fun i hi => (vd r8 (by decide) i).trans (mask i hi))
    (fun i hi => (fd _ (by decide) i).trans (ctr i hi))
    (fun i hi => (vd _ (by decide) i).trans (inc i hi))
    (fun i hi => (vd _ (by decide) i).trans (key0 i hi))
  obtain ⟨a', ha', ka', ma', fa', hl, he⟩ := key_cmp a alg (by rw [ka.gpr, kd.gpr]; exact hr10)
  have hcrypt : execBlock I (if ENC then EncUpdate.cryptLoop4x else DecUpdate.cryptLoop4x) s =
      some (a', td ++ [] ++ []) := by
    rw [crypt_loop]; exact execBlock_app (execBlock_app hd ha) ha'
  have k2 := kd.trans (ka.trans ka')
  have m2 : a'.vg.mem = s.vg.mem := ma'.trans (ma.trans md)
  obtain ⟨p, tp, hp, kp, mp, fp, lp⟩ := round_prefix a' base alg (keyToRoundKeys alg kw) hl he
    (by rw [k2.gpr]; exact hr11) (fun k h₁ h₂ => by rw [k2.rd, k2.wr]; exact keyRegion k h₁ h₂)
    (fun k h₁ h₂ => by rw [m2]; exact keyAt k h₁ h₂)
  have kp2 := k2.trans kp
  have mp2 : p.vg.mem = s.vg.mem := mp.trans m2
  have vp (r : VReg) (hr : r ∉ bodyRegs) (i : Nat) : p.vg.vz r i = s.vg.vz r i := by
    rw [fp r (fun h => hr (sub_prefix h)) i, fa' r i, fa r (fun h => hr (sub_counter h)) i, vd r hr i]
  have pdata (v : Nat) (hv : v < 4) (i : Nat) (hi : i < 4) : p.vg.vz (.lo cipherRegs[v]!) i = ghIn ENC s.vg v i := by
    rw [fp _ (by interval_cases v <;> decide) i, fa' _ i, fa _ (by interval_cases v <;> decide) i, ld v hv i hi]
  have p10 (i : Nat) : p.vg.vz r10 i = s.vg.vz r10 i := by
    rw [fp r10 (by decide) i, fa' _ i, fa _ (by decide) i, fd _ (by decide) i]
  obtain ⟨q, tq, hq, kq, -, mq, fq, rq, gq₀, gq₁⟩ := interleaved_run p
    (fun i hi => (vp r8 (by decide) i).trans (mask i hi)) (fun i hi => (vp r31 (by decide) i).trans (poly i hi))
  have kq2 := kp2.trans kq
  have mq2 : q.vg.mem = s.vg.mem := mq.trans mp2
  obtain ⟨out, tr, ho, di, si, dx, go, rdo, wro, mxo, loo, fo, lo', mo, co⟩ := finish_run q
    (by rw [kq2.gpr]; exact hio) (fun v hv => by rw [kq2.wr, ea_congr kq2.gpr]; exact hw v hv)
  have hD : execBlock I (if ENC then EncUpdate.aes128 else DecUpdate.aes128) p = some (out, tq ++ tr) := by
    rw [aes128_split]; exact execBlock_app hq ho
  rw [kq2.gpr] at di si dx co
  have ks := keyToRoundKeys alg kw
  refine ⟨out, _, Exec.seq (Exec.block hcrypt) (Exec.seq hp (Exec.block hD)), di, si, dx,
    fun r hr => by rw [go r hr, kq2.gpr], rdo.trans kq2.rd, wro.trans kq2.wr, mxo.trans kq2.mxcsr,
    loo.trans kq2.lo, ?_, ?_, ?_, ?_, ?_, ?_, co⟩
  · intro r hr i
    rw [fo r (fun h => hr (sub_cipher h)) i, fq r (fun h => hr (sub_inter h)) i, vp r hr i]
  · intro i hi
    rw [fo _ (by decide) i, fq _ (by decide) i, fp _ (by decide) i, fa' _ i, ca i hi]
  · rw [fo _ (by decide) 0, gq₀, ghashSum_poly p.vg h c (by rw [p10]; exact acc₀)
      (fun i h₁ h₂ => by rw [p10]; exact acc i h₁ h₂)
      (fun k hk => by rw [vp _ (pow_regs _ (by omega))]; exact powers k hk)]
    refine congrArg (ghashPoly _ _) ?_
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [data_reg _ (by omega), pdata _ (by omega) _ (by omega)]
  · intro i h₁ h₂
    rw [fo _ (by decide) i]; exact gq₁ i h₁ h₂
  · intro v hv i hi
    have hreg : (.lo counterRegs[v]! : VReg) ∉ ghashRegs := by interval_cases v <;> decide
    rw [lo' v hv i hi, rq v hv i hi, lp v hv i hi, fa' _ i, la v hv i hi,
      key_regs_rounds p.vg alg (keyToRoundKeys alg kw) i (fun t ht => by
        rw [vp _ (by interval_cases t <;> decide)]; exact keys t ht i hi),
      fq r14 (by decide) i, vp r14 (by decide) i, keyN i hi, mq2, ea_congr kq2.gpr,
      aesEncrypt, evalCipher, shiftRows_subBytes]
  · rw [mo, mq2]
    simp only [ea_congr kq2.gpr]

end rind.x86_64.aesgcmavx512asm
