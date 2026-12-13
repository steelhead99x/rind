module
public import Rind.X86_64.AesGcmAvx512Rounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512 rind.vale
open Rind.X86_64.AesGcmAvx512
open rind.x86_64.aesgcmavx2asm (roundAddr shiftRows_subBytes)

namespace rind.x86_64.aesgcmavx512asm

def vectorOffset (j : Nat) : Int := 64 * (j : Int)
def cipherRegs : List XReg := [.xmm4, .xmm5, .xmm6, .xmm7]

private theorem load512 (s : G) (a : Addr) (h : InRegions (s.rd ++ s.wr) a 64) :
    s.load512 a = some (s.mem.readW a 512) := by simp [State.load512, h]

private theorem first_bulk_inputs (s : S)
    (h : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (vectorOffset j))) 64) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.take 4) s =
        some (out, (List.range 4).map fun j => .addr (s.vg.ea (m .rdi (vectorOffset j)))) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ cipherRegs, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      (∀ r ∉ cipherRegs.map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ j < 4, ∀ i < 4, out.vg.zlane cipherRegs[j]! i = s.vg.zlane .xmm14 i ^^^
        (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset j))) 512).extractLsb' (128 * i) 128 := by
  have h0 := load512 _ _ (h 0 (by decide))
  have h1 := load512 _ _ (h 1 (by decide))
  have h2 := load512 _ _ (h 2 (by decide))
  have h3 := load512 _ _ (h 3 (by decide))
  change s.vg.load512 (s.vg.ea (m .rdi 0)) = _ at h0
  change s.vg.load512 (s.vg.ea (m .rdi 64)) = _ at h1
  change s.vg.load512 (s.vg.ea (m .rdi 128)) = _ at h2
  change s.vg.load512 (s.vg.ea (m .rdi 192)) = _ at h3
  have ea (g : G) (r : XReg) (a b c d : Quad32) (p : MemOp) : (g.setZ r a b c d).ea p = g.ea p := rfl
  have step (g : G) (r : XReg) (a b c d : Quad32) (p : Addr) :
      (g.setZ r a b c d).load512 p = g.load512 p := rfl
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.take_succ_cons, List.take_zero,
      Rind.X86_64.zbinWith, ea, step, h0, h1, h2, h3]
    rfl
  · refine ⟨by zkeeps, by simp only [setZ_mem], ?_, ?_, ?_⟩
    · intro r hr i
      simp only [cipherRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h4, h5, h6, h7⟩ := hr
      zlanes [h4, h5, h6, h7]
    · intro r hr i
      cases r with
      | hi x => rfl
      | lo x =>
        simp only [cipherRegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
          VReg.lo.injEq] at hr
        obtain ⟨h4, h5, h6, h7⟩ := hr
        zlanes [h4, h5, h6, h7]
    · intro j hj i hi
      interval_cases j <;> interval_cases i <;>
        zlanes [cipherRegs, List.getElem!_cons_zero, List.getElem!_cons_succ, vectorOffset]

private theorem first_bulk_last_round (s : S) :
    ∃ out, execBlock I ((EncUpdate.vaesencLoopFirst4Vecs_1.drop 4).take 4) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ (∀ r ∉ cipherRegs.map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ j < 4, ∀ i < 4, out.vg.zlane cipherRegs[j]! i =
        subBytes (shiftRows (s.vg.zlane (roundRegs true)[j]! i)) ^^^ s.vg.zlane cipherRegs[j]! i := by
  have regs : roundRegs true = [.xmm0, .xmm1, .xmm2, .xmm3] := rfl
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro r hr i
      cases r with
      | hi x => rfl
      | lo x =>
        simp only [cipherRegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
          VReg.lo.injEq] at hr
        obtain ⟨h4, h5, h6, h7⟩ := hr
        zlanes [Rind.X86_64.ZVOp.exec, h4, h5, h6, h7]
    · intro j hj i hi
      interval_cases j <;> interval_cases i <;>
        zlanes [Rind.X86_64.ZVOp.exec, cipherRegs, regs, List.getElem!_cons_zero,
          List.getElem!_cons_succ] <;> exact vaes.aesenclast_eq _ _

def outputVectors (g : G) : Mem :=
  (List.range 4).foldl (fun mem j => mem.writeW (g.ea (m .rsi (vectorOffset j))) (g.zmm cipherRegs[j]!)) g.mem

private theorem first_bulk_stores (s : S)
    (h : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (vectorOffset j))) 64) :
    ∃ out, execBlock I ((EncUpdate.vaesencLoopFirst4Vecs_1.drop 8).take 4) s =
        some (out, (List.range 4).map fun j => .addr (s.vg.ea (m .rsi (vectorOffset j)))) ∧
      Keeps s out ∧ out.vg.mem = outputVectors s.vg ∧ (∀ r i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r i, out.vg.vz r i = s.vg.vz r i := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  change InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 64 at h0
  change InRegions s.vg.wr (s.vg.ea (m .rsi 64)) 64 at h1
  change InRegions s.vg.wr (s.vg.ea (m .rsi 128)) 64 at h2
  change InRegions s.vg.wr (s.vg.ea (m .rsi 192)) 64 at h3
  have storeMem (g : G) (mem : Mem) (a : Addr) (data : BitVec 512) (hw : InRegions g.wr a 64) :
      (setMem g mem).store512 a data = some (setMem g (mem.writeW a data)) :=
    store512_of _ hw
  have zmmMem (g : G) (mem : Mem) (r : XReg) : (setMem g mem).zmm r = g.zmm r := rfl
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, store512_of _ h0, storeMem _ _ _ _ h1,
      storeMem _ _ _ _ h2, storeMem _ _ _ _ h3, ea_setMem, zmmMem]
    rfl
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, fun r _ => by cases r <;> rfl⟩

/-- The initial encrypting batch XORs all sixteen keystream blocks
with the original input and writes the four ciphertext vectors. -/
theorem first_bulk_cipher (s : S)
    (hr : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (vectorOffset j))) 64)
    (hw : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (vectorOffset j))) 64) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.take 12) s = some (out,
        (List.range 4).map (fun j => .addr (s.vg.ea (m .rdi (vectorOffset j)))) ++
        (List.range 4).map (fun j => .addr (s.vg.ea (m .rsi (vectorOffset j))))) ∧
      Keeps s out ∧ (∀ r ∉ cipherRegs.map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ j < 4, ∀ i < 4, out.vg.zlane cipherRegs[j]! i =
        (subBytes (shiftRows (s.vg.zlane (roundRegs true)[j]! i)) ^^^ s.vg.zlane .xmm14 i) ^^^
          (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset j))) 512).extractLsb' (128 * i) 128) ∧
      out.vg.mem = (List.range 4).foldl (fun mem j =>
        mem.writeW (s.vg.ea (m .rsi (vectorOffset j))) (out.vg.zmm cipherRegs[j]!)) s.vg.mem := by
  obtain ⟨a, ha, ka, ma, fa, va, la⟩ := first_bulk_inputs s hr
  obtain ⟨b, hb, kb, mb, vb, lb⟩ := first_bulk_last_round a
  have keep := ka.trans kb
  have ea (r : Reg) (off : Int) : b.vg.ea (m r off) = s.vg.ea (m r off) := by
    simp only [State.ea, keep.gpr]
  obtain ⟨out, hc, kc, mc, lc, vc⟩ := first_bulk_stores b (by
    intro j hj
    simpa only [keep.wr, ea] using hw j hj)
  have g (r : XReg) : out.vg.zmm r = b.vg.zmm r := by simp only [zmm_lanes, lc]
  have run := execBlock_app (execBlock_app ha hb) hc
  rw [List.append_nil] at run
  simp only [ea] at run
  refine ⟨out, run, keep.trans kc, fun r hr i => by rw [vc, vb r hr, va r hr], ?_, ?_⟩
  · intro j hj i hi
    have hframe : (roundRegs true)[j]! ∉ cipherRegs := by interval_cases j <;> decide
    rw [lc, lb j hj i hi, fa _ hframe i, la j hj i hi, BitVec.xor_assoc]
  · simp only [mc, outputVectors, ea, mb, ma, g]

set_option maxHeartbeats 800000 in
/-- The initial sixteen-block encryption runs the middle AES rounds and
writes the GCTR ciphertext, leaving it in the vector registers for GHASH. -/
theorem first_bulk_gctr (s : S) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (pos : Nat)
    (first : s.vg.gpr .rax = roundAddr base 1) (last : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ j, 1 ≤ j → j < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (keyAt : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = (keyToRoundKeys alg kw)[j]!)
    (keyLast : ∀ i < 4, s.vg.zlane .xmm14 i = (keyToRoundKeys alg kw)[nr alg]!)
    (ctr : ∀ j < 4, ∀ i < 4, s.vg.zlane (roundRegs true)[j]! i =
      reverseBytesQuad32 (inc32 icb (pos + 4 * j + i)) ^^^ (keyToRoundKeys alg kw)[0]!)
    (hr : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (vectorOffset j))) 64)
    (hw : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (vectorOffset j))) 64) :
    ∃ out trace, Exec I (.seq (.loop (.block EncUpdate.vaesencLoopFirst4Vecs) (.vg .ne))
        (.block (EncUpdate.vaesencLoopFirst4Vecs_1.take 12))) s trace out ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ (XReg.xmm9 :: roundRegs true ++ cipherRegs).map .lo, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ j < 4, ∀ i < 4, out.vg.zlane cipherRegs[j]! i =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (pos + 4 * j + i))) ^^^
          (s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset j))) 512).extractLsb' (128 * i) 128) ∧
      out.vg.mem = outputVectors { out.vg with mem := s.vg.mem, gpr := s.vg.gpr } := by
  obtain ⟨a, ha, _, ga, ma, ra, wa, fa, outside, lanes⟩ :=
    round_loop true s base alg (keyToRoundKeys alg kw) first last keyRegion keyAt
  rw [first_round_body] at ha
  have src (j : Nat) : a.vg.ea (m .rdi (vectorOffset j)) = s.vg.ea (m .rdi (vectorOffset j)) := by
    simp [m, State.ea, ga .rdi (by decide)]
  have dst (j : Nat) : a.vg.ea (m .rsi (vectorOffset j)) = s.vg.ea (m .rsi (vectorOffset j)) := by
    simp [m, State.ea, ga .rsi (by decide)]
  obtain ⟨out, hb, keep, vb, res, mem⟩ := first_bulk_cipher a
    (fun j hj => by rw [ra, wa, src]; exact hr j hj)
    (fun j hj => by rw [wa, dst]; exact hw j hj)
  have fa' := fa
  simp only [roundFrame, Prod.mk.injEq] at fa'
  refine ⟨out, _, Exec.seq ha (Exec.block hb), fun r h => by rw [keep.gpr, ga r h],
    keep.rd.trans ra, keep.wr.trans wa, keep.mxcsr.trans fa'.2.2.1, keep.lo.trans fa'.1, ?_, ?_, ?_⟩
  · intro r hr i
    have hc : r ∉ cipherRegs.map .lo := fun h => hr (by
      simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at h ⊢; tauto)
    rw [vb r hc i]
    cases r with
    | hi x => exact vz_hi_of_frame fa x i
    | lo x =>
      refine outside x (fun h => hr (List.mem_map_of_mem ?_)) i
      simp only [List.mem_cons, List.mem_append] at h ⊢
      tauto
  · intro j hj i hi
    have hreg : (roundRegs true)[j]! ∈ roundRegs true := by interval_cases j <;> decide
    rw [res j hj i hi, lanes _ hreg i hi, ctr j hj i hi, outside .xmm14 (by decide) i, keyLast i hi,
      ma, src, aesEncrypt, evalCipher, shiftRows_subBytes]
  · have hframe (j : Nat) : ({ out.vg with mem := s.vg.mem, gpr := s.vg.gpr } : G).ea
        (m .rsi (vectorOffset j)) = s.vg.ea (m .rsi (vectorOffset j)) := rfl
    have hdata (r : XReg) : ({ out.vg with mem := s.vg.mem, gpr := s.vg.gpr } : G).zmm r = out.vg.zmm r := rfl
    simpa only [ma, dst, outputVectors, hframe, hdata] using mem

/-- With the ciphertext kept in vector registers for GHASH, the first
encrypting batch advances both buffer cursors and tests the remaining length. -/
theorem first_bulk_advance (s : S) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.drop 12) s = some (out, []) ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 256#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 256#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 256#64 ∧
      (∀ r ∉ [Reg.rdi, .rsi, .rdx], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r i, out.vg.vz r i = s.vg.vz r i) ∧
      I.eval (.vg .b) out = some (decide ((out.vg.gpr .rdx).toNat < 256)) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.drop_succ_cons, List.drop_zero, readSrc, srcAddrs,
      execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨hdi, hsi, hdx⟩ := hr
    simp only [gpr_setReg, gpr_arithFlags, hdi, hsi, hdx, ite_false]

end rind.x86_64.aesgcmavx512asm
