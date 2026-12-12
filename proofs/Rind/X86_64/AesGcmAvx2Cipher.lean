module
public import Rind.X86_64.AesGcmAvx2Rounds
public import Rind.X86_64.AesGcmAvx2Reduce
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

namespace rind.x86_64.aesgcmavx2asm

def lastKeyRegs : List XReg := [.xmm2, .xmm3, .xmm5, .xmm6]
def pairOffset (j : Nat) : Int := 32 * (j : Int)

private theorem load256 (s : G) (a : Addr) (h : InRegions (s.rd ++ s.wr) a 32) :
    s.load256 a = some (s.mem.readW a 256) := by simp [State.load256, h]

/-- After encryption stores its first eight blocks, the input advances to
the next batch and the output stays put for the delayed GHASH read. -/
theorem first_bulk_advance (s : S) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.drop 12) s = some (out, []) ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 128#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 128#64 ∧
      (∀ r, r ≠ .rdi → r ≠ .rdx → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.xmm = s.vg.xmm ∧ out.vg.ymmHi = s.vg.ymmHi ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx - 128#64).toNat < 127)) ∧
      out.vg.zf = some ((s.vg.gpr .rdx - 128#64) == 127#64) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.drop_succ_cons, List.drop_zero, readSrc, srcAddrs,
      execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · change s.vg.gpr .rdi - (-128#64) = s.vg.gpr .rdi + 128#64
      bv_omega
    · change s.vg.gpr .rdx + (-128#64) = s.vg.gpr .rdx - 128#64
      rw [BitVec.sub_eq_add_neg]
    · intro r h₁ h₂
      simp only [gpr_setReg, gpr_arithFlags, h₁, h₂, ite_false]
    · change some (decide ((s.vg.gpr .rdx + (-128#64)).toNat < 127)) = _
      rw [BitVec.sub_eq_add_neg]
    · change some (((s.vg.gpr .rdx + (-128#64)) - 127#64) == 0) = _
      rw [cmp_eq, BitVec.sub_eq_add_neg]

private theorem first_bulk_keys (s : S)
    (h : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (pairOffset j))) 32) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.take 4) s =
        some (out, (List.range 4).map fun j => .addr (s.vg.ea (m .rdi (pairOffset j)))) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ lastKeyRegs, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ j < 4, ∀ i < 2,
        out.vg.lane lastKeyRegs[j]! i = s.vg.lane .xmm10 i ^^^ pairLane s.vg .rdi (pairOffset j) i := by
  have h0 := load256 _ _ (h 0 (by decide))
  have h1 := load256 _ _ (h 1 (by decide))
  have h2 := load256 _ _ (h 2 (by decide))
  have h3 := load256 _ _ (h 3 (by decide))
  change s.vg.load256 (s.vg.ea (m .rdi 0)) = _ at h0
  change s.vg.load256 (s.vg.ea (m .rdi 32)) = _ at h1
  change s.vg.load256 (s.vg.ea (m .rdi 64)) = _ at h2
  change s.vg.load256 (s.vg.ea (m .rdi 96)) = _ at h3
  have step (g : G) (r : XReg) (x y : Quad32) (a : Addr) :
      (g.setV .l256 r x y).load256 a = g.load256 a := rfl
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.take_succ_cons, List.take_zero,
      setV_ea, step, h0, h1, h2, h3]
    rfl
  · refine ⟨by keeps, by simp only [setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [lastKeyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h2, h3, h5, h6⟩ := hr
      lanes
    · intro j hj i hi
      interval_cases j <;> interval_cases i <;>
        lanes [lastKeyRegs, List.getElem!_cons_zero, List.getElem!_cons_succ, pairLane, pairOffset]

private theorem first_bulk_last_round (s : S) :
    ∃ out, execBlock I ((EncUpdate.vaesencLoopFirst4Vecs_1.drop 4).take 4) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ j < 4, ∀ i < 2, out.vg.lane (roundRegs true)[j]! i =
        subBytes (shiftRows (s.vg.lane (roundRegs true)[j]! i)) ^^^ s.vg.lane lastKeyRegs[j]! i := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, v, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
    · intro r hr i
      simp only [roundRegs, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hr
      obtain ⟨h12, h13, h14, h15⟩ := hr
      lanes
    · intro j hj i hi
      interval_cases j <;> interval_cases i <;>
        lanes [roundRegs, lastKeyRegs, List.cons_append, List.nil_append, List.getElem!_cons_zero,
          List.getElem!_cons_succ, vaes.aesenclast_eq]

def outputPairs (s : G) : Mem :=
  (List.range 4).foldl (fun mem j => mem.writeW (s.ea (m .rsi (pairOffset j))) (s.ymm (roundRegs true)[j]!)) s.mem

private theorem first_bulk_stores (s : S)
    (h : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (pairOffset j))) 32) :
    ∃ out, execBlock I ((EncUpdate.vaesencLoopFirst4Vecs_1.drop 8).take 4) s =
        some (out, (List.range 4).map fun j => .addr (s.vg.ea (m .rsi (pairOffset j)))) ∧
      Keeps s out ∧ out.vg.mem = outputPairs s.vg ∧ out.vg.xmm = s.vg.xmm ∧ out.vg.ymmHi = s.vg.ymmHi := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  change InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 32 at h0
  change InRegions s.vg.wr (s.vg.ea (m .rsi 32)) 32 at h1
  change InRegions s.vg.wr (s.vg.ea (m .rsi 64)) 32 at h2
  change InRegions s.vg.wr (s.vg.ea (m .rsi 96)) 32 at h3
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopFirst4Vecs_1, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, store256_of _ h0, store256_setMem _ _ h1, store256_setMem _ _ h2,
      store256_setMem _ _ h3, ea_setMem, ymm_setMem, mem_setMem']
    rfl
  · exact ⟨by keeps, rfl, rfl, rfl⟩

/-- The first encrypting batch XORs the eight counter keystream blocks with
the original input and writes the four resulting vectors. -/
theorem first_bulk_cipher (s : S)
    (hr : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (pairOffset j))) 32)
    (hw : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (pairOffset j))) 32) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.take 12) s = some (out,
        (List.range 4).map (fun j => .addr (s.vg.ea (m .rdi (pairOffset j)))) ++
        (List.range 4).map (fun j => .addr (s.vg.ea (m .rsi (pairOffset j))))) ∧
      Keeps s out ∧
      (∀ r ∉ lastKeyRegs ++ roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ j < 4, ∀ i < 2, out.vg.lane (roundRegs true)[j]! i =
        (subBytes (shiftRows (s.vg.lane (roundRegs true)[j]! i)) ^^^ s.vg.lane .xmm10 i) ^^^
          pairLane s.vg .rdi (pairOffset j) i) ∧
      out.vg.mem = (List.range 4).foldl (fun mem j =>
        mem.writeW (s.vg.ea (m .rsi (pairOffset j))) (out.vg.ymm (roundRegs true)[j]!)) s.vg.mem := by
  obtain ⟨a, ha, ka, ma, fa, la⟩ := first_bulk_keys s hr
  have ra (j : Nat) (hj : j < 4) (i : Nat) : a.vg.lane (roundRegs true)[j]! i = s.vg.lane (roundRegs true)[j]! i :=
    fa _ (by interval_cases j <;> decide) i
  obtain ⟨b, hb, kb, mb, fb, lb⟩ := first_bulk_last_round a
  have keep := ka.trans kb
  obtain ⟨out, hc, kc, mc, xc, yc⟩ := first_bulk_stores b (by intro j hj; simpa only [keep.wr, State.ea, keep.gpr] using hw j hj)
  have g : ∀ r, out.vg.ymm r = b.vg.ymm r := by intro r; simp only [State.ymm, xc, yc]
  have run := execBlock_app (execBlock_app ha hb) hc
  rw [List.append_nil] at run
  simp only [State.ea, keep.gpr] at run ⊢
  refine ⟨out, run, keep.trans kc, ?_, ?_, ?_⟩
  · intro r hr i
    have same : out.vg.lane r i = b.vg.lane r i := by simp only [State.lane, xc, yc]
    rw [List.mem_append, not_or] at hr
    rw [same, fb r hr.2 i, fa r hr.1 i]
  · intro j hj i hi
    have same (r : XReg) : out.vg.lane r i = b.vg.lane r i := by simp only [State.lane, xc, yc]
    rw [same, lb j hj i hi, ra j hj i, la j hj i hi, BitVec.xor_assoc]
  · simp only [mc, outputPairs, State.ea, keep.gpr, mb, ma, g]

/-- Starting from the counter lanes after the first key XOR, the initial
AVX2 encrypting batch writes the GCTR ciphertext for eight blocks. -/
theorem first_bulk_gctr (s : S) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (pos : Nat)
    (first : s.vg.gpr .rax = roundAddr base 1) (last : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ j, 1 ≤ j → j < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (keyAt : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = (keyToRoundKeys alg kw)[j]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (ctr : ∀ j < 4, ∀ i < 2, s.vg.lane (roundRegs true)[j]! i =
      reverseBytesQuad32 (inc32 icb (pos + 2 * j + i)) ^^^ (keyToRoundKeys alg kw)[0]!)
    (hr : ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi (pairOffset j))) 32)
    (hw : ∀ j < 4, InRegions s.vg.wr (s.vg.ea (m .rsi (pairOffset j))) 32) :
    ∃ out trace, Exec I (.seq (.loop (.block EncUpdate.vaesencLoopFirst4Vecs) (.vg .ne))
        (.block (EncUpdate.vaesencLoopFirst4Vecs_1.take 12))) s trace out ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      (∀ j < 4, ∀ i < 2, out.vg.lane (roundRegs true)[j]! i =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (pos + 2 * j + i))) ^^^
          pairLane s.vg .rdi (pairOffset j) i) ∧
      out.vg.mem = (List.range 4).foldl (fun mem j =>
        mem.writeW (s.vg.ea (m .rsi (pairOffset j))) (out.vg.ymm (roundRegs true)[j]!)) s.vg.mem := by
  obtain ⟨a, ha, _, ga, ma, ra, wa, -, -, outside, lanes⟩ :=
    round_loop true s base alg (keyToRoundKeys alg kw) first last keyRegion keyAt
  rw [first_round_body] at ha
  have src (j : Nat) : a.vg.ea (m .rdi (pairOffset j)) = s.vg.ea (m .rdi (pairOffset j)) := by
    simp [m, State.ea, ga .rdi (by decide)]
  have dst (j : Nat) : a.vg.ea (m .rsi (pairOffset j)) = s.vg.ea (m .rsi (pairOffset j)) := by
    simp [m, State.ea, ga .rsi (by decide)]
  obtain ⟨out, hb, keep, -, res, mem⟩ := first_bulk_cipher a (fun j hj => by rw [ra, wa, src]; exact hr j hj)
    (fun j hj => by rw [wa, dst]; exact hw j hj)
  refine ⟨out, _, Exec.seq ha (Exec.block hb), fun r h => by rw [keep.gpr, ga r h],
    keep.rd.trans ra, keep.wr.trans wa, ?_, ?_⟩
  · intro j hj i hi
    have hreg : (roundRegs true)[j]! ∈ roundRegs true := by interval_cases j <;> decide
    rw [res j hj i hi, lanes _ hreg i hi, ctr j hj i hi, outside .xmm10 (by decide) i, keyLast i hi,
      pairLane, pairLane, ma, src, aesEncrypt, evalCipher, shiftRows_subBytes]
  · simpa only [ma, dst] using mem

end rind.x86_64.aesgcmavx2asm
