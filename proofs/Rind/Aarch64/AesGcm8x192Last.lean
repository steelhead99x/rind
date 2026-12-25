module
public import Rind.Aarch64.AesGcm8x192Setup
public import Rind.Aarch64.AesGcm8x192TailOps
public import Rind.Aarch64.ChaCha20Poly1305Finish
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n
open rind.aarch64.chacha20poly1305asm (read_write_far)

namespace rind.aarch64.gcm8x192

/-!
# The last whole block of AES-192-GCM

The eight tail paths meet with the ciphertext in v9, the output in v9 or
v12, and the three sums of products so far in v17–v19. Only a one-block
tail still has the input tag in v16. Decrypt writes the counter before
the last block. These stores are disjoint.
-/

structure LastPre (s : S) (H : BitVec 128) : Prop where
  whole : s.vg.gpr .x1 &&& bitMask 7 0 = 0#64
  table : s.vg.mem.read (s.vg.gpr .x6) 16 = swap (ghashTwist H)
  mid : lo (s.vg.v .v21) = karatsubaMid (ghashTwist H)
  modc : s.vg.mem.read (s.vg.gpr .x10) 8 = 0xc200000000000000#64
  rtable : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6) 16
  rmod : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x10) 8
  out : InRegions s.vg.wr (s.vg.gpr .x2) 16
  xi : InRegions s.vg.wr (s.vg.gpr .x3) 16
  ctr : InRegions s.vg.wr (s.vg.gpr .x16) 16
  dctr : ∀ i < 16, 16 ≤ (s.vg.gpr .x16 + BitVec.ofNat 64 i - s.vg.gpr .x2).toNat
  dtable : ∀ i < 16, 16 ≤ (s.vg.gpr .x6 + BitVec.ofNat 64 i - s.vg.gpr .x16).toNat
  dmod : ∀ i < 8, 16 ≤ (s.vg.gpr .x10 + BitVec.ofNat 64 i - s.vg.gpr .x2).toNat
  dmodctr : ∀ i < 8, 16 ≤ (s.vg.gpr .x10 + BitVec.ofNat 64 i - s.vg.gpr .x16).toNat

def lastHash (s : S) (H : BitVec 128) : BitVec 128 :=
  let x := reverseBytesQuad32 (s.vg.v .v9) ^^^ swap (s.vg.v .v16)
  let a := accum (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19) [(x, ghashTwist H)]
  reduceModel a.1 a.2.1 a.2.2

private theorem lt_write (g : VG.AArch64.State) (r : Reg) (v : BitVec 64) :
    CondCode.lt.holds (g.write .x r v) = CondCode.lt.holds g := rfl

private theorem lt_zero (g : VG.AArch64.State) :
    CondCode.lt.holds (g.flagsAdd 0#64 (~~~64#64) true) = true := rfl

private theorem mask_shift : (0 - (0#64 - 128#64)) &&& bitMask 7 0 = 0#64 := by decide
private theorem keep_ones : (~~~0#64) >>> ((0#64).toNat % 64) = ~~~0#64 := by decide
private theorem and_full (x : BitVec 128) : x &&& (~~~0#128) = x := by
  change x &&& BitVec.allOnes 128 = x
  exact BitVec.and_allOnes

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option pp.maxSteps 400
set_option linter.unusedSimpArgs false

/-- Masking the last block leaves it unchanged. Reduce the three accumulators,
store Xi in memory byte order, and write the next counter and output block. -/
theorem last_ok (enc : Bool) {s : S} {H : BitVec 128} (h : LastPre s H) :
    ∃ s' t, execBlock I (if enc then AesGcm8x192.encLast else AesGcm8x192.decLast) s = some (s', t) ∧
      s'.vg.mem = ((s.vg.mem.write (s.vg.gpr .x2) 16 (s.vg.v (if enc then .v9 else .v12))).write
        (s.vg.gpr .x16) 16 (VRevOp.rev32b.eval (s.vg.v .v30))).write
        (s.vg.gpr .x3) 16 (reverseBytesQuad32 (lastHash s H)) ∧
      Frame s s' vectors [.x1, .x7, .x8, .x13, .x14] := by
  have ht := h.rtable
  have hm := h.rmod
  have ho := h.out
  have hi := inRegions_append (rs := s.vg.rd) ho
  have hx := h.xi
  have hc := h.ctr
  cases enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decLast, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      h.whole, mask_shift, lt_write, lt_zero, keep_ones, final_mask, bif_full, and_full]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encLast, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      h.whole, mask_shift, lt_write, lt_zero, keep_ones, final_mask, bif_full, and_full]
    rfl
  all_goals
    refine ⟨?_, ?_⟩
    · simp only [mem_setMem, mem_setV, mem_write, write_commute _ _ _ _ _ h.dctr,
        read_write_far _ _ _ _ _ _ h.dmod, read_write_far _ _ _ _ _ _ h.dmodctr,
        read_write_far _ _ _ _ _ _ h.dtable, h.table, h.modc, ext_swap]
      congr 1
      rw [rev64b_swap]
      congr 1
      simp only [rev64b_eq, vdword_zero, vdword_one, polyMul_eq, lo_setWidth]
      first | rw [code_reduce'] | rw [tail_reduce]
      simp only [lastHash, accum]
      congr 1 <;>
      · simp only [karaTerms, extract_lo, extract_hi, narrow_lo, lo_setWidth, lo_xor, hi_xor, lo_swap,
          hi_swap, low_lane, h.mid, karatsubaMid_eq]
        ac_rfl
    · unfold vectors clobbered
      a64_out

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.last_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.last_ok
