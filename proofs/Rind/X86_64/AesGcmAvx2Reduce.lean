module
public import Rind.X86_64.GcmInitAvx2
public import Rind.X86_64.VaesRound
public import RindIsa.X86_64.AesGcmAvx2
@[expose] public section

open VG VG.X86_64 rind.x86_64.gcm_init_avx2 rind.x86_64.asm rind.simd rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 update kernels' shared GHASH tail

Each lane accumulates the low, cross, and high terms of its carry-less
products. The last reduction folds those terms modulo the reflected GHASH
polynomial and XORs the lane results into the accumulator for the store.
-/

namespace rind.x86_64.aesgcmavx2asm

/-- Both tails use the same two-block carry-less multiply and accumulation. -/
theorem mul_one_vec_eq :
    DecUpdate.ghashMulOneVecUnreduced = EncUpdate.ghashMulOneVecUnreduced := rfl

/-- The three unreduced schoolbook products in each lane after one pair of blocks. -/
theorem mul_one_vec_run (s : Rind.X86_64.State) :
    ∃ out, execBlock Rind.X86_64.isa EncUpdate.ghashMulOneVecUnreduced s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      ∀ i < 2,
        let x := s.vg.lane .xmm12 i
        let h := s.vg.lane .xmm2 i
        out.vg.lane .xmm5 i = s.vg.lane .xmm5 i ^^^ rind.simd.clmul (lo x) (lo h) ∧
        out.vg.lane .xmm6 i =
          s.vg.lane .xmm6 i ^^^ rind.simd.clmul (hi x) (lo h) ^^^ rind.simd.clmul (lo x) (hi h) ∧
        out.vg.lane .xmm7 i = s.vg.lane .xmm7 i ^^^ rind.simd.clmul (hi x) (hi h) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.ghashMulOneVecUnreduced, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], fun i => by lanes, ?_⟩
    intro i hi
    interval_cases i <;> dsimp only <;> lanes <;> simp only [and_true]

/-- Reduce the low, cross, and high schoolbook products of one lane. -/
def foldLane (low cross high : BitVec 128) : BitVec 128 :=
  let middle := cross ^^^ swap low ^^^ rind.simd.clmul c64 (lo low)
  high ^^^ swap middle ^^^ rind.simd.clmul c64 (lo middle)

theorem foldLane_eq (l m h : BitVec 128) :
    foldLane l m h = reduceModel l (m ^^^ l ^^^ h) h := by
  have hm : (m ^^^ l ^^^ h) ^^^ l ^^^ h = m := by
    calc
      _ = m ^^^ ((l ^^^ h) ^^^ (l ^^^ h)) := by ac_rfl
      _ = m := by simp
  simp only [foldLane, reduceModel, hm]

/-- Reducing the XOR of two sets of products XORs their reductions. -/
theorem foldLane_xor (l m h l' m' h' : BitVec 128) :
    foldLane (l ^^^ l') (m ^^^ m') (h ^^^ h') = foldLane l m h ^^^ foldLane l' m' h' := by
  have swap_xor (a b : BitVec 128) : swap (a ^^^ b) = swap a ^^^ swap b := by
    simp only [swap, lo_xor, hi_xor, ← BitVec.xor_append]
  have clmul_xor (a b : BitVec 64) :
      rind.simd.clmul c64 (a ^^^ b) = rind.simd.clmul c64 a ^^^ rind.simd.clmul c64 b := by
    apply toPoly_inj
    simp only [toPoly_xor, toPoly_clmul, mul_add]
  simp only [foldLane, swap_xor, lo_xor, clmul_xor]
  ac_rfl

private theorem gfpoly_eq : Rind.X86_64.static128 gfpoly = some gfv := rfl

/-- The encrypting and decrypting tails share the same reduction instructions. -/
theorem reduction_eq : DecUpdate.reduction = EncUpdate.reduction := rfl

/-- The shared reduction reads one static and returns the XOR of the two
lanes' reductions in `xmm1`. -/
theorem reduction_run (s : Rind.X86_64.State) :
    ∃ out, execBlock Rind.X86_64.isa EncUpdate.reduction s = some (out, [.addr 0]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      out.vg.lane .xmm1 0 =
        reduceModel (s.vg.lane .xmm5 0)
          (s.vg.lane .xmm6 0 ^^^ s.vg.lane .xmm5 0 ^^^ s.vg.lane .xmm7 0) (s.vg.lane .xmm7 0) ^^^
        reduceModel (s.vg.lane .xmm5 1)
          (s.vg.lane .xmm6 1 ^^^ s.vg.lane .xmm5 1 ^^^ s.vg.lane .xmm7 1) (s.vg.lane .xmm7 1) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.reduction, v, gfpoly_eq]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], fun i => by lanes, ?_⟩
    lanes
    rw [← foldLane_eq, ← foldLane_eq]
    exact BitVec.xor_comm _ _

set_option maxRecDepth 20000 in
private theorem pair_ghash (h c x y : BitVec 128) :
    gf128MulRev (toPoly (c ^^^ x)) (gPower (toPoly h) 2) +
      gf128MulRev (toPoly y) (gPower (toPoly h) 1) =
      ghashPoly (toPoly h) (toPoly c) [toPoly x, toPoly y] := by
  simpa only [tailInputs, List.map_cons, List.map_nil, sumPow_cons, sumPow_nil, List.length_cons,
    List.length_nil, Nat.reduceAdd, add_zero, toPoly_xor] using (sumPow_tailInputs (toPoly h) c [x, y] (by simp))

/-- The last vector adds both lane products to the pending GHASH products.
One reduction serves the whole sum, including when the upper lane is zero. -/
theorem ghash_vector_pending (s : S) :
    ∃ out,
      execBlock Rind.X86_64.isa (EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      out.vg.lane .xmm1 0 =
        (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) ^^^
        (mulModel (s.vg.lane .xmm12 0) (s.vg.lane .xmm2 0) ^^^
          mulModel (s.vg.lane .xmm12 1) (s.vg.lane .xmm2 1)) := by
  obtain ⟨acc, he, keep, mem, mask, lanesEq⟩ := mul_one_vec_run s
  obtain ⟨out, he', keep', mem', mask', hr⟩ := reduction_run acc
  refine ⟨out, execBlock_app he he', keep.trans keep', mem'.trans mem, fun i => (mask' i).trans (mask i), ?_⟩
  obtain ⟨hl₀, hm₀, hh₀'⟩ := lanesEq 0 (by decide)
  obtain ⟨hl₁, hm₁, hh₁'⟩ := lanesEq 1 (by decide)
  rw [hr, ← foldLane_eq, ← foldLane_eq, hl₀, hm₀, hh₀', hl₁, hm₁, hh₁']
  simp only [BitVec.xor_assoc (s.vg.lane .xmm6 _), foldLane_xor]
  have product (b p : BitVec 128) :
      foldLane (rind.simd.clmul (lo b) (lo p)) (rind.simd.clmul (hi b) (lo p) ^^^
        rind.simd.clmul (lo b) (hi p)) (rind.simd.clmul (hi b) (hi p)) = mulModel b p := lane_mul b p
  rw [product, product]
  ac_rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000 in
/-- A one-block tail contributes its ciphertext and the carried hash. -/
theorem ghash_one_block_pending (s : S) (h c x : Quad32)
    (hx : s.vg.lane .xmm12 0 = c ^^^ x) (hz : s.vg.lane .xmm12 1 = 0#128)
    (hh : s.vg.lane .xmm2 0 = pw h 1) :
    ∃ out,
      execBlock I (EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly c) [toPoly x] := by
  obtain ⟨out, he, hk, hm, mask, hv⟩ := ghash_vector_pending s
  refine ⟨out, he, hk, hm, mask, ?_⟩
  have hz' : mulModel 0#128 (s.vg.lane .xmm2 1) = 0#128 := by
    have left (a : BitVec 64) : rind.simd.clmul 0#64 a = 0#128 :=
      toPoly_inj (by rw [toPoly_clmul, toPoly_zero', zero_mul, toPoly_zero'])
    have right : rind.simd.clmul c64 0#64 = 0#128 :=
      toPoly_inj (by rw [toPoly_clmul, toPoly_zero', mul_zero, toPoly_zero'])
    simp only [mulModel, show lo 0#128 = 0#64 from rfl, show hi 0#128 = 0#64 from rfl,
      show swap 0#128 = 0#128 from rfl, BitVec.xor_zero, left, right]
  rw [hv, hx, hz, hh, hz', BitVec.xor_zero, toPoly_xor,
    mul_data _ _ _ (small_gPower _ (small_toPoly h) 1) (pw_spec h 1 (by decide)),
    gPower_one, toPoly_xor c x, ghashPoly_cons, ghashPoly_nil]

/-- The last two blocks advance GHASH from the supplied accumulator, adding
their contribution to any pending products from the preceding four blocks. -/
theorem ghash_two_blocks_pending (s : S) (h c x y : Quad32)
    (hx : s.vg.lane .xmm12 0 = c ^^^ x) (hy : s.vg.lane .xmm12 1 = y)
    (hh₀ : s.vg.lane .xmm2 0 = pw h 2) (hh₁ : s.vg.lane .xmm2 1 = pw h 1) :
    ∃ out, execBlock I (EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly c) [toPoly x, toPoly y] := by
  obtain ⟨out, he, hk, hm, mask, hv⟩ := ghash_vector_pending s
  refine ⟨out, he, hk, hm, mask, ?_⟩
  rw [hv, hx, hy, hh₀, hh₁, toPoly_xor, toPoly_xor (mulModel _ _) (mulModel _ _),
    mul_data _ _ _ (small_gPower _ (small_toPoly h) 2) (pw_spec h 2 (by decide)),
    mul_data _ _ _ (small_gPower _ (small_toPoly h) 1) (pw_spec h 1 (by decide)), pair_ghash]

/-- With empty accumulators the last pair gives GHASH from the incoming state. -/
theorem ghash_two_blocks_run (s : Rind.X86_64.State) (h c x y : BitVec 128)
    (hx : s.vg.lane .xmm12 0 = c ^^^ x) (hy : s.vg.lane .xmm12 1 = y)
    (hh₀ : s.vg.lane .xmm2 0 = pw h 2) (hh₁ : s.vg.lane .xmm2 1 = pw h 1)
    (hz : ∀ i < 2, s.vg.lane .xmm5 i = 0#128 ∧ s.vg.lane .xmm6 i = 0#128 ∧ s.vg.lane .xmm7 i = 0#128) :
    ∃ out,
      execBlock Rind.X86_64.isa (EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly c) [toPoly x, toPoly y] := by
  obtain ⟨out, he, hk, hm, mask, hg⟩ := ghash_two_blocks_pending s h c x y hx hy hh₀ hh₁
  refine ⟨out, he, hk, hm, mask, ?_⟩
  obtain ⟨zl₀, zm₀, zh₀⟩ := hz 0 (by decide)
  obtain ⟨zl₁, zm₁, zh₁⟩ := hz 1 (by decide)
  have hzMul : rind.simd.clmul c64 0#64 = 0#128 := by
    apply toPoly_inj
    simp only [toPoly_clmul, toPoly_zero', mul_zero]
  have hzFold : foldLane 0#128 0#128 0#128 = 0#128 := by
    have hlo : lo 0#128 = 0#64 := rfl
    have hswap : swap 0#128 = 0#128 := rfl
    simp only [foldLane, hlo, hswap, hzMul, BitVec.zero_xor]
  simpa only [zl₀, zm₀, zh₀, zl₁, zm₁, zh₁, hzFold, BitVec.zero_xor, toPoly_zero', zero_add] using hg

/-- The two 128-bit halves of a bulk data or hash-table load. -/
def pairLane (s : G) (r : Reg) (d : Int) (i : Nat) : Quad32 :=
  (s.mem.readW (s.ea (m r d)) 256).extractLsb' (128 * i) 128

def reduceFour (x p : Nat → Quad32) : Quad32 :=
  reduceAll ((List.range 4).map fun j => (x j, p j))

theorem reduceFour_eq (x p : Nat → Quad32) :
    toPoly (reduceFour x p) = ((List.range 4).map fun j => toPoly (mulModel (x j) (p j))).sum := by
  rw [reduceFour, toPoly_reduceAll, List.map_map]
  rfl

theorem xor_zero_quad (x : Quad32) : x ^^^ 0 = x := BitVec.xor_zero

def bulkOffset (j : Nat) : Int := 32 * (j : Int)

def bulkInput (s : G) (i j : Nat) : Quad32 :=
  reverseBytesQuad32 (pairLane s .rsi (bulkOffset j) i) ^^^ (if j = 0 then s.lane .xmm1 i else 0)

def bulkPower (s : G) (i j : Nat) : Quad32 := pairLane s .r9 (bulkOffset j) i

def bulkMore (d : Int) (r : XReg) (sel : BitVec 8) : List Ins :=
  [.vg (.vmovdquLoad .l256 .xmm3 (m .rsi d)),
   v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0),
   .vg (.vmovdquLoad .l256 .xmm4 (m .r9 d)),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 r sel),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2)]

def bulkTerms (s : G) (i : Nat) : Quad32 × Quad32 × Quad32 :=
  (s.lane .xmm5 i, s.lane .xmm6 i, s.lane .xmm1 i)

/-- The vector registers the final GHASH batch writes. -/
def bulkScratch : List XReg := [.xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6]

structure BulkFrame (s out : S) : Prop where
  keeps : Keeps s out
  mem : out.vg.mem = s.vg.mem
  lanes : ∀ r ∉ bulkScratch, ∀ i, out.vg.lane r i = s.vg.lane r i

private theorem BulkFrame.trans {s a b : S} (ha : BulkFrame s a) (hb : BulkFrame a b) :
    BulkFrame s b :=
  ⟨ha.keeps.trans hb.keeps, hb.mem.trans ha.mem, fun r hr i => (hb.lanes r hr i).trans (ha.lanes r hr i)⟩

private theorem BulkFrame.mask {s out : S} (h : BulkFrame s out) (i : Nat) :
    out.vg.lane .xmm0 i = s.vg.lane .xmm0 i := h.lanes .xmm0 (by decide) i

private theorem BulkFrame.cross₀ {s out : S} (h : BulkFrame s out) (i : Nat) :
    out.vg.lane .xmm7 i = s.vg.lane .xmm7 i := h.lanes .xmm7 (by decide) i

private theorem BulkFrame.cross₁ {s out : S} (h : BulkFrame s out) (i : Nat) :
    out.vg.lane .xmm8 i = s.vg.lane .xmm8 i := h.lanes .xmm8 (by decide) i

/-- Reads a lane outside the GHASH scratch registers. -/
macro "bulk_lanes" : tactic => `(tactic| (
  intro r hr i
  simp only [bulkScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  lanes))

private theorem BulkFrame.read {s out : S} (h : BulkFrame s out) {r : Reg} {d : Int}
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r d)) 32) :
    InRegions (out.vg.rd ++ out.vg.wr) (out.vg.ea (m r d)) 32 := by
  simpa only [h.keeps.rd, h.keeps.wr, State.ea, h.keeps.gpr] using hr

private theorem BulkFrame.loaded {s out : S} (h : BulkFrame s out) (r : Reg) (d : Int) (i : Nat) :
    pairLane out.vg r d i = pairLane s.vg r d i := by
  simp only [pairLane, h.mem, State.ea, h.keeps.gpr]

private theorem bulk_first (s : S)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rsi 0)) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 0)) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hk : ∀ i < 2, lo (s.vg.lane .xmm7 i) = hi (bulkPower s.vg i 0) ^^^ lo (bulkPower s.vg i 0)) :
    ∃ out tr, execBlock I (EncUpdate.ghashLastCiphertext4x.take 9) s = some (out, tr) ∧
      BulkFrame s out ∧ ∀ i < 2, bulkTerms out.vg i = karaTerms (bulkInput s.vg i 0) (bulkPower s.vg i 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [EncUpdate.ghashLastCiphertext4x, List.take_succ_cons, List.take_zero, v,
      State.load256, hx, hp, ite_true, vexec_ea, setV_ea, setV_rd, setV_wr, vexec_rd, vexec_wr]
    rfl
  · exact ⟨by keeps, by simp only [vexec_mem, setV_mem], by bulk_lanes⟩
  · intro i hi'
    interval_cases i <;>
      lanes [bulkTerms, hm 0 (by decide), hm 1 (by decide), vaes.pshufb_bswap, vexec_mem, setV_mem,
        vexec_ea, setV_ea] <;>
      simp only [bulkInput, bulkPower, bulkOffset, pairLane, karaTerms, lo_xor, lo_append, lo_swap,
        Nat.reduceMul, ite_true, hk 0 (by decide), hk 1 (by decide)] <;> rfl

private theorem bulk_more (s : S) (d : Int) (r : XReg) (b : Bool)
    (hr : r = .xmm7 ∨ r = .xmm8)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rsi d)) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 d)) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hk : ∀ i < 2, (if b then hi else lo) (s.vg.lane r i) = hi (pairLane s.vg .r9 d i) ^^^ lo (pairLane s.vg .r9 d i)) :
    ∃ out tr, execBlock I (bulkMore d r (if b then 16 else 0)) s = some (out, tr) ∧
      BulkFrame s out ∧ ∀ i < 2, bulkTerms out.vg i = accum (bulkTerms s.vg i)
        [(reverseBytesQuad32 (pairLane s.vg .rsi d i), pairLane s.vg .r9 d i)] := by
  rcases hr with rfl | rfl <;> cases b
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    pick_goal 3
    · run_block [bulkMore, v, Bool.false_eq_true, ite_true, ite_false, State.load256, hx, hp,
        vexec_ea, setV_ea, setV_rd, setV_wr, vexec_rd, vexec_wr]
      rfl
    · exact ⟨by keeps, by simp only [vexec_mem, setV_mem], by bulk_lanes⟩
    · simp only [Bool.false_eq_true, ite_true, ite_false] at hk
      intro i hi'
      interval_cases i <;>
        lanes [bulkTerms, hm 0 (by decide), hm 1 (by decide), vaes.pshufb_bswap, vexec_mem, setV_mem,
          vexec_ea, setV_ea, Bool.false_eq_true, ite_true, ite_false] <;>
        simp only [accum, karaTerms, lo_xor, lo_append, lo_swap, Nat.reduceMul, hk 0 (by decide),
          hk 1 (by decide), pairLane] <;>
        congr 1 <;> ac_rfl

def bulkMiddle (s : G) (i : Nat) : Quad32 :=
  let (l, m, h) := bulkTerms s i
  m ^^^ l ^^^ h ^^^ swap l ^^^ rind.simd.clmul c64 (lo l)

private theorem bulk_fold_low (s : S) :
    ∃ out tr, execBlock I ((EncUpdate.ghashLastCiphertext4x.drop 42).take 7) s = some (out, tr) ∧
      BulkFrame s out ∧
      ∀ i < 2, out.vg.lane .xmm6 i = bulkMiddle s.vg i ∧
        out.vg.lane .xmm1 i = s.vg.lane .xmm1 i ∧ out.vg.lane .xmm4 i = gfv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [EncUpdate.ghashLastCiphertext4x, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, v, gfpoly_eq]
    rfl
  · refine ⟨⟨by keeps, by simp only [vexec_mem, setV_mem], by bulk_lanes⟩, ?_⟩
    intro i hi
    interval_cases i <;> lanes [bulkMiddle, bulkTerms] <;> simp only [and_true]

private theorem bulk_fold_high (s : S) (h : ∀ i < 2, s.vg.lane .xmm4 i = gfv) :
    ∃ out, execBlock I ((EncUpdate.ghashLastCiphertext4x.drop 49).take 6) s = some (out, []) ∧
      BulkFrame s out ∧
      out.vg.lane .xmm1 0 =
        (s.vg.lane .xmm1 0 ^^^ swap (s.vg.lane .xmm6 0) ^^^ rind.simd.clmul c64 (lo (s.vg.lane .xmm6 0))) ^^^
        (s.vg.lane .xmm1 1 ^^^ swap (s.vg.lane .xmm6 1) ^^^ rind.simd.clmul c64 (lo (s.vg.lane .xmm6 1))) ∧
      out.vg.lane .xmm1 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.ghashLastCiphertext4x, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, v]
    rfl
  · refine ⟨⟨by keeps, by simp only [vexec_mem], by bulk_lanes⟩, ?_, by lanes⟩
    lanes [h 0 (by decide), h 1 (by decide)]

private theorem bulk_advance (s : S) :
    ∃ out, execBlock I (EncUpdate.ghashLastCiphertext4x.drop 55) s = some (out, []) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧ (∀ r ≠ .rsi, out.vg.gpr r = s.vg.gpr r) ∧
      ∀ r i, out.vg.lane r i = s.vg.lane r i := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.ghashLastCiphertext4x, List.drop_succ_cons, List.drop_zero, execAlu, readSrc, Option.bind_some]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl⟩
    · simp only [gpr_setReg, gpr_arithFlags, ite_true]
      change s.vg.gpr .rsi - (-128#64) = s.vg.gpr .rsi + 128#64
      bv_omega
    · intro r hr
      simp only [gpr_setReg, hr, ite_false, gpr_arithFlags]

private theorem bulk_finish (s : S) :
    ∃ out tr, execBlock I (EncUpdate.ghashLastCiphertext4x.drop 42) s = some (out, tr) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧ (∀ r ≠ .rsi, out.vg.gpr r = s.vg.gpr r) ∧
      (∀ r ∉ bulkScratch, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧ out.vg.lane .xmm1 1 = 0 ∧
      out.vg.lane .xmm1 0 =
        reduceModel (bulkTerms s.vg 0).1 (bulkTerms s.vg 0).2.1 (bulkTerms s.vg 0).2.2 ^^^
        reduceModel (bulkTerms s.vg 1).1 (bulkTerms s.vg 1).2.1 (bulkTerms s.vg 1).2.2 := by
  obtain ⟨a, t, ea, fa, ha⟩ := bulk_fold_low s
  obtain ⟨b, eb, fb, hb, hb₁⟩ := bulk_fold_high a (fun i hi => (ha i hi).2.2)
  obtain ⟨out, eo, mo, ro, wo, xo, lo, rsi, others, kept⟩ := bulk_advance b
  have f := fa.trans fb
  refine ⟨out, t ++ ([] ++ []), ?_, mo.trans f.mem, ro.trans f.keeps.rd, wo.trans f.keeps.wr,
    xo.trans f.keeps.mxcsr, lo.trans f.keeps.lo, by rw [rsi, f.keeps.gpr],
    fun r hr => (others r hr).trans (congrFun f.keeps.gpr r), fun r hr i => (kept r i).trans (f.lanes r hr i),
    (kept _ _).trans hb₁, ?_⟩
  · exact execBlock_app ea (execBlock_app eb eo)
  · rw [kept, hb, (ha 0 (by decide)).1, (ha 0 (by decide)).2.1, (ha 1 (by decide)).1, (ha 1 (by decide)).2.1]
    rfl

private theorem bulk_hash_blocks :
    EncUpdate.ghashLastCiphertext4x.take 9 ++
      (bulkMore 32 .xmm7 16 ++ (bulkMore 64 .xmm8 0 ++
        (bulkMore 96 .xmm8 16 ++ EncUpdate.ghashLastCiphertext4x.drop 42))) =
        EncUpdate.ghashLastCiphertext4x := rfl

/-- The encrypting kernel hashes its last eight ciphertext blocks. It
increments the ciphertext pointer and preserves memory. -/
private theorem hash_last_bulk (s : S)
    (hread : ∀ j < 4, ∀ r ∈ [Reg.rsi, .r9],
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset j))) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hk : ∀ i < 2, ∀ j < 4,
      let p := bulkPower s.vg i j
      (if j < 2 then
        if j = 0 then lo (s.vg.lane .xmm7 i) else hi (s.vg.lane .xmm7 i)
      else
        if j = 2 then lo (s.vg.lane .xmm8 i) else hi (s.vg.lane .xmm8 i)) = hi p ^^^ lo p) :
    ∃ out tr, execBlock I EncUpdate.ghashLastCiphertext4x s = some (out, tr) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧ (∀ r ≠ .rsi, out.vg.gpr r = s.vg.gpr r) ∧
      (∀ r ∉ bulkScratch, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧ out.vg.lane .xmm1 1 = 0 ∧
      out.vg.lane .xmm1 0 =
        reduceFour (bulkInput s.vg 0) (bulkPower s.vg 0) ^^^
        reduceFour (bulkInput s.vg 1) (bulkPower s.vg 1) := by
  have readData {a : S} (ha : BulkFrame s a) (j : Nat) (hj : j < 4) :=
    ha.read (hread j hj .rsi (by decide))
  have readPower {a : S} (ha : BulkFrame s a) (j : Nat) (hj : j < 4) :=
    ha.read (hread j hj .r9 (by decide))
  have mask {a : S} (ha : BulkFrame s a) (i : Nat) (hi : i < 2) := (ha.mask i).trans (hm i hi)
  obtain ⟨a, ta, ea, fa, aa⟩ := bulk_first s (hread 0 (by decide) .rsi (by decide))
    (hread 0 (by decide) .r9 (by decide)) hm (fun i hi => hk i hi 0 (by decide))
  obtain ⟨b, tb, eb, fb, ab⟩ := bulk_more a 32 .xmm7 true (Or.inl rfl) (readData fa 1 (by decide))
    (readPower fa 1 (by decide)) (mask fa) (fun i hi => by
      rw [ite_eq_left rfl, fa.cross₀ i, fa.loaded]; exact hk i hi 1 (by decide))
  have fab := fa.trans fb
  obtain ⟨c, tc, ec, fc, ac⟩ := bulk_more b 64 .xmm8 false (Or.inr rfl) (readData fab 2 (by decide))
    (readPower fab 2 (by decide)) (mask fab) (fun i hi => by
      rw [ite_eq_right Bool.false_ne_true, fab.cross₁ i, fab.loaded]; exact hk i hi 2 (by decide))
  have fac := fab.trans fc
  obtain ⟨d, td, ed, fd, ad⟩ := bulk_more c 96 .xmm8 true (Or.inr rfl) (readData fac 3 (by decide))
    (readPower fac 3 (by decide)) (mask fac) (fun i hi => by
      rw [ite_eq_left rfl, fac.cross₁ i, fac.loaded]; exact hk i hi 3 (by decide))
  have fad := fac.trans fd
  obtain ⟨out, tr, ef, mf, rf, wf, xf, lf, af, gf, kf, lane₁, res⟩ := bulk_finish d
  refine ⟨out, ta ++ (tb ++ (tc ++ (td ++ tr))), ?_, mf.trans fad.mem, rf.trans fad.keeps.rd,
    wf.trans fad.keeps.wr, xf.trans fad.keeps.mxcsr, lf.trans fad.keeps.lo, by rw [af, fad.keeps.gpr],
    fun r hr => by rw [gf r hr, fad.keeps.gpr], fun r hr i => (kf r hr i).trans (fad.lanes r hr i), lane₁, ?_⟩
  · rw [← bulk_hash_blocks]
    exact execBlock_app ea (execBlock_app eb (execBlock_app ec (execBlock_app ed ef)))
  · have terms (i : Nat) (hi : i < 2) : bulkTerms d.vg i =
        accum (karaTerms (bulkInput s.vg i 0) (bulkPower s.vg i 0))
          [(bulkInput s.vg i 1, bulkPower s.vg i 1), (bulkInput s.vg i 2, bulkPower s.vg i 2),
            (bulkInput s.vg i 3, bulkPower s.vg i 3)] := by
      rw [ad i hi, ac i hi, ab i hi, aa i hi, fa.loaded, fa.loaded,
        fab.loaded, fab.loaded, fac.loaded, fac.loaded]
      simp only [← accum_append, List.cons_append, List.nil_append, bulkInput, bulkPower, Nat.reduceEqDiff,
        ite_false, xor_zero_quad]
      rfl
    rw [res, terms 0 (by decide), terms 1 (by decide)]
    simp only [reduceFour, reduceAll, show List.range 4 = [0, 1, 2, 3] by rfl,
      List.map_cons, List.map_nil, accum, xor_zero_quad]

set_option maxRecDepth 20000 in
theorem eight_blocks (h c : Quad32) (b : Nat → Quad32) :
    toPoly (reduceFour (fun j => b (2 * j) ^^^ (if j = 0 then c else 0)) (fun j => pw h (8 - 2 * j)) ^^^
      reduceFour (fun j => b (2 * j + 1)) (fun j => pw h (7 - 2 * j))) =
        ghashPoly (toPoly h) (toPoly c) ((List.range 8).map fun j => toPoly (b j)) := by
  have mul_power (x : Quad32) (n : Nat) (hn : 1 ≤ n) :
      toPoly (mulModel x (pw h n)) = gf128MulRev (toPoly x) (gPower (toPoly h) n) :=
    mul_data _ _ _ (small_gPower _ (small_toPoly h) n) (pw_spec h n hn)
  have hg := sumPow_tailInputs (toPoly h) c ((List.range 8).map b) (by simp)
  simp only [List.map_map, Function.comp_def] at hg
  rw [toPoly_xor, reduceFour_eq, reduceFour_eq, ← hg]
  simp only [show List.range 4 = [0, 1, 2, 3] by rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl,
    List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff,
    ite_true, ite_false, xor_zero_quad, add_zero, tailInputs_cons, sumPow_cons, sumPow_nil,
    mul_power _ _ (by decide : 1 ≤ 1), mul_power _ _ (by decide : 1 ≤ 2),
    mul_power _ _ (by decide : 1 ≤ 3), mul_power _ _ (by decide : 1 ≤ 4),
    mul_power _ _ (by decide : 1 ≤ 5), mul_power _ _ (by decide : 1 ≤ 6),
    mul_power _ _ (by decide : 1 ≤ 7), mul_power _ _ (by decide : 1 ≤ 8)]
  rw [BitVec.xor_comm (b 0) c]
  ac_rfl

/-- The final eight-block batch advances GHASH from the incoming accumulator
using the descending powers in the kernel table. -/
theorem hash_last_bulk_ghash (s : S) (h c : Quad32) (b : Nat → Quad32)
    (hread : ∀ j < 4, ∀ r ∈ [Reg.rsi, .r9],
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset j))) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hk : ∀ i < 2, ∀ j < 4,
      let p := bulkPower s.vg i j
      (if j < 2 then
        if j = 0 then lo (s.vg.lane .xmm7 i) else hi (s.vg.lane .xmm7 i)
      else
        if j = 2 then lo (s.vg.lane .xmm8 i) else hi (s.vg.lane .xmm8 i)) = hi p ^^^ lo p)
    (hacc₀ : s.vg.lane .xmm1 0 = c) (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (hdata : ∀ i < 2, ∀ j < 4, reverseBytesQuad32 (pairLane s.vg .rsi (bulkOffset j) i) = b (2 * j + i))
    (hpower : ∀ i < 2, ∀ j < 4, bulkPower s.vg i j = pw h (8 - (2 * j + i))) :
    ∃ out tr, execBlock I EncUpdate.ghashLastCiphertext4x s = some (out, tr) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧ (∀ r ≠ .rsi, out.vg.gpr r = s.vg.gpr r) ∧
      (∀ r ∉ bulkScratch, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧ out.vg.lane .xmm1 1 = 0 ∧
      toPoly (out.vg.lane .xmm1 0) =
        ghashPoly (toPoly h) (toPoly c) ((List.range 8).map fun j => toPoly (b j)) := by
  obtain ⟨out, tr, run, mem, rd, wr, mx, lo, rsi, gpr, kept, lane₁, result⟩ := hash_last_bulk s hread hm hk
  refine ⟨out, tr, run, mem, rd, wr, mx, lo, rsi, gpr, kept, lane₁, ?_⟩
  rw [result, ← eight_blocks h c b]
  simp only [reduceFour, reduceAll, show List.range 4 = [0, 1, 2, 3] by rfl, List.map_cons, List.map_nil]
  simp only [bulkInput, hacc₀, hacc₁, hdata 0 (by decide), hdata 1 (by decide),
    hpower 0 (by decide), hpower 1 (by decide), Nat.reduceLT, Nat.add_zero, ite_self, xor_zero_quad,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false]

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.reduction_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.reduction_run

/-- info: 'rind.x86_64.aesgcmavx2asm.mul_one_vec_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.mul_one_vec_run
