module
public import Rind.X86_64.Ghash
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# rind's PCLMULQDQ GHASH

`Rind.X86_64.AesGcmModel`'s `Clmul::add`, `_mul8`, and `mul_h` hash
blocks as Vale's `ghash_LE` does, for a table of the key's powers: each sums
the Karatsuba products of several blocks with descending powers and reduces
once, which `Rind.Gf128`'s `reduce_sum` and `mul_data` prove is Horner's rule
on the blocks, the state being the polynomial of the hash's bytes reversed.
-/

local notation "P" => Polynomial (ZMod 2)

-- Unfolding the recursions below over polynomials, whose zero and sum are
-- deep terms, needs more than the project's depth.
set_option maxRecDepth 20000

namespace rind.x86_64

/-! ## The PCLMULQDQ steps -/

/-- Powers of the GHASH key `H`, H^8 down to H, each shifted as Vale's
`shift_key_1` does. -/
def TableFor (H : P) (t : low.x86_64.ghash.Clmul) : Prop :=
  ∀ i < 8, toPoly t.val[7 - i]! = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))

theorem mul_model_eq (lo mi hi x h : BitVec 128) :
    low.x86_64.ghash.mul lo mi hi x h (swap h ^^^ h) =
      ok ((karaTerms x h).1 ^^^ lo, (karaTerms x h).2.1 ^^^ mi, (karaTerms x h).2.2 ^^^ hi) := by
  have e0 : (I32.bv 0#i32).getLsbD 0 = false := by decide
  have e4 : (I32.bv 0#i32).getLsbD 4 = false := by decide
  have f0 : (I32.bv 17#i32).getLsbD 0 = true := by decide
  have f4 : (I32.bv 17#i32).getLsbD 4 = true := by decide
  simp only [low.x86_64.ghash.mul, core.core_arch.x86.sse2._mm_shuffle_epi32,
    core.core_arch.x86.sse2._mm_xor_si128, core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128,
    swap_lanes, bind_ok, e0, e4, f0, f4, Bool.false_eq_true, ite_false, ite_true, lane64_0, lane64_1,
    karaTerms]

/-- The model's `reduce!` constant is the translation's `u128_to_m128i(GF128_POLY_HI)`. -/
theorem polyHi_eq :
    low.x86_64.ghash.u128_to_m128i low.x86_64.ghash.GF128_POLY_HI = ok low.x86_64.ghash.polyHi := by
  rw [u128_to_m128i_eq, poly_hi_bv]; rfl

theorem reduce_model_eq (lo mi hi : BitVec 128) :
    low.x86_64.ghash.reduce lo mi hi = ok (reduceModel lo mi hi) := by
  have e0 : (I32.bv 0#i32).getLsbD 0 = false := by decide
  have e4 : (I32.bv 0#i32).getLsbD 4 = false := by decide
  simp only [low.x86_64.ghash.reduce, low.x86_64.ghash.polyHi,
    core.core_arch.x86.sse2._mm_shuffle_epi32, core.core_arch.x86.sse2._mm_xor_si128,
    core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128, swap_lanes, bind_ok, e0, e4,
    Bool.false_eq_true, ite_false, lane64_0, poly_hi_lo, reduceModel]

/-! ## Loads -/

/-- `PSHUFB` by `BYTESWAP` reverses the bytes. -/
theorem shuffle_byteswap (v : BitVec 128) :
    core.core_arch.x86.ssse3._mm_shuffle_epi8 v 0x00010203_04050607_08090a0b_0c0d0e0f#128 =
      ok (reverseBytesQuad32 v) := by
  simp only [core.core_arch.x86.ssse3._mm_shuffle_epi8]
  congr 1

theorem load_be_eq (b : List U8) : low.x86_64.ghash.load_be b = ok (blockBE b) := by
  simp only [low.x86_64.ghash.load_be, low.x86_64.ghash.BYTESWAP, bind_ok, shuffle_byteswap, blockBE]

/-! ## Karatsuba terms summed -/

/-- The powers H^n down to H, as the table holds them. -/
def powersDesc (t : low.x86_64.ghash.Clmul) (n : Nat) : List (BitVec 128) :=
  (List.range n).reverse.map fun i => t.val[7 - i]!

theorem powersDesc_succ (t : low.x86_64.ghash.Clmul) (n : Nat) :
    powersDesc t (n + 1) = t.val[7 - n]! :: powersDesc t n := by
  simp [powersDesc, List.range_succ]

/-- Data times the table's powers, H^n for the first of `n` down to H for
the last, summed, is `sumPow`. -/
theorem sum_powersDesc (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t) :
    ∀ xs : List (BitVec 128), xs.length ≤ 8 →
      ((xs.zip (powersDesc t xs.length)).map fun p => toPoly (mulModel p.1 p.2)).sum =
        sumPow H (xs.map toPoly)
  | [], _ => by simp [powersDesc, sumPow_nil]
  | x :: xs, hl => by
    rw [List.length_cons, powersDesc_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
      sum_powersDesc H hH t ht xs (by simp at hl; omega), List.map_cons, sumPow_cons, List.length_map,
      mul_data _ _ _ (small_gPower H hH _) (ht xs.length (by simp at hl; omega))]

theorem toPoly_reduceAll_powers (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor H t) (xs : List (BitVec 128)) (hl : xs.length ≤ 8) :
    toPoly (reduceAll (xs.zip (powersDesc t xs.length))) = sumPow H (xs.map toPoly) := by
  rw [toPoly_reduceAll, sum_powersDesc H hH t ht xs hl]

/-! ## `_mul8` and `mul_h` -/

theorem powersDesc_eight (t : low.x86_64.ghash.Clmul) :
    powersDesc t 8 = [t.val[0]!, t.val[1]!, t.val[2]!, t.val[3]!,
      t.val[4]!, t.val[5]!, t.val[6]!, t.val[7]!] := rfl

theorem mul8_eq (t : low.x86_64.ghash.Clmul) (x1 x2 x3 x4 x5 x6 x7 x8 : BitVec 128) :
    low.x86_64.ghash._mul8 t x1 x2 x3 x4 x5 x6 x7 x8 =
      ok (reduceAll ([x1, x2, x3, x4, x5, x6, x7, x8].zip (powersDesc t 8))) := by
  simp only [low.x86_64.ghash._mul8, low.x86_64.ghash.Clmul.power,
    core.core_arch.x86.sse2._mm_setzero_si128, bind_ok,
    mul_model_eq, reduce_model_eq, powersDesc_eight, reduceAll, accum, List.zip_cons_cons,
    List.zip_nil_left]
  rfl

theorem mul_h_eq (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t)
    (x : BitVec 128) :
    ∃ y, low.x86_64.ghash.Clmul.mul_h t x = ok y ∧ toPoly y = gf128MulRev (toPoly x) H := by
  refine ⟨reduceAll ([x].zip (powersDesc t 1)), ?_, ?_⟩
  · simp only [low.x86_64.ghash.Clmul.mul_h, low.x86_64.ghash.Clmul.power,
      core.core_arch.x86.sse2._mm_setzero_si128, bind_ok, mul_model_eq, reduce_model_eq, reduceAll, accum, powersDesc,
      List.range_one, List.reverse_singleton, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left]
    rfl
  · have h1 := toPoly_reduceAll_powers H hH t ht [x] (by simp)
    rw [List.length_singleton] at h1
    rw [h1, List.map_cons, List.map_nil, sumPow_cons,
      sumPow_nil, List.length_nil, gPower_one, add_zero]

/-! ## `add_tail` -/

theorem add_tail_loop_eq (x lo mi hi : BitVec 128) :
    ∀ (blocks : List (List U8)) (ps : List (BitVec 128 × BitVec 128)),
      blocks.length ≤ ps.length → (∀ p ∈ ps, p.2 = swap p.1 ^^^ p.1) →
      low.x86_64.ghash.Clmul.add_tail_loop blocks ps x lo mi hi =
        let a := accum (lo, mi, hi) ((tailInputs x (blocks.map blockBE)).zip (ps.map Prod.fst))
        ok (if blocks = [] then x else 0, a.1, a.2.1, a.2.2, ps.drop blocks.length)
  | [], ps, _, _ => by simp [low.x86_64.ghash.Clmul.add_tail_loop, tailInputs, accum]
  | _ :: _, [], hl, _ => by simp at hl
  | b :: bs, (h, hx) :: ps, hl, hp => by
    have hhx : hx = swap h ^^^ h := hp (h, hx) (by simp)
    subst hhx
    rw [low.x86_64.ghash.Clmul.add_tail_loop]
    simp only [load_be_eq, core.core_arch.x86.sse2._mm_xor_si128, bind_ok, mul_model_eq,
      core.core_arch.x86.sse2._mm_setzero_si128]
    simp only [add_tail_loop_eq 0 _ _ _ bs ps (by simp at hl; omega) (fun p hp' => hp p (by simp [hp']))]
    simp only [tailInputs_zero]
    simp only [List.map_cons, tailInputs_cons, List.zip_cons_cons, accum, List.length_cons,
      List.drop_succ_cons, List.cons_ne_nil, ite_false, ite_self]
    rfl

/-- `power`'s pair for H^(i+1): the power, and its halves XORed. -/
def powerPair (t : low.x86_64.ghash.Clmul) (i : Nat) : BitVec 128 × BitVec 128 :=
  (t.val[7 - i]!, swap t.val[7 - i]! ^^^ t.val[7 - i]!)

/-- The table's last `n` powers, each beside its halves XORed, from H^n down. -/
theorem range'_power (t : low.x86_64.ghash.Clmul) (n : Nat) (hn : n ≤ 8) :
    (List.range' (8 - n) n).map t.power = (List.range n).reverse.map (powerPair t) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', List.getElem_reverse, List.getElem_range,
    List.length_range, low.x86_64.ghash.Clmul.power, powerPair]
  have e : 7 - (n - 1 - i) = 8 - n + 1 * i := by omega
  rw [e]

theorem powersDesc_split (t : low.x86_64.ghash.Clmul) (m : Nat) :
    powersDesc t (m + 1) =
      ((List.range m).map Nat.succ).reverse.map (fun i => t.val[7 - i]!) ++ [t.val[7 - 0]!] :=
  range_succ_reverse _ m

theorem add_tail_eq (t : low.x86_64.ghash.Clmul) (bytes : List U8)
    (x : BitVec 128) (hb : bytes ≠ []) (hl : bytes.length ≤ 128) :
    low.x86_64.ghash.Clmul.add_tail t bytes x =
      ok (reduceAll ((tailInputs x (padBlocks bytes)).zip (powersDesc t ((bytes.length + 15) / 16)))) := by
  have hr := chunksRest_length 16 bytes
  have hm := chunksOf_length 16 bytes
  have hn8 : ¬ (bytes.length + 15) / 16 > 8 := by omega
  have hne : bytes.isEmpty = false := by simpa using hb
  have hps : ∀ p ∈ (List.range ((bytes.length + 15) / 16)).reverse.map (powerPair t),
      p.2 = swap p.1 ^^^ p.1 := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    rfl
  simp only [low.x86_64.ghash.Clmul.add_tail, hne, hn8,
    range'_power t _ (by omega : (bytes.length + 15) / 16 ≤ 8),
    Bool.false_eq_true, ite_false, core.core_arch.x86.sse2._mm_setzero_si128, bind_ok,
    add_tail_loop_eq x 0 0 0 (chunksOf 16 bytes) _ (by simp; omega) hps]
  have hfst : ∀ n, List.map Prod.fst (List.map (powerPair t)
      (List.range n).reverse) = powersDesc t n := fun n => by rw [List.map_map]; rfl
  simp only [hfst]
  by_cases h0 : bytes.length % 16 = 0
  · have hn : (bytes.length + 15) / 16 = (chunksOf 16 bytes).length := by omega
    have hrest : chunksRest 16 bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hd : List.drop (chunksOf 16 bytes).length (List.map (powerPair t)
        (List.range (chunksOf 16 bytes).length).reverse) = [] := by simp
    simp only [hn, hd, padBlocks, hrest, ite_true, List.append_nil, uncurry_apply_pair, bind_ok,
      reduce_model_eq, reduceAll]
  · have hn : (bytes.length + 15) / 16 = (chunksOf 16 bytes).length + 1 := by omega
    rw [hn] at hps ⊢
    simp only [range_succ_reverse, uncurry_apply_pair, bind_ok, low.x86_64.ghash.BYTESWAP, shuffle_byteswap,
      core.core_arch.x86.sse2._mm_xor_si128, powerPair]
    rw [List.drop_left' (by simp)]
    simp only [mul_model_eq, uncurry_apply_pair, bind_ok, reduce_model_eq]
    have hrest : chunksRest 16 bytes ≠ [] := fun h => h0 (by rw [← hr, h]; rfl)
    have hA : (List.map blockBE (chunksOf 16 bytes)).length =
        (((List.range (chunksOf 16 bytes).length).map Nat.succ).reverse.map (fun i => t.val[7 - i]!)).length := by
      simp
    simp only [padBlocks, hrest, ite_false, powersDesc_split, reduceAll]
    simp only [accum_tail _ _ _ _ _ hA, List.map_eq_nil_iff]
    rfl

/-- `add_tail` hashes the padded blocks of up to 128 bytes. -/
theorem add_tail_spec (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t)
    (bytes : List U8) (x : BitVec 128) (hl : bytes.length ≤ 128) :
    ∃ y, low.x86_64.ghash.Clmul.add_tail t bytes x = ok y ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes).map toPoly) := by
  by_cases hb : bytes = []
  · subst hb
    exact ⟨x, by simp [low.x86_64.ghash.Clmul.add_tail], by rw [padBlocks_nil, List.map_nil, ghashPoly_nil]⟩
  · refine ⟨_, add_tail_eq t bytes x hb hl, ?_⟩
    have hlen := length_padBlocks bytes
    have hne : padBlocks bytes ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
      exact hb (List.eq_nil_of_length_eq_zero (by omega))
    have h := toPoly_reduceAll_powers H hH t ht (tailInputs x (padBlocks bytes))
      (by rw [length_tailInputs]; omega)
    rw [length_tailInputs, hlen] at h
    rw [h, sumPow_tailInputs H x _ hne]

/-! ## `add` -/

theorem add_loop_spec (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t) :
    ∀ (chunks : List (List U8)) (x : BitVec 128), (∀ c ∈ chunks, c.length = 128) →
      ∃ y, low.x86_64.ghash.Clmul.add_loop t chunks x = ok y ∧
        toPoly y = ghashPoly H (toPoly x) ((chunks.flatMap padBlocks).map toPoly)
  | [], x, _ => ⟨x, rfl, by simp [ghashPoly_nil]⟩
  | c :: chunks, x, hc => by
    have hc0 : c.length = 128 := hc c (by simp)
    have h8 : (chunksOf 16 c).length = 8 := by rw [chunksOf_length, hc0]
    let y := reduceAll ((tailInputs x (padBlocks c)).zip (powersDesc t 8))
    have hy : low.x86_64.ghash.Clmul.add_loop t (c :: chunks) x =
        low.x86_64.ghash.Clmul.add_loop t chunks y := by
      rw [low.x86_64.ghash.Clmul.add_loop]
      simp only [load_be_eq, core.core_arch.x86.sse2._mm_xor_si128, bind_ok, mul8_eq t]
      congr 2
      rw [padBlocks_128 c hc0, eight _ h8]
      rfl
    have hyp : toPoly y = ghashPoly H (toPoly x) ((padBlocks c).map toPoly) := by
      have hl : (padBlocks c).length = 8 := by rw [padBlocks_128 c hc0, List.length_map, h8]
      have hne : padBlocks c ≠ [] := fun h => by rw [h] at hl; simp at hl
      have h := toPoly_reduceAll_powers H hH t ht (tailInputs x (padBlocks c)) (by rw [length_tailInputs]; omega)
      rw [length_tailInputs, hl] at h
      rw [h, sumPow_tailInputs H x _ hne]
    obtain ⟨z, hz, hzp⟩ := add_loop_spec H hH t ht chunks y (fun c h => hc c (by simp [h]))
    exact ⟨z, hy ▸ hz, by rw [hzp, hyp, List.flatMap_cons, List.map_append, ghashPoly_append]⟩

/-- `Clmul::add` hashes the padded blocks of the bytes from the state
`x`, for a table of `H`'s powers. -/
theorem clmul_add_spec (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t)
    (bytes : List U8) (x : BitVec 128) :
    ∃ y, low.x86_64.ghash.Clmul.add t bytes x = ok y ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes).map toPoly) := by
  obtain ⟨y, hy, hyp⟩ := add_loop_spec H hH t ht (chunksOf 128 bytes) x (fun c h => chunksOf_length_mem h)
  have hr : (chunksRest 128 bytes).length ≤ 128 := by rw [chunksRest_length]; omega
  obtain ⟨z, hz, hzp⟩ := add_tail_spec H hH t ht (chunksRest 128 bytes) y hr
  refine ⟨z, by rw [low.x86_64.ghash.Clmul.add, hy, bind_ok, hz], ?_⟩
  rw [hzp, hyp, padBlocks_split bytes, List.map_append, ghashPoly_append]

/-! ## The tables `ClmulTable::new` and the VAES kernels build -/

/-- `clmulPowers h` holds `h`'s powers. -/
theorem tableFor_clmulPowers (h : BitVec 128) : TableFor (toPoly h) (clmulPowers h) := by
  intro i hi
  have e : (ghashPowers h).reverse[7 - i]! = (ghashPowers h)[i]! := by
    interval_cases i <;> simp [ghashPowers]
  rw [clmulPowers, Std.Array.make_val, e]
  exact ghashPowers_spec h i hi

/-- The one table of `h`'s powers is `clmulPowers h`. -/
theorem tableFor_eq (h : BitVec 128) (t : low.x86_64.ghash.Clmul) (ht : TableFor (toPoly h) t) :
    t = clmulPowers h := by
  have hc := tableFor_clmulPowers h
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi8 : i < 8 := by simpa using hi
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hj]
  apply toPoly_inj
  have e : 7 - (7 - i) = i := by omega
  have h1 := ht (7 - i) (by omega)
  have h2 := hc (7 - i) (by omega)
  rw [e] at h1 h2
  exact h1.trans h2.symm

theorem clmul_new_spec (h : Std.U128) (hw : low.x86_64.cpu.HaveAesHardware) :
    ∃ t, low.x86_64.ghash.ClmulTable.new h hw = ok t ∧ TableFor (toPoly h.bv) t.powers :=
  ⟨_, clmul_new_eq h hw, tableFor_clmulPowers h.bv⟩

end rind.x86_64

