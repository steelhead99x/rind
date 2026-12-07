module
public import Rind.X86_64.Sha256x8Model
public import Rind.X86_64.ChaCha20Avx2
public import Rind.Sha2Rounds
public import Rind.Aes
public import Rind.GhashSpec
@[expose] public section

open Aeneas Aeneas.Std Result rind.simd rind.spec rind.sha256_rounds
open core.core_arch.x86.avx core.core_arch.x86.avx2

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace rind.x86_64.sha256x8

open sha256x8_model rind.vale
open rind.sha256x8ops.low.x86_64.sha256x8 (rotr big_sigma0 big_sigma1 small_sigma0 small_sigma1)
open rind.sha256x8ops.low.x86_64.sha256x8 renaming add → addWords, ch → choose, maj → majority
open rind.x86_64.avx2 (V_congr lane_V add_V xor_V or_V getLsbD_V)

local notation "V" => ofLanes32x8

private theorem and_V (f g : Nat → BitVec 32) :
    _mm256_and_si256 (V f) (V g) = ok (V fun i => f i &&& g i) := by
  simp only [_mm256_and_si256, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, getLsbD_V, hk, decide_true, Bool.true_and]

private theorem andnot_V (f g : Nat → BitVec 32) :
    _mm256_andnot_si256 (V f) (V g) = ok (V fun i => ~~~ f i &&& g i) := by
  simp only [_mm256_andnot_si256, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_V, hk, decide_true, Bool.true_and,
    show k % 32 < 32 by omega]

private theorem slli_V (imm : Std.I32) (n : Nat) (h : imm.bv.toNat = n) (hn : n < 32)
    (f : Nat → BitVec 32) :
    _mm256_slli_epi32 imm (V f) = ok (V fun i => f i <<< n) := by
  simp only [_mm256_slli_epi32, h, Nat.mod_eq_of_lt (by omega : n < 256),
    show ¬n > 31 by omega, ite_false, ok.injEq]
  apply V_congr
  intro i hi
  rw [lane_V _ _ hi]

private theorem srli_V (imm : Std.I32) (n : Nat) (h : imm.bv.toNat = n) (hn : n < 32)
    (f : Nat → BitVec 32) :
    _mm256_srli_epi32 imm (V f) = ok (V fun i => f i >>> n) := by
  simp only [_mm256_srli_epi32, h, Nat.mod_eq_of_lt (by omega : n < 256),
    show ¬n > 31 by omega, ite_false, ok.injEq]
  apply V_congr
  intro i hi
  rw [lane_V _ _ hi]

private theorem rotr_V (r l : Std.I32) (n : Nat) (hr : r.bv.toNat = n)
    (hl : l.bv.toNat = 32 - n) (hn : n < 32) (h₀ : 0 < n) (f : Nat → BitVec 32) :
    rotr r l (V f) = ok (V fun i => (f i).rotateRight n) := by
  rw [rotr, srli_V _ _ hr hn, bind_ok, slli_V _ _ hl (by omega), bind_ok, or_V]
  apply congrArg ok
  apply V_congr
  intro i _
  rw [BitVec.rotateRight, Nat.mod_eq_of_lt hn]
  rfl

private theorem bigSigma0_V (f : Nat → BitVec 32) :
    big_sigma0 (V f) = ok (V fun i => sha256.bigSigma0 (f i)) := by
  simp only [big_sigma0, rotr_V 2#i32 30#i32 2 rfl rfl (by decide) (by decide),
    rotr_V 13#i32 19#i32 13 rfl rfl (by decide) (by decide),
    rotr_V 22#i32 10#i32 22 rfl rfl (by decide) (by decide), xor_V, bind_ok, sha256.bigSigma0]

private theorem bigSigma1_V (f : Nat → BitVec 32) :
    big_sigma1 (V f) = ok (V fun i => sha256.bigSigma1 (f i)) := by
  simp only [big_sigma1, rotr_V 6#i32 26#i32 6 rfl rfl (by decide) (by decide),
    rotr_V 11#i32 21#i32 11 rfl rfl (by decide) (by decide),
    rotr_V 25#i32 7#i32 25 rfl rfl (by decide) (by decide), xor_V, bind_ok, sha256.bigSigma1]

private theorem smallSigma0_V (f : Nat → BitVec 32) :
    small_sigma0 (V f) = ok (V fun i => sha256.smallSigma0 (f i)) := by
  simp only [small_sigma0, rotr_V 7#i32 25#i32 7 rfl rfl (by decide) (by decide),
    rotr_V 18#i32 14#i32 18 rfl rfl (by decide) (by decide), srli_V 3#i32 3 rfl (by decide),
    xor_V, bind_ok, sha256.smallSigma0]

private theorem smallSigma1_V (f : Nat → BitVec 32) :
    small_sigma1 (V f) = ok (V fun i => sha256.smallSigma1 (f i)) := by
  simp only [small_sigma1, rotr_V 17#i32 15#i32 17 rfl rfl (by decide) (by decide),
    rotr_V 19#i32 13#i32 19 rfl rfl (by decide) (by decide), srli_V 10#i32 10 rfl (by decide),
    xor_V, bind_ok, sha256.smallSigma1]

private theorem choose_V (f g h : Nat → BitVec 32) :
    choose (V f) (V g) (V h) = ok (V fun i => ch (f i) (g i) (h i)) := by
  simp only [choose, and_V, andnot_V, xor_V, bind_ok, ch]

private theorem majority_V (f g h : Nat → BitVec 32) :
    majority (V f) (V g) (V h) = ok (V fun i => maj (f i) (g i) (h i)) := by
  simp only [majority, or_V, and_V, bind_ok]
  apply congrArg ok
  apply V_congr
  intro i _
  generalize f i = a
  generalize g i = b
  generalize h i = c
  unfold maj
  bv_decide

private theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

-- Prove the three stages separately, keeping the intermediate vectors packed.
private theorem unpacklo32_V (f g : Nat → BitVec 32) :
    _mm256_unpacklo_epi32 (V f) (V g) =
      ok (V fun j => if j % 2 = 0 then f (j/4*4+j%4/2) else g (j/4*4+j%4/2)) := by
  simp only [_mm256_unpacklo_epi32, ok.injEq, ofHalves, ofLanes32x8, half, lane32]
  bv_decide

private theorem unpackhi32_V (f g : Nat → BitVec 32) :
    _mm256_unpackhi_epi32 (V f) (V g) =
      ok (V fun j => if j % 2 = 0 then f (j/4*4+j%4/2+2) else g (j/4*4+j%4/2+2)) := by
  simp only [_mm256_unpackhi_epi32, ok.injEq, ofHalves, ofLanes32x8, half, lane32]
  bv_decide

private theorem unpacklo64_V (f g : Nat → BitVec 32) :
    _mm256_unpacklo_epi64 (V f) (V g) =
      ok (V fun j => if j % 4 < 2 then f (j/4*4+j%2) else g (j/4*4+j%2)) := by
  simp only [_mm256_unpacklo_epi64, ok.injEq, ofHalves, ofLanes32x8, half, lane64]
  bv_decide

private theorem unpackhi64_V (f g : Nat → BitVec 32) :
    _mm256_unpackhi_epi64 (V f) (V g) =
      ok (V fun j => if j % 4 < 2 then f (j/4*4+j%2+2) else g (j/4*4+j%2+2)) := by
  simp only [_mm256_unpackhi_epi64, ok.injEq, ofHalves, ofLanes32x8, half, lane64]
  bv_decide

private theorem permutelo_V (f g : Nat → BitVec 32) :
    _mm256_permute2x128_si256 0x20#i32 (V f) (V g) =
      ok (V fun j => if j < 4 then f j else g (j-4)) := by
  simp only [_mm256_permute2x128_si256, show (0x20#i32).bv.toNat = 32 from rfl,
    ok.injEq, ofHalves, ofLanes32x8, half, Nat.reducePow, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceEqDiff, ite_false, List.getElem!_cons_zero, List.getElem!_cons_succ]
  bv_decide

private theorem permutehi_V (f g : Nat → BitVec 32) :
    _mm256_permute2x128_si256 0x31#i32 (V f) (V g) =
      ok (V fun j => if j < 4 then f (j+4) else g j) := by
  simp only [_mm256_permute2x128_si256, show (0x31#i32).bv.toNat = 49 from rfl,
    ok.injEq, ofHalves, ofLanes32x8, half, Nat.reducePow, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceEqDiff, ite_false, List.getElem!_cons_succ, List.getElem!_cons_zero]
  bv_decide

/-- Unpacking and crossing the 128-bit boundary transposes the 8×8 words. -/
theorem transpose_spec (m : Nat → Nat → BitVec 32) :
    transpose ((List.range 8).map fun i => V (m i)) =
      ok ((List.range 8).map fun i => V fun j => m j i) := by
  simp only [range8, List.map_cons, List.map_nil, transpose, List.getElem!_cons_zero,
    List.getElem!_cons_succ, unpacklo32_V, unpackhi32_V, unpacklo64_V, unpackhi64_V,
    permutelo_V, permutehi_V, bind_ok, ok.injEq, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply V_congr
    intro j hj
    interval_cases j <;> rfl

private def wordsAt (l : Nat → List (BitVec 32)) (k : Nat) : BitVec 256 :=
  V fun j => (l j)[k]!

private def Window (w : Nat → List (BitVec 32)) (m : Nat → BitVec 256) (i : Nat) : Prop :=
  ∀ d < 16, m ((i - 16 + d) % 16) = wordsAt w (i - 16 + d)

/-- The slot of the oldest word is overwritten, and all newer words are preserved. -/
private theorem scheduleStep_spec (M : Nat → List (BitVec 32)) (hM : ∀ j, (M j).length = 16)
    (m : Nat → BitVec 256) (i : Nat) (hi : i < 64) (hw : Window (sha256.schedule ∘ M) m i) :
    scheduleStep m i ⦃ r =>
      Window (sha256.schedule ∘ M) r (i+1) ∧
        r (i % 16) = wordsAt (sha256.schedule ∘ M) i ⦄ := by
  by_cases h16 : i < 16
  · rw [scheduleStep, ite_eq_left h16, WP.spec_ok]
    have hz : i - 16 = 0 := by omega
    have hz' : i + 1 - 16 = 0 := by omega
    refine ⟨?_, ?_⟩
    · simpa only [Window, hz, hz'] using hw
    · simpa only [hz, Nat.zero_add] using hw i h16
  · have read (d : Nat) (hd : 0 < d) (hd' : d ≤ 16) :
        m ((i-d)%16) = wordsAt (sha256.schedule ∘ M) (i-d) := by
      simpa only [show i - 16 + (16-d) = i-d by omega] using hw (16-d) (by omega)
    have h0 : m (i%16) = wordsAt (sha256.schedule ∘ M) (i-16) := by
      rw [← read 16 (by decide) (by decide), show (i-16)%16 = i%16 by omega]
    rw [scheduleStep, ite_eq_right h16, read 2 (by decide) (by decide),
      read 7 (by decide) (by decide), read 15 (by decide) (by decide), h0]
    simp only [wordsAt, smallSigma1_V, smallSigma0_V, addWords, add_V, bind_ok]
    have hsword (j : Nat) :
        sha256.smallSigma1 (sha256.schedule (M j))[i-2]! +
          (sha256.schedule (M j))[i-7]! +
          (sha256.smallSigma0 (sha256.schedule (M j))[i-15]! + (sha256.schedule (M j))[i-16]!) =
          (sha256.schedule (M j))[i]! := by
      have he := schedule_succ (M j) (hM j) (i-16) (by omega)
      generalize sha256.schedule (M j) = w at he ⊢
      simp only [show i-16+16 = i by omega, show i-16+14 = i-2 by omega,
        show i-16+9 = i-7 by omega, show i-16+1 = i-15 by omega] at he
      rw [he, BitVec.add_assoc _ (sha256.smallSigma0 w[i-15]!) w[i-16]!]
    have hs := congrArg V (funext hsword)
    change _ = V (fun j => (sha256.schedule (M j))[i]!) at hs
    simp only [Function.comp_apply, hs, WP.spec_ok]
    refine ⟨?_, by simp⟩
    intro d hd
    change (if (i+1-16+d)%16 = i%16 then _ else _) = _
    by_cases hd' : d = 15
    · subst d
      rw [show i+1-16+15 = i by omega, ite_eq_left rfl]
      simp only [wordsAt, Function.comp_apply]
    · rw [ite_eq_right (by omega), show i+1-16+d = i-16+(d+1) by omega]
      exact hw (d+1) (by omega)

private def registers (l : Nat → List (BitVec 32)) : List (BitVec 256) :=
  (List.range 8).map (wordsAt l)

private theorem step_spec (M H : Nat → List (BitVec 32)) (hM : ∀ j, (M j).length = 16)
    (s : Work) (i : Nat) (hi : i < 64) (hw : Window (sha256.schedule ∘ M) s.msg i)
    (hr : s.regs = registers H) :
    step s i ⦃ r =>
      Window (sha256.schedule ∘ M) r.msg (i+1) ∧
        r.regs = registers (fun j => sha256Round (sha256.schedule (M j)) (H j) i) ⦄ := by
  unfold step
  step with scheduleStep_spec M hM s.msg i hi hw as ⟨msg, hwin, hmsg⟩
  simp only [hmsg, hr, registers, range8, List.map_cons, List.map_nil,
    List.getElem!_cons_zero, List.getElem!_cons_succ, wordsAt, bigSigma0_V, bigSigma1_V,
    choose_V, majority_V, _mm256_set1_epi32, constants_spec, addWords, add_V, bind_ok, WP.spec_ok,
    sha256Round, Function.comp_apply]
  refine ⟨hwin, ?_⟩
  simp only [BitVec.add_assoc]

private def roundsPrefix (M H : Nat → List (BitVec 32)) (i j : Nat) : List (BitVec 32) :=
  (List.range i).foldl (sha256Round (sha256.schedule (M j))) (H j)

private theorem rounds_spec (M H : Nat → List (BitVec 32)) (hM : ∀ j, (M j).length = 16)
    (s : Work) (i : Nat) (hi : i ≤ 64)
    (hw : Window (sha256.schedule ∘ M) s.msg 0) (hr : s.regs = registers H) :
    rounds s i ⦃ r =>
      Window (sha256.schedule ∘ M) r.msg i ∧ r.regs = registers (roundsPrefix M H i) ⦄ := by
  induction i with
  | zero => exact (WP.spec_ok _).mpr ⟨hw, hr⟩
  | succ n ih =>
    rw [rounds]
    step with ih (by omega) as ⟨m, hm, hreg⟩
    refine WP.spec_mono (step_spec M (roundsPrefix M H n) hM m n (by omega) hm hreg) ?_
    rintro r ⟨hwin, hregr⟩
    refine ⟨hwin, ?_⟩
    rw [hregr]
    congr 1
    funext j
    simp only [roundsPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem words_length (b : List Byte) (hb : b.length = 64) :
    (words b).length = 16 := by simp [words, hb]

private theorem be32_byte (b : List Byte) (i j : Nat) (hj : j < 4) :
    wbyte (be32 b[i]! b[i+1]! b[i+2]! b[i+3]!) j = b[i+(3-j)]! := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.extractLsb' (8*j) 8 (BitVec.cast rfl
    (BitVec.fromLEBytes [b[i+3]!, b[i+2]!, b[i+1]!, b[i]!]))).getLsbD k = _
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]
  have h := BitVec.fromLEBytes_getElem! [b[i+3]!, b[i+2]!, b[i+1]!, b[i]!] (8*j+k)
  rw [BitVec.getElem!_eq_testBit_toNat] at h
  rw [← BitVec.testBit_toNat, h]
  simp only [hk, decide_true, Bool.true_and,
    show (8*j+k)/8 = j by omega, show (8*j+k)%8 = k by omega]
  interval_cases j <;> rfl

private def mask : BitVec 256 :=
  0x0c0d0e0f08090a0b04050607000102030c0d0e0f08090a0b0405060700010203

private theorem mask_eq : swapMask = ok mask := rfl

private theorem mask_byte (h k : Nat) (hh : h < 2) (hk : k < 16) :
    byte (half mask h) k = BitVec.ofNat 8 (4*(k/4) + (3-k%4)) := by
  interval_cases h <;> interval_cases k <;> decide

private theorem shuffleHalf (b : List Byte) (hb : b.length = 64) (q h : Nat)
    (hq : q < 2) (hh : h < 2) :
    (ofBytes fun k =>
        if (byte (half mask h) k).msb then 0
        else byte (loadHalf b (32*q+16*h)) ((byte (half mask h) k).toNat % 16)) =
      ofLanes32 (fun j => (words b)[8*q+4*h+j]!) := by
  apply eq_of_byte_eq
  intro k hk
  let i := 4*(k/4) + (3-k%4)
  have hi : i < 16 := by dsimp [i]; omega
  have hm : (BitVec.ofNat 8 i).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
    have he : i / 128 = 0 := Nat.div_eq_of_lt (by omega)
    simp [Nat.testBit_eq_decide_div_mod_eq, he]
  have hn : (BitVec.ofNat 8 i).toNat % 16 = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^8), Nat.mod_eq_of_lt hi]
  rw [byte_ofBytes _ hk, mask_byte _ _ hh hk]
  change (if (BitVec.ofNat 8 i).msb then _ else _) = _
  rw [hm, hn]
  simp only [Bool.false_eq_true, ite_false, loadHalf]
  rw [byte_leBytesToQuad32 _ hi, getElem!_take_drop _ _ _ _ hi,
    byte_ofLanes32 _ hk, words, getElem!_range_map _ (by omega), be32_byte _ _ _ (by omega)]
  congr 1
  dsimp [i]
  omega

private theorem shuffle_spec (b : List Byte) (hb : b.length = 64) (q : Nat) (hq : q < 2) :
    _mm256_shuffle_epi8 (loadBytes256 b (32*q)) mask =
      ok (V fun k => (words b)[8*q+k]!) := by
  have high : half (loadBytes256 b (32*q)) 1 = loadHalf b (32*q+16*1) :=
    BitVec.extractLsb'_append_eq_left
  have low : half (loadBytes256 b (32*q)) 0 = loadHalf b (32*q+16*0) :=
    BitVec.extractLsb'_append_eq_right
  simp only [_mm256_shuffle_epi8, ok.injEq, ofHalves, high, low,
    shuffleHalf b hb q 1 hq (by decide), shuffleHalf b hb q 0 hq (by decide), ofLanes32, ofLanes32x8]
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  bv_decide

private theorem range_from_fin {α : Type} (f : Fin 8 → α) :
    (List.finRange 8).map f = (List.range 8).map (fun j => f ⟨j % 8, by omega⟩) := rfl

/-- The eight chaining words of input lane `j`. -/
def inputStates (s : Fin 8 → Fin 8 → BitVec 32) (j : Nat) : List (BitVec 32) :=
  (List.range 8).map fun k => s ⟨j%8, by omega⟩ ⟨k%8, by omega⟩

private theorem init_spec (s : Fin 8 → Fin 8 → BitVec 32) :
    transpose ((List.finRange 8).map fun j => V fun k => s j ⟨k % 8, by omega⟩) =
      ok (registers (inputStates s)) := by
  rw [range_from_fin, transpose_spec, registers]
  apply congrArg ok
  apply List.map_congr_left
  intro i hi
  apply V_congr
  intro j _
  simp only [inputStates, getElem!_range_map _ (List.mem_range.mp hi)]

private theorem load_spec (b : Fin 8 → List Byte) (hb : ∀ j, (b j).length = 64)
    (q : Nat) (hq : q < 2) :
    (List.finRange 8).mapM (fun j => _mm256_shuffle_epi8 (loadBytes256 (b j) (32*q)) mask) =
      ok ((List.range 8).map fun j => V fun i => (words (b ⟨j%8, by omega⟩))[8*q+i]!) := by
  simp only [shuffle_spec _ (hb _) q hq, rind.select.mapM_ok, range_from_fin]

private theorem init_window (M W : Nat → List (BitVec 32))
    (hW : ∀ j d, d < 16 → (M j)[d]! = (W j)[d]!) :
    Window W (fun i => ((List.range 8).map (wordsAt M) ++
      (List.range 8).map (fun k => wordsAt M (8+k)))[i]!) 0 := by
  have h : (List.range 16).map (wordsAt M) =
      (List.range 8).map (wordsAt M) ++
        (List.range 8).map (fun k => wordsAt M (8+k)) := by
    have hr := List.range_add (n := 8) (m := 8)
    exact (congrArg (List.map (wordsAt M)) hr).trans (by rw [List.map_append, List.map_map]; rfl)
  intro d hd
  simp only [Nat.zero_sub, Nat.zero_add, Nat.mod_eq_of_lt hd]
  rw [← h, getElem!_range_map _ hd]
  exact congrArg V (funext fun j => hW j d hd)

private theorem schedule_window (M : Nat → List (BitVec 32)) (hM : ∀ j, (M j).length = 16) :
    Window (sha256.schedule ∘ M) (fun i => ((List.range 8).map (wordsAt M) ++
      (List.range 8).map (fun k => wordsAt M (8+k)))[i]!) 0 := by
  apply init_window
  intro j d hd
  simp only [Function.comp_apply]
  exact (schedule_lt (M j) (hM j) d hd).symm

private theorem roundsPrefix_length (M H : Nat → List (BitVec 32)) (n j : Nat)
    (h : (H j).length = 8) : (roundsPrefix M H n j).length = 8 := by
  cases n with
  | zero => exact h
  | succ n =>
    simp only [roundsPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

private theorem finish_spec (G H : Nat → List (BitVec 32))
    (hG : ∀ j, (G j).length = 8) (hH : ∀ j, (H j).length = 8) :
    (do
      let sums ← (List.zip (registers G) (registers H)).mapM fun (a, b) => addWords a b
      let rows ← transpose sums
      ok (rows.map fun row => (List.range 8).map (lane32x8 row))) =
    ok ((List.range 8).map fun j => List.zipWith (· + ·) (G j) (H j)) := by
  have hz : ((List.zip (registers G) (registers H)).mapM
      (fun (a, b) => addWords a b)) =
      ok ((List.range 8).map fun i => V fun j => (G j)[i]! + (H j)[i]!) := by
    simp only [registers, List.zip_map', List.mapM_map]
    change (List.range 8).mapM
      (fun i => addWords (V fun j => (G j)[i]!) (V fun j => (H j)[i]!)) = _
    simp only [addWords, add_V, rind.select.mapM_ok]
  simp only [hz, bind_ok, transpose_spec, List.map_map, ok.injEq]
  change ((List.range 8).map (fun j => (List.range 8).map
    (lane32x8 (V fun k => (G j)[k]! + (H j)[k]!)))) = _
  apply List.map_congr_left
  intro j _
  apply List.ext_getElem (by simp [hG, hH])
  intro i hi hi'
  have hi8 : i < 8 := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, lane_V _ _ hi8, List.getElem_zipWith]
  rw [getElem!_pos _ _ (by simp [hG]; omega), getElem!_pos _ _ (by simp [hH]; omega)]

private theorem compress_lanes_spec (s : Fin 8 → Fin 8 → BitVec 32) (b : Fin 8 → List Byte)
    (hb : ∀ j, (b j).length = 64) :
    sha256x8_model.compress s b ⦃ r =>
      r = (List.finRange 8).map (fun j : Fin 8 => sha256.compress (inputStates s j) (b j)) ⦄ := by
  let M := fun j => words (b ⟨j%8, by omega⟩)
  let H := inputStates s
  have hM : ∀ j, (M j).length = 16 := fun j => words_length _ (hb _)
  have hH : ∀ j, (H j).length = 8 := by intro j; simp [H, inputStates]
  unfold sha256x8_model.compress
  rw [mask_eq, bind_ok, init_spec, bind_ok]
  have hlo := load_spec b hb 0 (by decide)
  have hhi := load_spec b hb 1 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at hlo hhi
  simp only [hlo, hhi, bind_ok, transpose_spec]
  have hr := rounds_spec M H hM
    ⟨registers H, fun i => ((List.range 8).map (wordsAt M) ++
      (List.range 8).map (fun k => wordsAt M (8+k)))[i]!⟩
    64 (by decide) (schedule_window M hM) rfl
  apply WP.spec_bind hr
  rintro r ⟨_, hregs⟩
  rw [hregs, finish_spec _ _ (fun j => roundsPrefix_length M H 64 j (hH j)) hH, WP.spec_ok,
    range_from_fin]
  apply List.map_congr_left
  intro j hj
  have hj' := Nat.mod_eq_of_lt (List.mem_range.mp hj)
  simp only [compress_eq, hj', roundsPrefix, M, H]

/-- The AVX2 block kernel computes FIPS 180-4 compression on each lane. -/
theorem compress_spec (s : Std.Array (Std.Array U32 8#usize) 8#usize)
    (b : Std.Array (Std.Array U8 64#usize) 8#usize) :
    low.x86_64.sha256x8.compress s b ⦃ r => ∀ j : Fin 8,
      r.val[j.val]!.val.map UScalar.bv =
        sha256.compress ((s[j.val]'(by simp)).val.map UScalar.bv)
          ((b[j.val]'(by simp)).val.map UScalar.bv) ⦄ := by
  let S (j i : Fin 8) := ((s[j.val]'(by simp)).val[i.val]'(by simp)).bv
  let B (j : Fin 8) := (b[j.val]'(by simp)).val.map UScalar.bv
  have hB (j : Fin 8) : (B j).length = 64 := by simp [B]
  have hS (j : Fin 8) : inputStates S j.val = (s[j.val]'(by simp)).val.map UScalar.bv := by
    apply List.ext_getElem (by simp [inputStates])
    intro i hi _
    have hi8 : i < 8 := by simpa [inputStates] using hi
    simp only [inputStates, List.getElem_map, List.getElem_range,
      Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt hi8, S]
  unfold low.x86_64.sha256x8.compress
  apply WP.spec_bind (compress_lanes_spec S B hB)
  rintro _ rfl
  rw [WP.spec_ok]
  intro j
  simp (disch := simp) only [Std.Array.make_val, getElem!_pos, List.getElem_ofFn,
    List.getElem_map, List.getElem_finRange, List.map_ofFn]
  let H := inputStates S j.val
  have hH : H.length = 8 := by simp [H, inputStates]
  have hlen : (sha256.compress H (B j)).length = 8 := by
    rw [compress_eq, List.length_zipWith]
    have h := roundsPrefix_length (fun _ => words (B j)) (fun _ => H) 64 0 hH
    simp only [roundsPrefix] at h
    rw [h, hH, Nat.min_self]
  have hpack (row : List (BitVec 32)) (h : row.length = 8) :
      (List.ofFn fun i : Fin 8 => row[i.val]!) = row := by
    apply List.ext_getElem (by simp [h])
    intro i _ hi
    simp only [List.getElem_ofFn, getElem!_pos row i hi]
  exact (hpack _ hlen).trans (congrArg (fun state => sha256.compress state (B j)) (hS j))

end rind.x86_64.sha256x8
