module
public import Rind.Aarch64.Sha256x4Model
public import Rind.Aes
public import Rind.GhashSpec
public import Rind.RowSelect
public import Rind.Sha2Rounds
@[expose] public section

open Aeneas Aeneas.Std Result rind.simd rind.spec rind.sha256_rounds
open core.core_arch.arm_shared.neon.generated

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace rind.aarch64.sha256x4

open sha256x4_model rind.vale

/-- The eight chaining words in their SHA-256 order. -/
def states (a e : BitVec 128) : List (BitVec 32) :=
  (List.range 4).map (lane32 a) ++ (List.range 4).map (lane32 e)

private def chunk (w : List (BitVec 32)) (i : Nat) : BitVec 128 :=
  ofLanes32 fun j => w[4 * i + j]!

private theorem extend4_words (w : List (BitVec 32)) (i : Nat)
    (h : ∀ j < 4, w[4 * (i + 4) + j]! =
      sha256.smallSigma1 w[4 * i + j + 14]! + w[4 * i + j + 9]! +
        sha256.smallSigma0 w[4 * i + j + 1]! + w[4 * i + j]!) :
    sha256_instr.su1 (sha256_instr.su0 (chunk w i) (chunk w (i+1)))
      (chunk w (i+2)) (chunk w (i+3)) = chunk w (i+4) := by
  simp only [sha256_instr.su0, sha256_instr.su1, chunk,
    rind.select.lane32_ofLanes32 _ (by omega : 0 < 4),
    rind.select.lane32_ofLanes32 _ (by omega : 1 < 4),
    rind.select.lane32_ofLanes32 _ (by omega : 2 < 4),
    rind.select.lane32_ofLanes32 _ (by omega : 3 < 4),
    Nat.reduceEqDiff, ite_false, ite_true, Nat.reduceAdd]
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [ofLanes32]
  simp only [show 4 * (i + 1) = 4 * i + 4 by omega,
    show 4 * (i + 2) + 1 = 4 * i + 9 by omega, show 4 * (i + 2) + 2 = 4 * i + 10 by omega,
    show 4 * (i + 2) + 3 = 4 * i + 11 by omega, show 4 * (i + 3) = 4 * i + 12 by omega,
    Nat.add_zero] at *
  rw [h3, h2, h1, h0]
  have hw0 := h0
  have hw1 := h1
  simp only [show 4 * (i + 4) = 4 * i + 16 by omega, Nat.add_assoc, Nat.reduceAdd] at hw0 hw1
  have add_left_comm (a b c : BitVec 32) : a + (b + c) = b + (a + c) := by
    rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]
  simp only [Nat.add_assoc, Nat.reduceAdd, hw0, hw1, BitVec.add_assoc, add_left_comm, BitVec.add_comm]

/-- The two schedule instructions extend the schedule by four words. -/
private theorem extend4 (m : List (BitVec 32)) (hm : m.length = 16) (i : Nat) (hi : i < 12) :
    let w := sha256.schedule m
    sha256_instr.su1 (sha256_instr.su0 (chunk w i) (chunk w (i+1)))
      (chunk w (i+2)) (chunk w (i+3)) = chunk w (i+4) := by
  apply extend4_words
  intro j hj
  simpa only [show 4 * (i+4) + j = 4*i+j+16 by omega] using
    schedule_succ m hm (4 * i + j) (by omega)

private theorem round_eq (w s : List (BitVec 32)) (t : Nat) :
    sha256_instr.round s (w[t]! + sha256.K[t]!) = sha256Round w s t := by
  unfold sha256_instr.round sha256Round
  rw [BitVec.add_comm w[t]! _, ← BitVec.add_assoc]

private theorem hash_eq (a e : BitVec 128) (w : List (BitVec 32)) (i : Nat) :
    sha256_instr.hash a e
      (ofLanes32 fun j => w[4*i+j]! + sha256.K[4*i+j]!) =
      ((List.range 4).map (4*i + ·)).foldl (sha256Round w) (states a e) := by
  have h : (List.range 4).map
      (lane32 (ofLanes32 fun j => w[4*i+j]! + sha256.K[4*i+j]!)) =
      (List.range 4).map (fun j => w[4*i+j]! + sha256.K[4*i+j]!) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact rind.select.lane32_ofLanes32 _ hj
  simp only [sha256_instr.hash, h, List.foldl_map, round_eq, states]

private theorem split_join (s : List (BitVec 32)) (hs : s.length = 8) :
    states (chunk s 0) (chunk s 1) = s := by
  have h (k : Nat) :
      (List.range 4).map (lane32 (chunk s k)) = (List.range 4).map (fun j => s[4*k+j]!) := by
    apply List.map_congr_left
    intro j hj
    exact rind.select.lane32_ofLanes32 _ (List.mem_range.mp hj)
  rw [states, h, h]
  apply List.ext_getElem (by simp [hs])
  intro j hj hj'
  by_cases h : j < 4
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map, List.getElem_range]
    simp [getElem!_pos s j hj']
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, Nat.mul_one]
    rw [show 4 + (j - 4) = j by omega, getElem!_pos s j hj']

private theorem step_states (s : Work) (w : List (BitVec 32)) (i : Nat)
    (hw : s.msg (i % 4) = chunk w i) :
    states (step s i).abcd (step s i).efgh =
      ((List.range 4).map (4*i + ·)).foldl (sha256Round w) (states s.abcd s.efgh) := by
  have hsum : add (chunk w i) (ofLanes32 fun j => constants[4*i+j]!) =
      ofLanes32 (fun j => w[4*i+j]! + sha256.K[4*i+j]!) := by
    apply rind.select.ofLanes32_congr
    intro j hj
    rw [chunk, rind.select.lane32_ofLanes32 _ hj, rind.select.lane32_ofLanes32 _ hj, constants_spec]
  simp only [step, hw, hsum]
  have join (q : List (BitVec 32)) (hq : q.length = 8) :
      states (ofLanes32 fun j => q[j]!) (ofLanes32 fun j => q[j+4]!) = q := by
    simpa only [chunk, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_comm 4]
      using split_join q hq
  have hl (a e wk : BitVec 128) : (sha256_instr.hash a e wk).length = 8 := rfl
  rw [join _ (hl _ _ _), hash_eq]

private def Window (w : List (BitVec 32)) (s : Work) (i : Nat) : Prop :=
  ∀ d < 4, i + d < 16 → s.msg ((i+d) % 4) = chunk w (i+d)

private theorem step_window (m : List (BitVec 32)) (hm : m.length = 16) (s : Work) (i : Nat)
    (h : Window (sha256.schedule m) s i) :
    Window (sha256.schedule m) (step s i) (i + 1) := by
  by_cases hi : i < 12
  · have h0 : s.msg (i%4) = chunk (sha256.schedule m) i := by
      simpa only [Nat.add_zero] using h 0 (by decide) (by omega)
    simp only [Window, step, ite_eq_left hi]
    rw [h0, h 1 (by decide) (by omega), h 2 (by decide) (by omega), h 3 (by decide) (by omega),
      extend4 m hm i hi]
    intro d hd hbound
    by_cases h3 : d = 3
    · subst d
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), show i+1+d = i+(d+1) by omega]
      exact h (d+1) (by omega) (by omega)
  · simp only [Window, step, ite_eq_right hi]
    intro d hd hbound
    rw [show i+1+d = i+(d+1) by omega]
    exact h (d+1) (by omega) (by omega)

private theorem rounds_spec (m : List (BitVec 32)) (hm : m.length = 16)
    (s : Work) (h : Window (sha256.schedule m) s 0) (n : Nat) (hn : n ≤ 16) :
    Window (sha256.schedule m) (rounds s n) n ∧
      states (rounds s n).abcd (rounds s n).efgh =
        (List.range (4*n)).foldl (sha256Round (sha256.schedule m)) (states s.abcd s.efgh) := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ i ih =>
    rcases ih (by omega) with ⟨hw, hr⟩
    simp only [rounds]
    refine ⟨step_window m hm _ i hw, ?_⟩
    rw [step_states _ _ i (by simpa only [Nat.add_zero] using hw 0 (by decide) (by omega)),
      hr, show 4 * (i + 1) = 4*i+4 by omega, List.range_add, List.foldl_append]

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

private theorem load_eq (b : List Byte) (hb : b.length = 64) (i : Nat) (hi : i < 4) :
    load b i = chunk (words b) i := by
  unfold load rev32
  apply eq_of_byte_eq
  intro k hk
  rw [byte_ofBytes _ hk, byte_leBytesToQuad32 _ (by omega),
    getElem!_take_drop _ _ _ _ (by omega), chunk, byte_ofLanes32 _ hk,
    words, getElem!_range_map _ (by omega), be32_byte _ _ _ (by omega)]
  congr 1
  omega

private theorem add_states (a e a₀ e₀ : BitVec 128) :
    states (ofLanes32 fun j => lane32 a j + lane32 a₀ j)
        (ofLanes32 fun j => lane32 e j + lane32 e₀ j) =
      List.zipWith (· + ·) (states a e) (states a₀ e₀) := by
  have h (x y : BitVec 128) : (List.range 4).map
        (lane32 (ofLanes32 fun j => lane32 x j + lane32 y j)) =
      (List.range 4).map fun j => lane32 x j + lane32 y j := by
    apply List.map_congr_left
    intro j hj
    exact rind.select.lane32_ofLanes32 _ (List.mem_range.mp hj)
  simp only [states, h]
  rfl

private theorem compressLane_spec (a e : BitVec 128) (b : List Byte) (hb : b.length = 64) :
    states (compressLane a e b).1 (compressLane a e b).2 = sha256.compress (states a e) b := by
  let s : Work := ⟨a, e, load b⟩
  have hm := words_length b hb
  have h : Window (sha256.schedule (words b)) s 0 := by
    intro d hd _
    have he : chunk (sha256.schedule (words b)) d = chunk (words b) d := by
      apply rind.select.ofLanes32_congr
      intro j hj
      exact schedule_lt _ hm _ (by omega)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hd, load_eq b hb d hd, he, s]
  have hr := (rounds_spec (words b) hm s h 16 (by decide)).2
  simp only [compressLane, add, add_states, hr, compress_eq, s]

open core.core_arch.arm_shared.neon (uint32x4_t)

/-- The aarch64 block kernel computes FIPS 180-4 compression on each lane. -/
theorem block_spec (a e : Std.Array uint32x4_t 4#usize) (b : Std.Array (Slice U8) 4#usize)
    (hb : ∀ j : Fin 4, (b[j.val]'(by simp)).val.length = 64) :
    low.aarch64.sha256x8.block a e b ⦃ r => ∀ j : Fin 4,
      states r.1.val[j.val]! r.2.val[j.val]! =
        sha256.compress (states (a[j.val]'(by simp)) (e[j.val]'(by simp)))
          ((b[j.val]'(by simp)).val.map UScalar.bv) ⦄ := by
  simp only [low.aarch64.sha256x8.block, ite_eq_left hb, WP.spec_ok]
  intro j
  simp (disch := simp) only [Std.Array.make_val, getElem!_pos, List.getElem_ofFn]
  apply compressLane_spec
  rw [List.length_map]
  exact hb j

end rind.aarch64.sha256x4
