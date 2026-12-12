module
public import Rind.SlhDsa
import Rind.Sha2Lemmas
import all Rind.SlhDsa
public section

/-! WOTS+ reconstruction for SLH-DSA. Signing with TreeHash already has
the public key for the selected leaf. FIPS 205 instead reconstructs the leaf
from its WOTS+ signature when computing the next XMSS root. -/

namespace rind.spec.slhdsa

/-- The high and low base-16 digits of one byte. -/
@[expose] def nibbles (b : Byte) : List Nat := [b.toNat / 16, b.toNat % 16]

private theorem base2b_nibbles_go (xs : List Byte) (n start total : Nat)
    (hn : start + n ≤ xs.length) :
    base2b.go xs 4 (2 * n) start 0 total =
      ((xs.drop start).take n).flatMap nibbles := by
  induction n generalizing start total with
  | zero => simp [base2b.go]
  | succ n ih =>
    have hx : start < xs.length := by omega
    have hd : (xs.drop start).take 1 = [xs[start]] := by
      rw [List.drop_eq_getElem_cons hx]; rfl
    have hrep : 1 - (xs.length - start) = 0 := by omega
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, base2b.go]
    let t := ((xs.drop start).take 1 ++ List.replicate (1 - (xs.length - start)) 0).foldl
      (fun t (b : Byte) => 256 * t + b.toNat) total
    change t / 16 % 16 :: base2b.go xs 4 (2 * n + 1) (start + 1) 4 t = _
    have ht : t = 256 * total + xs[start].toNat := by
      simp only [t, hd, hrep, List.replicate_zero, List.append_nil, List.foldl_cons, List.foldl_nil]
    rw [ht, base2b.go]
    simp only [show ¬4 < 4 by omega, ite_false, Nat.mul_zero, Nat.add_zero, Nat.sub_self, Nat.zero_sub,
      List.take_zero, List.replicate_zero, List.nil_append, List.foldl_nil, pow_zero, Nat.div_one]
    change (256 * total + xs[start].toNat) / 16 % 16 ::
      (256 * total + xs[start].toNat) % 16 ::
      base2b.go xs 4 (2 * n) (start + 1) 0 (256 * total + xs[start].toNat) = _
    rw [ih _ _ (by omega), List.drop_eq_getElem_cons hx, List.take_succ_cons, List.flatMap_cons]
    simp only [nibbles, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    have hb := xs[start].isLt
    omega

private theorem base2b_nibbles (xs : List Byte) (n : Nat) (hn : n ≤ xs.length) :
    base2b xs 4 (2 * n) = (xs.take n).flatMap nibbles := by
  simpa [base2b] using base2b_nibbles_go xs n 0 0 (by simpa using hn)

private theorem checksum_digits (c : Nat) :
    base2b (toByte (c <<< 4) 2) 4 3 = [c / 256 % 16, c / 16 % 16, c % 16] := by
  simp [base2b, base2b.go, toByte, List.range_succ, Nat.shiftLeft_eq]
  omega

/-- All three digest widths in FIPS 205 table 2 use a three-digit checksum. -/
theorem checksum_width (P : Params) (hn : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) : P.len2 = 3 := by
  rcases hn with h | h | h <;> unfold Params.len2 Params.len1 <;> rw [h] <;> decide

/-- WOTS+ appends the three checksum digits for each FIPS 205 parameter set. -/
theorem wotsMsg_nibbles (P : Params) (M : List Byte) (hn : P.n ≤ M.length) (hlen : P.len2 = 3) :
    wotsMsg P M =
      let digits := (M.take P.n).flatMap nibbles
      let checksum := digits.foldl (fun c digit => c + (15 - digit)) 0
      digits ++ [checksum / 256 % 16, checksum / 16 % 16, checksum % 16] := by
  have hlen1 : P.len1 = 2 * P.n := by simp [Params.len1, Params.lgw]; omega
  unfold wotsMsg
  rw [hlen1, hlen]
  simp only [Params.lgw, Params.w, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceDiv]
  rw [base2b_nibbles _ _ hn, checksum_digits]

theorem length_F (P : Params) (hn : P.n ≤ 32) (pkSeed ADRS M : List Byte) :
    (F P pkSeed ADRS M).length = P.n := by
  cases h : P.family with
  | shake => simp only [F, h, shake256, sponge, squeeze, List.length_map, List.length_range]
  | sha2 => simp only [F, h, List.length_take, sha256_hash_length, Nat.min_eq_left hn]

theorem length_PRF (P : Params) (hn : P.n ≤ 32) (pkSeed skSeed ADRS : List Byte) :
    (PRF P pkSeed skSeed ADRS).length = P.n := by
  simpa only [PRF, F] using length_F P hn pkSeed ADRS skSeed

theorem base2b_lt (X : List Byte) (b outLen : Nat) :
    ∀ d ∈ base2b X b outLen, d < 2 ^ b := by
  unfold base2b
  have go : ∀ n i bits total, ∀ d ∈ base2b.go X b n i bits total, d < 2 ^ b := by
    intro n
    induction n with
    | zero => simp [base2b.go]
    | succ n ih =>
      intro i bits total d
      simp only [base2b.go, List.mem_cons]
      rintro (rfl | hd)
      · exact Nat.mod_lt _ (by positivity)
      · exact ih _ _ _ _ hd
  exact go outLen 0 0 0

theorem wotsMsg_digit_le (P : Params) (M : List Byte) (i : Nat) :
    (wotsMsg P M)[i]! ≤ Params.w - 1 := by
  by_cases hi : i < (wotsMsg P M).length
  · rw [getElem!_pos (wotsMsg P M) i hi]
    have hm := List.getElem_mem (l := wotsMsg P M) hi
    unfold wotsMsg at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Nat.le_sub_one_of_lt (base2b_lt _ _ _ _ hm)
    · exact Nat.le_sub_one_of_lt (base2b_lt _ _ _ _ hm)
  · simp [getElem!_neg (wotsMsg P M) i hi]

theorem chain_succ (P : Params) (X : List Byte) (i s : Nat) (pkSeed ADRS : List Byte) :
    chain P X i (s + 1) pkSeed ADRS =
      F P pkSeed (setHashAddress ADRS (i + s)) (chain P X i s pkSeed ADRS) := by
  simp [chain, List.range_succ, List.foldl_append]

/-- Continuing a WOTS+ chain at the next hash address is a single longer chain. -/
theorem chain_append (P : Params) (X : List Byte) (i s t : Nat) (pkSeed ADRS : List Byte) :
    chain P (chain P X i s pkSeed ADRS) (i + s) t pkSeed ADRS =
      chain P X i (s + t) pkSeed ADRS := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show s + (t + 1) = s + t + 1 by omega, chain_succ, chain_succ, ih, Nat.add_assoc]

theorem length_chain (P : Params) (hn : P.n ≤ 32) (X : List Byte)
    (hX : X.length = P.n) (i s : Nat) (pkSeed ADRS : List Byte) :
    (chain P X i s pkSeed ADRS).length = P.n := by
  cases s with
  | zero => exact hX
  | succ s => rw [chain_succ, length_F P hn]

theorem flatMap_length {α : Type} (f : Nat → List α) (sz : Nat)
    (hf : ∀ j, (f j).length = sz) (n : Nat) :
    ((List.range n).flatMap f).length = n * sz := by
  simp [List.length_flatMap, hf]

theorem flatMap_slice {α : Type} (f : Nat → List α) (sz : Nat)
    (hf : ∀ j, (f j).length = sz) (n i : Nat) (hi : i < n) :
    (((List.range n).flatMap f).drop (i * sz)).take sz = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := flatMap_length f sz hf n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hid : i < n
    · rw [List.drop_append_of_le_length (hl ▸ Nat.mul_le_mul_right sz (Nat.le_of_lt hid)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hl, ← Nat.sub_mul]
          exact Nat.le_mul_of_pos_left sz (by omega)), ih hid]
    · have : i = n := by omega
      subst i
      rw [List.drop_left' hl, List.take_of_length_le (hf n).le]

/-- A WOTS+ signature reconstructs the public key for the same address. -/
theorem wotsPkFromSig_wotsSign (P : Params) (hn : P.n ≤ 32) (M skSeed pkSeed ADRS : List Byte) :
    wotsPkFromSig P (wotsSign P M skSeed pkSeed ADRS) M pkSeed ADRS =
      wotsPkGen P skSeed pkSeed ADRS := by
  unfold wotsPkFromSig wotsPkGen wotsSign
  dsimp only
  apply congrArg (T P pkSeed _)
  apply List.flatMap_congr
  intro i hi
  let secret (j : Nat) := PRF P pkSeed skSeed
    (setChainAddress (setKeyPairAddress (setTypeAndClear ADRS WOTS_PRF) (getKeyPairAddress ADRS)) j)
  have hlen (j : Nat) :
      (chain P (secret j) 0 (wotsMsg P M)[j]! pkSeed (setChainAddress ADRS j)).length = P.n :=
    length_chain P hn _ (length_PRF P hn _ _ _) _ _ _ _
  rw [flatMap_slice _ P.n hlen P.len i (List.mem_range.mp hi)]
  simpa only [Nat.zero_add, Nat.add_sub_of_le (wotsMsg_digit_le P M i)] using
    chain_append P (secret i) 0 (wotsMsg P M)[i]! (Params.w - 1 - (wotsMsg P M)[i]!) pkSeed
      (setChainAddress ADRS i)

end rind.spec.slhdsa
