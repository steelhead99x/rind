module
public import Rind.CryptolAesEq
public import Rind.AesKw
import Rind.AesModesBytes
@[expose] public section

/-!
# cryptol-specs' AES-256 key wrap is rind's

`aesWrapKey_eq`, `aesUnwrapKey_eq`, `aesWrapKeyPadded_eq` and
`aesUnwrapKeyPadded_eq` prove `Rind.CryptolAesKw`'s transliteration of
cryptol-specs' `AESKeyWrap.cry` and `AESKeyWrapPadded.cry`, under the default
and the alternative IVs aws-lc-verification proves aws-lc against, equal to
`Rind.Exec.AesKw`'s `kwAE256`, `kwAD256`, `kwpAE256` and `kwpAD256`, whose
inputs are the ones Cryptol's types take. aws-lc-verification instantiates them only at 16,
24, 32 and 40 bytes for KW, and 1 to 16 and 32 for KWP.
-/

namespace rind.cryptol

open rind.vale rind.modes

/-! ## 64-bit words as bytes -/

/-- A semiblock's bytes. -/
private def b8 (x : BitVec 64) : List (BitVec 8) := split 8 8 x

private theorem length_b8 (x : BitVec 64) : (b8 x).length = 8 := length_split _ _ _

private theorem getLsbD_split {n : Nat} (parts each : Nat) (x : BitVec n) {i j : Nat} (h : i < parts) (hj : j < each) :
    ((split parts each x)[i]!).getLsbD j = x.getLsbD (each * (parts - 1 - i) + j) := by
  rw [split_getElem! _ _ _ h, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]

private theorem ext_bytes {l1 l2 : List (BitVec 8)} (hl : l1.length = l2.length)
    (h : ∀ i < l1.length, ∀ j < 8, (l1[i]!).getLsbD j = (l2[i]!).getLsbD j) : l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← getElem!_pos, ← getElem!_pos]
  exact BitVec.eq_of_getLsbD_eq fun j hj => h i h1 j hj

private theorem join_b8 (x : BitVec 64) : join 64 (b8 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_join _ hi (by rw [length_b8]; omega), length_b8, b8, getLsbD_split _ _ _ (by omega) (by omega)]
  congr 1; omega

private theorem b8_join (l : List (BitVec 8)) (h : l.length = 8) : b8 (join 64 l) = l := split_join _ h (by omega)

private theorem b8_inj {x y : BitVec 64} : b8 x = b8 y ↔ x = y :=
  ⟨fun h => by rw [← join_b8 x, h, join_b8], fun h => h ▸ rfl⟩

private theorem split_append (a b : BitVec 64) : split 16 8 (a ++ b) = b8 a ++ b8 b := by
  apply ext_bytes (by simp [length_split, length_b8])
  intro i hi j hj
  rw [length_split] at hi
  rw [getLsbD_split _ _ _ hi hj, BitVec.getLsbD_append]
  by_cases h : i < 8
  · rw [getElem!_append_left' _ _ (by rw [length_b8]; exact h), b8, getLsbD_split _ _ _ h hj,
      ite_eq_right (by omega)]
    congr 1; omega
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [length_b8]; omega), length_b8,
      ← List.getElem!_eq_getElem?_getD, b8, getLsbD_split _ _ _ (by omega) hj, ite_eq_left (by omega)]
    congr 1; omega

private theorem split_halves (x : BitVec 128) :
    split 16 8 x = b8 (x.extractLsb' 64 64) ++ b8 (x.extractLsb' 0 64) := by
  rw [← split_append]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rename_i h; rw [BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and, Nat.zero_add]
  · rename_i h
    rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel' (by omega)]

private theorem b8_xor (x y : BitVec 64) : b8 (x ^^^ y) = xorBytes (b8 x) (b8 y) := by
  apply ext_bytes (by simp [length_b8, xorBytes])
  intro i hi j hj
  rw [length_b8] at hi
  have hz : (xorBytes (b8 x) (b8 y))[i]! = (b8 x)[i]! ^^^ (b8 y)[i]! := by
    simp [xorBytes, length_b8, hi]
  rw [hz, BitVec.getLsbD_xor, b8, b8, b8, getLsbD_split _ _ _ hi hj, getLsbD_split _ _ _ hi hj,
    getLsbD_split _ _ _ hi hj, BitVec.getLsbD_xor]

/-- `split` of a number's word is its big-endian bytes. -/
private theorem split_ofNat {parts : Nat} (hp : parts ≤ 16) (x : Nat) :
    split parts 8 (BitVec.ofNat (8 * parts) x) = (be128 x).drop (16 - parts) := by
  rw [be128_drop]
  apply List.ext_getElem (by simp [length_split]; omega)
  intro i h1 h2
  rw [length_split] at h1
  rw [← getElem!_pos, split_getElem! _ _ _ h1]
  simp only [List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    decide_eq_true (by omega), decide_eq_true hj, Bool.true_and, Bool.true_and,
    show 256 ^ (15 - (16 - parts) - i) = 2 ^ (8 * (parts - 1 - i)) by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 2; omega,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private theorem b8_ofNat (x : Nat) : b8 (BitVec.ofNat 64 x) = be64 x := split_ofNat (parts := 8) (by omega) x

/-! ## Semiblocks -/

private theorem split_semiblocks (p : List (BitVec 8)) (hp : p.length % 8 = 0) :
    (split (p.length / 8) 64 (join (8 * p.length) p)).map b8 = semiblocks p := by
  apply List.ext_getElem (by simp [length_split, semiblocks])
  intro i h1 h2
  have hi : i < p.length / 8 := by simpa [semiblocks] using h2
  simp only [List.getElem_map, semiblocks, List.getElem_range]
  apply ext_bytes (by rw [length_b8, List.length_take, List.length_drop]; omega)
  intro k hk j hj
  rw [length_b8] at hk
  rw [b8, getLsbD_split _ _ _ hk hj, ← getElem!_pos, getLsbD_split _ _ _ hi (by omega),
    getLsbD_join _ (by omega) (by omega)]
  have : ((p.drop (8 * i)).take 8)[k]! = p[8 * i + k]! := by
    simp [List.getElem!_eq_getElem?_getD, hk, List.getElem?_drop]
  rw [this]
  congr 2 <;> omega

private theorem getElem!_flatten_b8 (xs : List (BitVec 64)) {i : Nat} (h : i < 8 * xs.length) :
    ((xs.map b8).flatten)[i]! = (b8 xs[i / 8]!)[i % 8]! := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons]
    by_cases h8 : i < 8
    · rw [getElem!_append_left' _ _ (by rw [length_b8]; exact h8), Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [length_b8]; omega), length_b8,
        ← List.getElem!_eq_getElem?_getD, ih (by simp at h; omega), show i / 8 = (i - 8) / 8 + 1 by omega,
        show i % 8 = (i - 8) % 8 by omega, List.getElem!_cons_succ]

private theorem length_flatten_b8 (xs : List (BitVec 64)) : ((xs.map b8).flatten).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih, length_b8, List.length_cons]; omega

private theorem split_words (xs : List (BitVec 64)) {n : Nat} (hn : n = 8 * xs.length) :
    split n 8 (join (8 * n) xs) = (xs.map b8).flatten := by
  subst hn
  apply ext_bytes (by rw [length_split, length_flatten_b8])
  intro i hi j hj
  rw [length_split] at hi
  rw [getLsbD_split _ _ _ hi hj, getElem!_flatten_b8 _ hi, getLsbD_join _ (by omega) (by omega), b8,
    getLsbD_split _ _ _ (by omega) hj]
  congr 2 <;> omega

/-! ## W and its inverse: `j` and `i`'s two loops are one of `6n` steps -/

private def toBytes (s : BitVec 64 × List (BitVec 64)) : List (BitVec 8) × List (List (BitVec 8)) :=
  (b8 s.1, s.2.map b8)

private theorem getElem!_map_b8 (R : List (BitVec 64)) {i : Nat} (h : i < R.length) :
    (R.map b8)[i]! = b8 R[i]! := by simp [h]

private theorem index_eq {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 (i + 1) - 1).toNat = i := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega

private theorem counter_eq (n j i : Nat) :
    BitVec.ofNat 64 n * BitVec.ofNat 64 j + BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 (j * n + i + 1) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm n j, Nat.add_assoc]

/-- `kwW256`'s step. -/
private def wStep256 (key : List (BitVec 8)) (n : Nat) (s : List (BitVec 8) × List (List (BitVec 8))) (k : Nat) :
    List (BitVec 8) × List (List (BitVec 8)) :=
  let b := aesBlock .AES_256 key (s.1 ++ s.2[k % n]!)
  (xorBytes (b.take 8) (be64 (k + 1)), s.2.set (k % n) (b.drop 8))

/-- `kwWInv256`'s step. -/
private def uStep256 (key : List (BitVec 8)) (n : Nat) (s : List (BitVec 8) × List (List (BitVec 8))) (k : Nat) :
    List (BitVec 8) × List (List (BitVec 8)) :=
  let b := aesBlockDecrypt .AES_256 key (xorBytes s.1 (be64 (k + 1)) ++ s.2[k % n]!)
  (b.take 8, s.2.set (k % n) (b.drop 8))

private theorem wrapBlock_eq (key : List (BitVec 8)) (hk : key.length = 32) (A : BitVec 64) (R : List (BitVec 64))
    (hn : R.length < 2 ^ 64) {i : Nat} (hi : i < R.length) (j : Nat) :
    toBytes (wrapBlock R.length (join 256 key) (A, R) (BitVec.ofNat 64 j) (BitVec.ofNat 64 (i + 1))) =
      wStep256 key R.length (toBytes (A, R)) (j * R.length + i) := by
  have hm : (j * R.length + i) % R.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp only [wrapBlock, wStep256, toBytes, hm, index_eq hi hn, counter_eq, getElem!_map_b8 _ hi]
  rw [← split_append, ← aesEncrypt_eq key hk, split_halves (aesEncrypt _ _), List.take_left' (length_b8 _),
    List.drop_left' (length_b8 _), b8_xor, b8_ofNat, List.map_set]

private theorem unwrapBlock_eq (key : List (BitVec 8)) (hk : key.length = 32) (A : BitVec 64)
    (R : List (BitVec 64)) (hn : R.length < 2 ^ 64) {i : Nat} (hi : i < R.length) (j : Nat) :
    toBytes (unwrapBlock R.length (join 256 key) (A, R) (BitVec.ofNat 64 j) (BitVec.ofNat 64 (i + 1))) =
      uStep256 key R.length (toBytes (A, R)) (j * R.length + i) := by
  have hm : (j * R.length + i) % R.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp only [unwrapBlock, uStep256, toBytes, hm, index_eq hi hn, counter_eq, getElem!_map_b8 _ hi]
  rw [← b8_ofNat, ← b8_xor, ← split_append, ← aesDecrypt_eq key hk, split_halves (aesDecrypt _ _),
    List.take_left' (length_b8 _), List.drop_left' (length_b8 _), List.map_set]

/-- A fold of steps that keep `R`'s length and match `f`'s on bytes matches `f`'s fold. -/
private theorem foldl_toBytes {n : Nat} {ι κ : Type}
    (g : BitVec 64 × List (BitVec 64) → ι → BitVec 64 × List (BitVec 64))
    (f : List (BitVec 8) × List (List (BitVec 8)) → κ → List (BitVec 8) × List (List (BitVec 8)))
    (p : ι → κ → Prop) (hlen : ∀ s x, (g s x).2.length = s.2.length)
    (hstep : ∀ s x y, s.2.length = n → p x y → toBytes (g s x) = f (toBytes s) y) :
    ∀ {xs : List ι} {ys : List κ}, List.Forall₂ p xs ys → ∀ s, s.2.length = n →
      toBytes (xs.foldl g s) = ys.foldl f (toBytes s) ∧ (xs.foldl g s).2.length = n
  | _, _, .nil, _, hs => ⟨rfl, hs⟩
  | _, _, .cons hp h, s, hs => by
    rw [List.foldl_cons, List.foldl_cons, ← hstep s _ _ hs hp]
    exact foldl_toBytes g f p hlen hstep h _ ((hlen _ _).trans hs)

private theorem range_mul (m n : Nat) :
    List.range (m * n) = (List.range m).flatMap fun j => (List.range n).map (j * n + ·) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]; simp

private theorem wrapRound_length (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j : BitVec 64) :
    (wrapRound n key s j).2.length = s.2.length := by
  rw [wrapRound]
  generalize (List.range' 1 n).map (BitVec.ofNat 64) = is
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih]; simp [wrapBlock]

private theorem unwrapRound_length (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j : BitVec 64) :
    (unwrapRound n key s j).2.length = s.2.length := by
  rw [unwrapRound]
  generalize (List.range' 1 n).reverse.map (BitVec.ofNat 64) = is
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih]; simp [unwrapBlock]

/-- A round's words `i` and the counts `j * n + (i - 1)` they stand for. -/
private def Counts (n j : Nat) (x : BitVec 64) (y : Nat) : Prop :=
  ∃ i < n, x = BitVec.ofNat 64 (i + 1) ∧ y = j * n + i

private theorem forall₂_range (n j : Nat) :
    List.Forall₂ (Counts n j) ((List.range' 1 n).map (BitVec.ofNat 64)) ((List.range n).map (j * n + ·)) := by
  rw [List.range'_eq_map_range, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun i hi => ⟨i, List.mem_range.1 hi, by simp [Nat.add_comm], rfl⟩

private theorem wrapRound_eq (key : List (BitVec 8)) (hk : key.length = 32) {n : Nat} (hn : n < 2 ^ 64)
    (s : BitVec 64 × List (BitVec 64)) (hs : s.2.length = n) (j : Nat) :
    toBytes (wrapRound n (join 256 key) s (BitVec.ofNat 64 j)) =
      ((List.range n).map (j * n + ·)).foldl (wStep256 key n) (toBytes s) := by
  refine (foldl_toBytes _ _ (Counts n j) (fun s x => by simp [wrapBlock]) ?_ (forall₂_range n j) s hs).1
  rintro ⟨A, R⟩ x y hs ⟨i, hi, rfl, rfl⟩
  simp only at hs; subst hs
  exact wrapBlock_eq key hk A R hn hi j

private theorem unwrapRound_eq (key : List (BitVec 8)) (hk : key.length = 32) {n : Nat} (hn : n < 2 ^ 64)
    (s : BitVec 64 × List (BitVec 64)) (hs : s.2.length = n) (j : Nat) :
    toBytes (unwrapRound n (join 256 key) s (BitVec.ofNat 64 j)) =
      ((List.range n).map (j * n + ·)).reverse.foldl (uStep256 key n) (toBytes s) := by
  rw [unwrapRound, List.map_reverse]
  refine (foldl_toBytes _ _ (Counts n j) (fun s x => by simp [unwrapBlock]) ?_
    (List.rel_reverse (forall₂_range n j)) s hs).1
  rintro ⟨A, R⟩ x y hs ⟨i, hi, rfl, rfl⟩
  simp only at hs; subst hs
  exact unwrapBlock_eq key hk A R hn hi j

private theorem wrapRounds_eq (key : List (BitVec 8)) (hk : key.length = 32) {n : Nat} (hn : n < 2 ^ 64)
    (s : BitVec 64 × List (BitVec 64)) (hs : s.2.length = n) :
    toBytes (([0, 1, 2, 3, 4, 5] : List (BitVec 64)).foldl (wrapRound n (join 256 key)) s) =
        (List.range (6 * n)).foldl (wStep256 key n) (toBytes s) ∧
      (([0, 1, 2, 3, 4, 5] : List (BitVec 64)).foldl (wrapRound n (join 256 key)) s).2.length = n := by
  rw [range_mul, List.foldl_flatMap]
  refine foldl_toBytes _ _ (fun x y => x = BitVec.ofNat 64 y) (wrapRound_length _ _) ?_ ?_ s hs
  · rintro s x y hs rfl; exact wrapRound_eq key hk hn s hs y
  · rw [show List.range 6 = [0, 1, 2, 3, 4, 5] by decide]
    exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))

private theorem unwrapRounds_eq (key : List (BitVec 8)) (hk : key.length = 32) {n : Nat} (hn : n < 2 ^ 64)
    (s : BitVec 64 × List (BitVec 64)) (hs : s.2.length = n) :
    toBytes (([5, 4, 3, 2, 1, 0] : List (BitVec 64)).foldl (unwrapRound n (join 256 key)) s) =
        (List.range (6 * n)).reverse.foldl (uStep256 key n) (toBytes s) ∧
      (([5, 4, 3, 2, 1, 0] : List (BitVec 64)).foldl (unwrapRound n (join 256 key)) s).2.length = n := by
  rw [range_mul, List.reverse_flatMap, List.foldl_flatMap]
  refine foldl_toBytes _ _ (fun x y => x = BitVec.ofNat 64 y) (unwrapRound_length _ _) ?_ ?_ s hs
  · rintro s x y hs rfl; exact unwrapRound_eq key hk hn s hs y
  · rw [show (List.range 6).reverse = [5, 4, 3, 2, 1, 0] by decide]
    exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))

/-- `aesWrapKey` under any IV is W. -/
private theorem aesWrapKey_kwW (key iv p : List (BitVec 8)) (hw : KwW256Inputs key iv p) :
    aesWrapKey (join 256 key) iv p = kwW256 key iv p hw := by
  obtain ⟨hk, hiv, _, h8, hn⟩ := hw
  have hr := wrapRounds_eq key hk hn (join 64 iv, split (p.length / 8) 64 (join (8 * p.length) p))
    (length_split _ _ _)
  change _ =
    let s := (List.range (6 * (p.length / 8))).foldl (wStep256 key (p.length / 8)) (iv, semiblocks p)
    s.1 ++ s.2.flatten
  rw [aesWrapKey]
  simp only
  rw [split_words _ (by simp only [List.length_append, List.length_singleton, hr.2]; omega)]
  have h := hr.1
  simp only [toBytes, split_semiblocks p h8, b8_join iv hiv] at h
  rw [← h]
  simp

private theorem aesUnwrapKeyUnchecked_eq (key c : List (BitVec 8)) (hw : KwW256Inputs key (c.take 8) (c.drop 8)) :
    let r := aesUnwrapKeyUnchecked (join 256 key) c
    (b8 r.1, (r.2.map b8).flatten) = kwWInv256 key (c.take 8) (c.drop 8) hw ∧
      r.2.length = c.length / 8 - 1 := by
  obtain ⟨hk, ht, h16, h8, hn⟩ := id hw
  have hd : (c.drop 8).length = c.length - 8 := by simp
  rw [hd] at h16 h8 hn
  have e : (c.length - 8) / 8 = c.length / 8 - 1 := by omega
  have hr := unwrapRounds_eq key hk (n := c.length / 8 - 1) (by omega)
    (join 64 (c.take 8), split ((c.length - 8) / 8) 64 (join (8 * (c.length - 8)) (c.drop 8)))
    (by rw [length_split, e])
  have h := hr.1
  have hs := split_semiblocks (c.drop 8) (by omega)
  rw [hd] at hs
  simp only [toBytes, hs, b8_join (c.take 8) (by simp; omega)] at h
  refine ⟨?_, hr.2⟩
  change _ =
    let s := (List.range (6 * ((c.drop 8).length / 8))).reverse.foldl
      (uStep256 key ((c.drop 8).length / 8)) (c.take 8, semiblocks (c.drop 8))
    (s.1, s.2.flatten)
  rw [hd, e, ← h]
  rfl

/-! ## KW -/

/-- cryptol-specs' `aesWrapKey` is KW-AE, for a plaintext of at least two semiblocks. -/
theorem aesWrapKey_eq (key p : List (BitVec 8)) (h : KwAE256Inputs key p) :
    aesWrapKey (join 256 key) DefaultIV p = kwAE256 key p h :=
  aesWrapKey_kwW key DefaultIV p h.w

/-- cryptol-specs' `aesUnwrapKey` is KW-AD, for a ciphertext of at least three
semiblocks, with a failure's zeros for KW-AD's `none`. -/
theorem aesUnwrapKey_eq (key c : List (BitVec 8)) (h : KwAD256Inputs key c) :
    aesUnwrapKey (join 256 key) DefaultIV c =
      match kwAD256 key c h with
      | some p => (true, p)
      | none => (false, List.replicate (c.length - 8) 0) := by
  obtain ⟨hu, hl⟩ := aesUnwrapKeyUnchecked_eq key c h.w
  obtain ⟨_, h24, h8, _⟩ := id h
  rw [kwAD256, ← hu, aesUnwrapKey]
  simp only
  have hi : (join 64 DefaultIV = (aesUnwrapKeyUnchecked (join 256 key) c).1) ↔
      b8 (aesUnwrapKeyUnchecked (join 256 key) c).1 = icv1 := by
    rw [← b8_inj, b8_join _ rfl, eq_comm]; exact Iff.rfl
  rw [split_words _ (by rw [hl]; omega)]
  by_cases h : b8 (aesUnwrapKeyUnchecked (join 256 key) c).1 = icv1
  · rw [ite_eq_left (hi.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hi.1 h')), ite_eq_right h]

/-! ## KWP -/

private theorem join_setWidth (bs : List (BitVec 8)) (h : bs.length = 16) {n : Nat} (hn : n = 16) :
    split 16 8 ((join (8 * n) bs).setWidth 128) = bs := by
  subst hn
  rw [BitVec.setWidth_eq]
  exact split_join bs h (le_refl _)

/-- cryptol-specs' `aesWrapKeyPadded` is KWP-AE, for a plaintext of 1 to
`2^32 - 1` bytes and the padding `m` its type admits. -/
theorem aesWrapKeyPadded_eq (key p : List (BitVec 8)) (m : Nat) (h : KwpAE256Inputs key p)
    (hm : (p.length + m) % 8 = 0) (hm7 : m ≤ 7) :
    aesWrapKeyPadded m (join 256 key) AlternativeIV p = kwpAE256 key p h := by
  obtain ⟨hk, h1, h32⟩ := id h
  have hpad : padPlaintext m p = kwpPad p := by
    rw [padPlaintext, kwpPad, show m = (8 - p.length % 8) % 8 by omega]
  have hP : (kwpPad p).length = p.length + m := by simp [← hpad, padPlaintext]
  have hsz : split 4 8 (BitVec.ofNat 32 p.length) = be32 p.length := split_ofNat (parts := 4) (by omega) _
  have hA : (icv2 ++ be32 p.length).length = 8 := by simp [icv2, length_be32]
  rw [aesWrapKeyPadded, kwpAE256]
  simp only [hpad, hsz, show AlternativeIV = icv2 from rfl]
  by_cases hp : p.length ≤ 8
  · rw [ite_eq_left (by omega), dite_eq_left hp]
    have h8 : p.length + m = 8 := by omega
    rw [aesEncrypt_eq key hk, join_setWidth _ (by rw [List.length_append, hA, hP]; omega) (by omega),
      show p.length + m + 8 - 16 = 0 by omega, List.replicate_zero, List.append_nil]
  · rw [ite_eq_right (by omega), dite_eq_right hp, show max 16 (p.length + m) = p.length + m by omega, Nat.sub_self, Nat.sub_self, List.replicate_zero,
      List.append_nil, List.drop_zero, aesWrapKey_kwW key _ _ (h.w hp)]

private theorem toNat_join32 (l : List (BitVec 8)) (h : l.length = 4) : (join 32 l).toNat = ofBe l := by
  have := ofBe_lt l
  rw [h] at this
  rw [join, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

private theorem be32_ofBe (l : List (BitVec 8)) (h : l.length = 4) : be32 (ofBe l) = l :=
  (split_ofNat (parts := 4) (by omega) _).symm.trans (split_join l h (n := 32) (by omega))

/-- The integrity check on what W⁻¹ or one block decrypts, `a` then `pl`. -/
private theorem padded_check (a pl : List (BitVec 8)) {n : Nat} (ha : a.length = 8) (hp : pl.length = n - 8)
    (h16 : 16 ≤ n) (h8 : n % 8 = 0) (h32 : n < 2 ^ 32) :
    (((a ++ pl).take 4 == AlternativeIV && decide (BitVec.ofNat 32 n - 16 < join 32 (((a ++ pl).drop 4).take 4)) &&
        decide (join 32 (((a ++ pl).drop 4).take 4) ≤ BitVec.ofNat 32 n - 8) &&
        ((a ++ pl).drop 8).zipIdx.all fun (x, i) =>
          decide (BitVec.ofNat 32 i < join 32 (((a ++ pl).drop 4).take 4)) || x == 0) = true) ↔
      a.take 4 = icv2 ∧ 8 * (n / 8 - 1 - 1) < ofBe (a.drop 4) ∧ ofBe (a.drop 4) ≤ 8 * (n / 8 - 1) ∧
        ∀ b ∈ pl.drop (ofBe (a.drop 4)), b = 0 := by
  have h4 : (a.drop 4).length = 4 := by simp [ha]
  have e1 : (a ++ pl).take 4 = a.take 4 := List.take_append_of_le_length (by omega)
  have e2 : ((a ++ pl).drop 4).take 4 = a.drop 4 := by
    rw [List.drop_append_of_le_length (by omega), List.take_left' h4]
  have e3 : (a ++ pl).drop 8 = pl := List.drop_left' ha
  rw [e1, e2, e3]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.lt_def, BitVec.le_def, toNat_join32 _ h4,
    and_assoc, show AlternativeIV = icv2 from rfl]
  generalize ofBe (a.drop 4) = m
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (16 : BitVec 32).toNat = 16 from rfl]; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (8 : BitVec 32).toNat = 8 from rfl]; omega
  · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat]
    constructor
    · intro h b hb
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
      rw [List.getElem?_drop] at hj
      have hl : m + j < pl.length := (List.getElem?_eq_some_iff.1 hj).1
      have := h (b, m + j) (List.mem_zipIdx_iff_getElem?.2 hj)
      simp only at this
      exact this.resolve_left (by omega)
    · rintro h ⟨x, i⟩ hx
      have hx := List.mem_zipIdx_iff_getElem?.1 hx
      have hl : i < pl.length := (List.getElem?_eq_some_iff.1 hx).1
      by_cases hi : i < m
      · left; omega
      · right
        refine h x (List.mem_iff_getElem?.2 ⟨i - m, ?_⟩)
        rw [List.getElem?_drop, show m + (i - m) = i by omega]; exact hx

/-- cryptol-specs' `aesUnwrapKeyPadded` is KWP-AD, for a ciphertext of at least
two semiblocks whose length fits 32 bits: the plaintext's size and the
plaintext with its zeros, or a failure's zeros for KWP-AD's `none`. -/
theorem aesUnwrapKeyPadded_eq (key c : List (BitVec 8)) (h : KwpAD256Inputs key c) :
    aesUnwrapKeyPadded (join 256 key) AlternativeIV c =
      match kwpAD256 key c h with
      | some p => (true, be32 p.length, p ++ List.replicate (c.length - 8 - p.length) 0)
      | none => (false, List.replicate 4 0, List.replicate (c.length - 8) 0) := by
  obtain ⟨hk, h16, h8, h32⟩ := id h
  obtain ⟨a, pl, ha, hp, hS, hD⟩ : ∃ a pl : List (BitVec 8), a.length = 8 ∧ pl.length = c.length - 8 ∧
      (if c.length = 16 then
          split 16 8 (aesDecrypt ((join (8 * c.length) c).setWidth 128) (join 256 key)) ++
            List.replicate (c.length - 16) 0
        else
          (split (max 24 c.length) 8 (join (8 * max 24 c.length)
            ([(aesUnwrapKeyUnchecked (join 256 key) (c ++ List.replicate (max 24 c.length - c.length) 0)).1] ++
              (aesUnwrapKeyUnchecked (join 256 key) (c ++ List.replicate (max 24 c.length - c.length) 0)).2))).drop
            (max 24 c.length - c.length)) = a ++ pl ∧
      (if hn : c.length / 8 - 1 = 1 then
          ((aesBlockDecrypt .AES_256 key c).take 8, (aesBlockDecrypt .AES_256 key c).drop 8)
        else kwWInv256 key (c.take 8) (c.drop 8) (h.w hn)) = (a, pl) := by
    by_cases h' : c.length = 16
    · have hl : (aesBlockDecrypt .AES_256 key c).length = 16 := by simp [aesBlockDecrypt, leQuad32ToBytes]
      refine ⟨_, _, ?_, ?_, ?_, dite_eq_left (by omega)⟩
      · rw [List.length_take, hl]; rfl
      · rw [List.length_drop, hl, h']
      · rw [ite_eq_left h', aesDecrypt_eq key hk, join_setWidth _ h' h', h', Nat.sub_self, List.replicate_zero,
          List.append_nil, List.take_append_drop]
    · obtain ⟨hu, hl⟩ := aesUnwrapKeyUnchecked_eq key c (h.w (by omega))
      refine ⟨_, _, length_b8 _, ?_, ?_, (dite_eq_right (by omega)).trans hu.symm⟩
      · rw [length_flatten_b8, hl]; omega
      · rw [ite_eq_right h', show max 24 c.length = c.length by omega, Nat.sub_self, List.replicate_zero,
          List.append_nil, List.drop_zero,
          split_words _ (by rw [List.length_append, List.length_singleton, hl]; omega)]
        simp
  have hc := padded_check a pl ha hp h16 h8 h32
  rw [aesUnwrapKeyPadded, kwpAD256]
  simp only [hS, hD]
  by_cases hv : a.take 4 = icv2 ∧ 8 * (c.length / 8 - 1 - 1) < ofBe (a.drop 4) ∧
      ofBe (a.drop 4) ≤ 8 * (c.length / 8 - 1) ∧ ∀ b ∈ pl.drop (ofBe (a.drop 4)), b = 0
  · rw [ite_eq_left (hc.2 hv), ite_eq_left hv]
    have hm : (pl.take (ofBe (a.drop 4))).length = ofBe (a.drop 4) := by rw [List.length_take]; omega
    have hz : pl.drop (ofBe (a.drop 4)) = List.replicate (c.length - 8 - ofBe (a.drop 4)) 0 :=
      List.eq_replicate_iff.2 ⟨by rw [List.length_drop, hp], hv.2.2.2⟩
    simp only [hm]
    rw [← hz, List.take_append_drop, be32_ofBe _ (by simp [ha]), List.drop_left' ha,
      List.drop_append_of_le_length (by omega), List.take_left' (by simp [ha])]
  · rw [ite_eq_right (fun h => hv (hc.1 h)), ite_eq_right hv]

/-! ## Every AES key size's KW and KWP, at AES-256

`kwAE`, `kwAD`, `kwpAE` and `kwpAD`, in which rind's `key_wrap::AesKek`
theorems are stated, are the definitions proven above on their domains. -/

theorem kwAE_aes256 (key p : List (BitVec 8)) (h : KwAE256Inputs key p) :
    kwAE .AES_256 key p = kwAE256 key p h := rfl

theorem kwAD_aes256 (key c : List (BitVec 8)) (h : KwAD256Inputs key c) :
    kwAD .AES_256 key c = kwAD256 key c h := rfl

theorem kwpAE_aes256 (key p : List (BitVec 8)) (h : KwpAE256Inputs key p) :
    kwpAE .AES_256 key p = kwpAE256 key p h := rfl

theorem kwpAD_aes256 (key c : List (BitVec 8)) (h : KwpAD256Inputs key c) :
    kwpAD .AES_256 key c = kwpAD256 key c h := rfl

end rind.cryptol
