module
public import Rind.S2nSha256
@[expose] public section
open rind.spec

/-!
# rind's HOL Light SHA-1 spec

`proofs/hol-light/sha1_spec.ml`'s FIPS 180-4 block function, transliterated:
HOL Light's `EL n l` is `l[n]!`, `word_rol` is `rotateLeft`, and `word_add` is
`+`, each grouped as the HOL Light is. Its `sha_choose` and `sha_maj` are
s2n-bignum's, which `Rind.S2nSha256` transliterates. The theorems rind's
armv7 SHA-1 proofs state are about these, and `block_words` proves this block
function is `Rind.HashSpec`'s.
-/

namespace rind.spec.holSha1

/-- `sha1_f`. -/
def f (t : Nat) (x y z : BitVec 32) : BitVec 32 :=
  if t < 20 then s2n.choose x y z
  else if 40 ≤ t ∧ t < 60 then s2n.maj x y z
  else x ^^^ (y ^^^ z)

/-- `sha1_k`. -/
def k (t : Nat) : BitVec 32 :=
  if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1
  else if t < 60 then 0x8f1bbcdc else 0xca62c1d6

/-- `sha1_msg_schedule`. -/
def msgSchedule (m : List (BitVec 32)) (t : Nat) : BitVec 32 :=
  if t < 16 then m[t]!
  else (msgSchedule m (t - 3) ^^^ (msgSchedule m (t - 8) ^^^
    (msgSchedule m (t - 14) ^^^ msgSchedule m (t - 16)))).rotateLeft 1
termination_by t
decreasing_by all_goals omega

/-- `sha1_working_step`. -/
def workingStep (g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (kw : BitVec 32)
    (h : List (BitVec 32)) : List (BitVec 32) :=
  [h[4]! + (h[0]!.rotateLeft 5 + (g h[1]! h[2]! h[3]! + kw)), h[0]!, h[1]!.rotateLeft 30,
   h[2]!, h[3]!]

/-- `sha1_compress_rounds`. -/
def compressRounds (m h : List (BitVec 32)) : Nat → List (BitVec 32)
  | 0 => h
  | t + 1 => workingStep (f t) (k t + msgSchedule m t) (compressRounds m h t)

/-- `sha1_block`. -/
def block (m h : List (BitVec 32)) : List (BitVec 32) :=
  let r := compressRounds m h 80
  [r[0]! + h[0]!, r[1]! + h[1]!, r[2]! + h[2]!, r[3]! + h[3]!, r[4]! + h[4]!]

/-- `sha1_hash_blocks`. -/
def hashBlocks (m : Nat → List (BitVec 32)) (h : List (BitVec 32)) : Nat → List (BitVec 32)
  | 0 => h
  | n + 1 => block (m n) (hashBlocks m h n)

/-! The bridge to `Rind.HashSpec`. -/

theorem f_eq (t : Nat) (x y z : BitVec 32) : f t x y z = sha1.f t x y z := by
  unfold f sha1.f
  rw [s2n.choose_eq, s2n.maj_eq]
  by_cases h20 : t < 20
  · simp [h20]
  · by_cases h40 : t < 40
    · simp [h20, h40, show ¬ (40 ≤ t ∧ t < 60) by omega, BitVec.xor_assoc]
    · by_cases h60 : t < 60
      · simp [h20, h40, h60, show 40 ≤ t by omega]
      · simp [h20, h40, h60, BitVec.xor_assoc]

theorem k_eq (t : Nat) : k t = sha1.K t := rfl

theorem msgSchedule_lt (m : List (BitVec 32)) {t : Nat} (ht : t < 16) : msgSchedule m t = m[t]! := by
  rw [msgSchedule]; simp [ht]

theorem msgSchedule_add16 (m : List (BitVec 32)) (t : Nat) :
    msgSchedule m (t + 16) = (msgSchedule m (t + 13) ^^^ msgSchedule m (t + 8) ^^^
      msgSchedule m (t + 2) ^^^ msgSchedule m t).rotateLeft 1 := by
  rw [msgSchedule]
  simp only [show ¬ t + 16 < 16 by omega, ite_false, show t + 16 - 3 = t + 13 by omega,
    show t + 16 - 8 = t + 8 by omega, show t + 16 - 14 = t + 2 by omega,
    show t + 16 - 16 = t by omega, BitVec.xor_assoc]

/-- The first `16 + k` words of `Rind.HashSpec`'s schedule, after `k` of its
steps, are `msgSchedule`'s. -/
theorem schedule_prefix (M : List (BitVec 32)) (hM : M.length = 16) (n : Nat) (hn : n ≤ 64) :
    let W := (List.range n).foldl
      (fun W t => W ++ [(W[t + 13]! ^^^ W[t + 8]! ^^^ W[t + 2]! ^^^ W[t]!).rotateLeft 1]) M
    W.length = 16 + n ∧ ∀ t < 16 + n, W[t]! = msgSchedule M t := by
  induction n with
  | zero =>
    refine ⟨by simpa using hM, fun t ht => ?_⟩
    simp [msgSchedule_lt M (show t < 16 by omega)]
  | succ n ih =>
    obtain ⟨hl, hW⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hX : (List.range n).foldl _ M = X at hl hW
    refine ⟨by simp [hl]; omega, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (16 + n) with h | h
    · rw [← hW t h]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show t < X.length by omega)]
    · have ht' : t = n + 16 := by omega
      subst ht'
      have last : ∀ v : BitVec 32, (X ++ [v])[n + 16]! = v := fun v => by
        simp [show n + 16 = X.length by omega]
      rw [last, msgSchedule_add16, hW _ (by omega), hW _ (by omega), hW _ (by omega), hW _ (by omega)]

theorem schedule_getElem (M : List (BitVec 32)) (hM : M.length = 16) {t : Nat} (ht : t < 80) :
    (sha1.schedule M)[t]! = msgSchedule M t :=
  (schedule_prefix M hM 64 le_rfl).2 t ht

/-- `Rind.HashSpec`'s round is `workingStep`. -/
theorem round_eq (s : List (BitVec 32)) (t : Nat) (w : BitVec 32) :
    [s[0]!.rotateLeft 5 + sha1.f t s[1]! s[2]! s[3]! + s[4]! + sha1.K t + w,
      s[0]!, s[1]!.rotateLeft 30, s[2]!, s[3]!] = workingStep (f t) (k t + w) s := by
  simp only [workingStep, f_eq, k_eq, List.cons.injEq, and_true]
  ac_rfl

theorem rounds_eq (M H : List (BitVec 32)) (hM : M.length = 16) (n : Nat) (hn : n ≤ 80) :
    (List.range n).foldl (fun (s : List (BitVec 32)) t =>
      [s[0]!.rotateLeft 5 + sha1.f t s[1]! s[2]! s[3]! + s[4]! + sha1.K t + (sha1.schedule M)[t]!,
        s[0]!, s[1]!.rotateLeft 30, s[2]!, s[3]!]) H =
    compressRounds M H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      compressRounds, schedule_getElem M hM (by omega)]
    exact round_eq _ _ _

theorem length_workingStep (g : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (kw : BitVec 32)
    (s : List (BitVec 32)) : (workingStep g kw s).length = 5 := rfl

theorem length_compressRounds (M H : List (BitVec 32)) (hH : H.length = 5) (n : Nat) :
    (compressRounds M H n).length = 5 := by
  cases n with
  | zero => exact hH
  | succ n => exact length_workingStep _ _ _

/-- rind's HOL Light block function is `Rind.HashSpec`'s, on a 64-byte block
and a 5-word hash value. -/
theorem block_words (H : List (BitVec 32)) (b : List Byte) (hH : H.length = 5) (hb : b.length = 64) :
    block (words b) H = sha1.compress H b := by
  have hM : (words b).length = 16 := by simp [words, hb]
  have hR := length_compressRounds (words b) H hH 80
  rw [sha1.compress, rounds_eq (words b) H hM 80 le_rfl, block]
  generalize compressRounds (words b) H 80 = R at *
  match R, H, hR, hH with
  | [r0, r1, r2, r3, r4], [h0, h1, h2, h3, h4], _, _ => rfl

theorem length_hashBlocks (m : Nat → List (BitVec 32)) (H : List (BitVec 32)) (hH : H.length = 5)
    (n : Nat) : (hashBlocks m H n).length = 5 := by
  cases n with
  | zero => exact hH
  | succ n => rfl

/-- The HOL Light hash of `n` blocks, the `i`th of which is the `i`th 64
bytes of `bytes` as big-endian words, is `Rind.HashSpec`'s. -/
theorem hashBlocks_eq (H : List (BitVec 32)) (hH : H.length = 5) (bytes : List Byte) :
    hashBlocks (fun i => words ((bytes.drop (64 * i)).take 64)) H (bytes.length / 64) =
      (blocks 64 bytes).foldl sha1.compress H := by
  rw [s2n.blocks_eq]
  suffices ∀ n ≤ bytes.length / 64,
      hashBlocks (fun i => words ((bytes.drop (64 * i)).take 64)) H n =
        ((List.range n).map fun i => (bytes.drop (64 * i)).take 64).foldl sha1.compress H from
    this _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hashBlocks, ih (by omega), List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
    apply block_words _ _ (length_hashBlocks _ _ hH _)
    simp only [List.length_take, List.length_drop]
    omega

end rind.spec.holSha1
