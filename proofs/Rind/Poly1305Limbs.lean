module
public import Rind.VgChaCha20Poly1305
public import Rind.Bytes
public import Mathlib.Tactic
@[expose] public section

open rind.spec

/-!
# Poly1305 in 64-bit limbs

What aws-lc's one-pass ChaCha20-Poly1305 routines compute on x86_64 and
aarch64 alike, which the proofs of both share. Both keep the accumulator in
three 64-bit limbs, `h0 + 2^64 h1 + 2^128 h2`, below `5 · 2^128` between
blocks; add a block and the one bit above it, which keeps it below
`7 · 2^128`; multiply it exactly by `r`, which clamping keeps below
`2^124`, into four limbs; and reduce the product `t` partly, to `reduce t`,
its low 130 bits plus five times the rest, which is `t` modulo `p` and again
below `5 · 2^128` (`reduce_mod`, `reduce_lt`), so that each block is a step
of RFC 8439's accumulator (`reduce_block`). They hash the AAD and the
ciphertext zero-padded to whole blocks, as RFC 8439's `macData` pads them:
`padBlocks`.
-/

namespace rind.spec.poly1305

/-- RFC 8439's accumulator from `a` over `x` zero-padded to whole 16-byte
blocks: each block, with the one bit above it, added, then times `r`,
modulo `p`. -/
def padBlocks (r a : Nat) (x : List (BitVec 8)) : Nat :=
  if h : x = [] then a else padBlocks r ((a + leNum (x.take 16) + 2 ^ 128) * r % p) (x.drop 16)
termination_by x.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_of_ne_nil h; omega

@[simp] theorem padBlocks_nil (r a : Nat) : padBlocks r a [] = a := by
  rw [padBlocks]; simp

theorem padBlocks_of_ne_nil (r a : Nat) {x : List (BitVec 8)} (h : x ≠ []) :
    padBlocks r a x = padBlocks r ((a + leNum (x.take 16) + 2 ^ 128) * r % p) (x.drop 16) := by
  rw [padBlocks, dite_eq_right_iff.2 (fun h' => absurd h' h)]

/-- A block of at most 16 bytes. -/
theorem padBlocks_block (r a : Nat) {x : List (BitVec 8)} (h0 : x ≠ []) (h16 : x.length ≤ 16) :
    padBlocks r a x = (a + leNum x + 2 ^ 128) * r % p := by
  rw [padBlocks_of_ne_nil _ _ h0, List.take_of_length_le h16, List.drop_eq_nil_of_le h16, padBlocks_nil]

/-- Whole blocks, then the rest. -/
theorem padBlocks_append (r : Nat) :
    ∀ (n a : Nat) (x y : List (BitVec 8)), x.length = 16 * n →
      padBlocks r a (x ++ y) = padBlocks r (padBlocks r a x) y
  | 0, a, x, y, hx => by
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega)
    simp
  | n + 1, a, x, y, hx => by
    have hne : x ≠ [] := by rintro rfl; simp at hx
    rw [padBlocks_of_ne_nil _ _ (by simp [hne]), padBlocks_of_ne_nil _ _ hne,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact padBlocks_append r n _ _ _ (by simp; omega)

/-- The first `i + 1` blocks of `x`, all whole. -/
theorem padBlocks_take_succ (r a i : Nat) (x : List (BitVec 8)) (h : 16 * (i + 1) ≤ x.length) :
    padBlocks r a (x.take (16 * (i + 1))) =
      (padBlocks r a (x.take (16 * i)) + leNum ((x.drop (16 * i)).take 16) + 2 ^ 128) * r % p := by
  have e : x.take (16 * (i + 1)) = x.take (16 * i) ++ (x.drop (16 * i)).take 16 := by
    rw [show 16 * (i + 1) = 16 * i + 16 by ring, List.take_add]
  rw [e, padBlocks_append r i _ _ _ (by simp; omega),
    padBlocks_block _ _ (by simp; omega) (by simp)]

/-- `x` is its whole blocks, then a partial one, if any. -/
theorem padBlocks_whole (r a : Nat) (x : List (BitVec 8)) (h : x.length % 16 = 0) :
    padBlocks r a x = padBlocks r a (x.take (16 * (x.length / 16))) := by
  rw [List.take_of_length_le (by omega)]

theorem padBlocks_partial (r a : Nat) (x : List (BitVec 8)) (h : x.length % 16 ≠ 0) :
    padBlocks r a x = (padBlocks r a (x.take (16 * (x.length / 16))) +
      leNum (x.drop (16 * (x.length / 16))) + 2 ^ 128) * r % p := by
  conv_lhs => rw [← List.take_append_drop (16 * (x.length / 16)) x]
  rw [padBlocks_append r (x.length / 16) _ _ _ (by simp; omega),
    padBlocks_block _ _ (by simp; omega) (by simp; omega)]

/-- From below `p`, the accumulator stays below `p`. -/
theorem padBlocks_lt (r : Nat) :
    ∀ (n a : Nat) (x : List (BitVec 8)), x.length ≤ n → a < p → padBlocks r a x < p
  | 0, a, x, hx, ha => by
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega)
    simpa
  | n + 1, a, x, hx, ha => by
    by_cases h : x = []
    · subst h; simpa
    · rw [padBlocks_of_ne_nil _ _ h]
      exact padBlocks_lt r n _ _ (by simp; omega) (Nat.mod_lt _ (by unfold p; norm_num))

/-- The partial reduction of a product `t`: its low 130 bits plus five times
the rest. -/
def reduce (t : Nat) : Nat := t % 2 ^ 130 + 5 * (t / 2 ^ 130)

theorem reduce_mod (t : Nat) : reduce t % p = t % p := by
  simp only [reduce, p]
  omega

/-- The accumulator plus a block, times an `r` below `2^124`, as clamping
leaves it, reduces below `5 · 2^128` again. -/
theorem reduce_lt {h r : Nat} (hh : h < 7 * 2 ^ 128) (hr : r < 2 ^ 124) : reduce (h * r) < 5 * 2 ^ 128 := by
  have : h * r < 7 * 2 ^ 128 * 2 ^ 124 := Nat.mul_lt_mul'' hh hr
  unfold reduce
  have := Nat.mod_lt (h * r) (by positivity : 0 < 2 ^ 130)
  omega

/-- A step of the accumulator: from `h`, which `a` is modulo `p`, a block
`m` and the one bit above it, times `r`, reduced. -/
theorem reduce_step (h a m r : Nat) (ha : h % p = a % p) :
    reduce ((h + m + 2 ^ 128) * r) % p = (a + m + 2 ^ 128) * r % p := by
  rw [reduce_mod]
  exact ((Nat.ModEq.add_right m ha).add_right _).mul_right r

/-- Poly1305's block step on an accumulator `h` below `5 · 2^128` that is `a`
modulo `p`: the block `m` and the one bit above it added exactly, then times
an `r` below `2^124`, as clamping leaves it, and reduced partly, is again
below `5 · 2^128`, and RFC 8439's next accumulator modulo `p`. -/
theorem reduce_block (h a m r : Nat) (hh : h < 5 * 2 ^ 128) (hm : m < 2 ^ 128) (hr : r < 2 ^ 124)
    (ha : h % p = a % p) :
    reduce ((h + m + 2 ^ 128) * r) < 5 * 2 ^ 128 ∧
      reduce ((h + m + 2 ^ 128) * r) % p = (a + m + 2 ^ 128) * r % p :=
  ⟨reduce_lt (by omega) hr, reduce_step _ _ _ _ ha⟩

/-- Three 64-bit limbs as a number. -/
def limbs (h0 h1 h2 : BitVec 64) : Nat := h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat

/-- `reduce` of four limbs, the low two below `2^64`: the low 130 bits are
the low two limbs and the third's low two bits, and the rest is the third's
other bits and the fourth a word up. -/
theorem reduce_limbs (t0 t1 t2 t3 : Nat) (h0 : t0 < 2 ^ 64) (h1 : t1 < 2 ^ 64) :
    reduce (t0 + 2 ^ 64 * t1 + 2 ^ 128 * t2 + 2 ^ 192 * t3) =
      t0 + 2 ^ 64 * t1 + 2 ^ 128 * (t2 % 4) + 5 * (t2 / 4 + 2 ^ 62 * t3) := by
  unfold reduce
  omega

theorem leNum_cons (b : BitVec 8) (l : List (BitVec 8)) : leNum (b :: l) = b.toNat + 256 * leNum l := by
  simp [leNum, Nat.ofDigits_cons]

theorem leNum_append (l l' : List (BitVec 8)) : leNum (l ++ l') = leNum l + 256 ^ l.length * leNum l' := by
  simp [leNum, Nat.ofDigits_append]

theorem leNum_lt (l : List (BitVec 8)) : leNum l < 256 ^ l.length := by
  simpa [leNum] using Nat.ofDigits_lt_base_pow_length (b := 256) (l := l.map (·.toNat)) (by norm_num)
    (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.isLt)

open VG.Spec.Poly1305 in
theorem bytesAt_length (m : VG.Mem) (a : VG.Addr) (n : Nat) : (bytesAt m a n).length = n := by
  simp [bytesAt]

open VG.Spec.Poly1305 in
/-- `n + k` bytes are the first `n`, then the `k` after them. -/
theorem bytesAt_add (m : VG.Mem) (a : VG.Addr) (n k : Nat) :
    bytesAt m a (n + k) = bytesAt m a n ++ bytesAt m (a + BitVec.ofNat 64 n) k := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

open VG.Spec.Poly1305 in
theorem bytesAt_take (m : VG.Mem) (a : VG.Addr) {n k : Nat} (h : k ≤ n) :
    (bytesAt m a n).take k = bytesAt m a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bytesAt_add, List.take_left' (bytesAt_length _ _ _)]

open VG.Spec.Poly1305 in
theorem bytesAt_drop (m : VG.Mem) (a : VG.Addr) {n k : Nat} (h : k ≤ n) :
    (bytesAt m a n).drop k = bytesAt m (a + BitVec.ofNat 64 k) (n - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bytesAt_add, List.drop_left' (bytesAt_length _ _ _), Nat.add_sub_cancel_left]

open VG.Spec.Poly1305 in
theorem bytesAt_succ (m : VG.Mem) (a : VG.Addr) (n : Nat) :
    bytesAt m a (n + 1) = m a :: bytesAt m (a + 1) n := by
  rw [Nat.add_comm, bytesAt_add]
  simp [bytesAt]

/-- `n` bytes of memory as a number are the little-endian number of the bytes. -/
theorem read_toNat (m : VG.Mem) (a : VG.Addr) (n : Nat) :
    (m.read a n).toNat = leNum (VG.Spec.Poly1305.bytesAt m a n) := by
  induction n generalizing a with
  | zero => simp [VG.Mem.read, VG.Spec.Poly1305.bytesAt, leNum]
  | succ n ih =>
    rw [bytesAt_succ, VG.Mem.read, BitVec.toNat_append, ih, leNum_cons,
      ← Nat.shiftLeft_add_eq_or_of_lt (m a).isLt, Nat.shiftLeft_eq]
    ring

theorem readW64_toNat (m : VG.Mem) (a : VG.Addr) :
    (m.readW a 64).toNat = leNum (VG.Spec.Poly1305.bytesAt m a 8) := by
  rw [VG.Mem.readW, BitVec.toNat_setWidth, read_toNat]
  have := Nat.mod_lt (leNum (VG.Spec.Poly1305.bytesAt m a 8)) (by positivity : 0 < 2 ^ 64)
  rw [Nat.mod_eq_of_lt]
  rw [← read_toNat]
  exact BitVec.isLt _

/-! ## RFC 8439's tag -/

/-- Bytes of one length that encode one number are the same bytes. -/
theorem leNum_inj : ∀ {a b : List (BitVec 8)}, a.length = b.length → leNum a = leNum b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    rw [leNum_cons, leNum_cons] at h
    have hx := x.isLt
    have hy := y.isLt
    have e : x = y := BitVec.eq_of_toNat_eq (by omega)
    subst e
    rw [leNum_inj (a := xs) (b := ys) (by simpa using hl) (by omega)]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl


/-- Zero bytes above a number leave it as it was. -/
theorem leNum_zeros (l : List (BitVec 8)) (k : Nat) : leNum (l ++ List.replicate k 0) = leNum l := by
  rw [leNum_append]
  simp [leNum]

/-- RFC 8439's padding of `x` to whole blocks is what `padBlocks` does to its partial block. -/
theorem padBlocks_pad16 (r a : Nat) (x y : List (BitVec 8)) :
    padBlocks r a (x ++ rind.spec.chacha20poly1305.pad16 x ++ y) = padBlocks r (padBlocks r a x) y := by
  obtain ⟨w, d, rfl, hw, hd⟩ : ∃ w d, x = w ++ d ∧ w.length = 16 * (x.length / 16) ∧ d.length = x.length % 16 :=
    ⟨_, _, (List.take_append_drop (16 * (x.length / 16)) x).symm, by simp; omega, by simp; omega⟩
  have hl : (w ++ d).length = w.length + d.length := List.length_append
  have hd' : d.length < 16 := by omega
  simp only [List.append_assoc]
  rw [padBlocks_append r ((w ++ d).length / 16) _ _ _ hw, padBlocks_append r ((w ++ d).length / 16) _ _ _ hw]
  by_cases h0 : d = []
  · subst h0
    have hp : rind.spec.chacha20poly1305.pad16 (w ++ []) = [] := by
      simp only [rind.spec.chacha20poly1305.pad16, List.replicate_eq_nil_iff]; simp at hl ⊢; omega
    rw [hp]; simp
  · have hpos : 0 < d.length := List.length_pos_of_ne_nil h0
    have hp : (rind.spec.chacha20poly1305.pad16 (w ++ d)).length = 16 - d.length := by
      simp only [rind.spec.chacha20poly1305.pad16, List.length_replicate]; omega
    rw [← List.append_assoc, padBlocks_append r 1 _ _ _ (by simp [hp]; omega),
      padBlocks_block r (padBlocks r a w) (x := d ++ rind.spec.chacha20poly1305.pad16 (w ++ d)) (by simp [h0])
        (by simp [hp]; omega), padBlocks_block r (padBlocks r a w) h0 (by omega)]
    simp only [rind.spec.chacha20poly1305.pad16, leNum_zeros]

/-- Poly1305's accumulator over whole blocks is `padBlocks`'. -/
theorem fold_padBlocks (r : Nat) (msg : List (BitVec 8)) (n : Nat) (hn : msg.length = 16 * n) :
    ∀ i ≤ n, (List.range i).foldl (fun a i =>
      (a + leNum ((msg.drop (16 * i)).take 16) + 2 ^ (8 * ((msg.drop (16 * i)).take 16).length)) * r % p) 0 =
      padBlocks r 0 (msg.take (16 * i))
  | 0, _ => by simp
  | i + 1, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, fold_padBlocks r msg n hn i (by omega),
      padBlocks_take_succ _ _ _ _ (by omega)]
    simp only [List.length_take, List.length_drop]
    rw [show min 16 (msg.length - 16 * i) = 16 by omega]

/-- The bytes of a 64-bit length. -/
theorem leNum_len (n : Nat) (h : n < 2 ^ 64) : leNum (BitVec.ofNat 64 n).toLEBytes = n := by
  show Nat.ofDigits 256 ((BitVec.ofNat 64 n).toLEBytes.map BitVec.toNat) = n
  rw [rind.spec.ofDigits_toLEBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- RFC 8439's tag over `macData`: `padBlocks` over the AAD, then the
ciphertext, then the lengths block, plus `s`. -/
theorem mac_macData (key aad ct : List (BitVec 8)) (haad : aad.length < 2 ^ 64) (hct : ct.length < 2 ^ 64) :
    rind.spec.poly1305.mac key (rind.spec.chacha20poly1305.macData aad ct) =
      (BitVec.ofNat 128 ((padBlocks (clamp (leNum (key.take 16))) (padBlocks (clamp (leNum (key.take 16))) 0 aad) ct +
        (aad.length + 2 ^ 64 * ct.length) + 2 ^ 128) * clamp (leNum (key.take 16)) % p +
          leNum (key.drop 16))).toLEBytes := by
  set r := clamp (leNum (key.take 16))
  have l8 : ∀ n, (BitVec.ofNat 64 n).toLEBytes.length = 8 := fun n => by simp
  have pa : (aad ++ rind.spec.chacha20poly1305.pad16 aad).length % 16 = 0 := by
    simp [rind.spec.chacha20poly1305.pad16]; omega
  have pc : (ct ++ rind.spec.chacha20poly1305.pad16 ct).length % 16 = 0 := by
    simp [rind.spec.chacha20poly1305.pad16]; omega
  have e : rind.spec.chacha20poly1305.macData aad ct = aad ++ rind.spec.chacha20poly1305.pad16 aad ++
      (ct ++ rind.spec.chacha20poly1305.pad16 ct ++
        ((BitVec.ofNat 64 aad.length).toLEBytes ++ (BitVec.ofNat 64 ct.length).toLEBytes)) := by
    simp [rind.spec.chacha20poly1305.macData]
  have hlen : (rind.spec.chacha20poly1305.macData aad ct).length =
      16 * ((rind.spec.chacha20poly1305.macData aad ct).length / 16) := by
    rw [e]; simp only [List.length_append, l8] at pa pc ⊢; omega
  unfold rind.spec.poly1305.mac
  simp only []
  rw [show ((rind.spec.chacha20poly1305.macData aad ct).length + 15) / 16 =
      (rind.spec.chacha20poly1305.macData aad ct).length / 16 by omega,
    fold_padBlocks r _ _ hlen _ le_rfl, ← hlen, List.take_length, e, padBlocks_pad16, padBlocks_pad16,
    padBlocks_block _ _ (by simp [← List.length_pos_iff, l8]) (by simp [l8]), leNum_append, l8,
    leNum_len _ haad, leNum_len _ hct]
  norm_num

/-- RFC 8439's tag over whole blocks: `padBlocks` over them, plus `s`. -/
theorem mac_whole (key msg : List (BitVec 8)) (h : msg.length % 16 = 0) :
    rind.spec.poly1305.mac key msg =
      (BitVec.ofNat 128 (padBlocks (clamp (leNum (key.take 16))) 0 msg + leNum (key.drop 16))).toLEBytes := by
  unfold rind.spec.poly1305.mac
  simp only []
  have hn : msg.length = 16 * (msg.length / 16) := by omega
  rw [show (msg.length + 15) / 16 = msg.length / 16 by omega, fold_padBlocks _ _ _ hn _ le_rfl, ← hn,
    List.take_length]

open Aeneas.Std in
/-- Masking two 64-bit words, as HACL*'s `poly1305_init` and
`low::generic::poly1305`'s `new` do, clamps `r` as RFC 8439 does. -/
theorem clamp_words (lo hi : U64) :
    (lo &&& 1152921487695413247#u64).val + 2^64 * (hi &&& 1152921487695413244#u64).val =
      rind.spec.poly1305.clamp (lo.val + 2^64 * hi.val) := by
  have hlo := lo.hBounds
  simp only [UScalarTy.numBits] at hlo
  unfold rind.spec.poly1305.clamp
  generalize hz : (lo.val + 2^64 * hi.val) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff = z
  have hm : z % 2^64 = (lo &&& 1152921487695413247#u64).val := by
    rw [← hz, Nat.and_mod_two_pow, UScalar.val_and]
    congr 1
    · omega
  have hd : z / 2^64 = (hi &&& 1152921487695413244#u64).val := by
    rw [← hz, Nat.and_div_two_pow, UScalar.val_and]
    congr 1
    · omega
  omega

/-! ## Carries from the top bits

`low::generic::poly1305`'s `add_carry` and `sub_borrow` take a carry or borrow
out of a 64-bit word from the top bits of its operands and result (Hacker's
Delight 2-13), so the compiler sees no comparison to branch on. -/

theorem bit63 (w : BitVec 64) : w.getLsbD 63 = decide (2 ^ 63 ≤ w.toNat) := by
  have hw := w.isLt
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : 2 ^ 63 ≤ w.toNat
  · rw [decide_eq_true h]; simp; omega
  · rw [decide_eq_false h]; simp; omega

theorem top_bit (w : BitVec 64) : (w >>> 63).toNat = (w.getLsbD 63).toNat := by
  have hw := w.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bit63]
  by_cases h : 2 ^ 63 ≤ w.toNat
  · rw [decide_eq_true h]; simp; omega
  · rw [decide_eq_false h]; simp; omega

theorem bool_cases (A : Bool) (P : Prop) [Decidable P] (h : A = decide P) :
    (A = true ∧ P) ∨ (A = false ∧ ¬ P) := by
  cases A <;> simp_all

set_option linter.unusedSimpArgs false in
/-- The carry out of `x + y + c`, for a carry in `c` of 0 or 1. -/
theorem top_carry (x y c : BitVec 64) (hc : c.toNat ≤ 1) :
    (((x &&& y) ||| ((x ||| y) &&& ~~~(x + y + c))) >>> 63).toNat =
      (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [top_bit]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show decide (63 < 64) = true from rfl, Bool.true_and]
  have hx := x.isLt; have hy := y.isLt
  have hs : (x + y + c).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_add]; omega
  rcases bool_cases _ _ (bit63 x) with ⟨ha, a⟩ | ⟨ha, a⟩ <;>
  rcases bool_cases _ _ (bit63 y) with ⟨hb, b⟩ | ⟨hb, b⟩ <;>
  rcases bool_cases _ _ (bit63 (x + y + c)) with ⟨hc', s⟩ | ⟨hc', s⟩ <;>
  rw [ha, hb, hc'] <;> simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.toNat_true,
    Bool.toNat_false] <;> omega

set_option linter.unusedSimpArgs false in
/-- The borrow out of `x - y - b`, for a borrow in `b` of 0 or 1. -/
theorem top_borrow (x y b : BitVec 64) (hb : b.toNat ≤ 1) :
    (((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y - b))) >>> 63).toNat =
      if x.toNat < y.toNat + b.toNat then 1 else 0 := by
  rw [top_bit]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    show decide (63 < 64) = true from rfl, Bool.true_and]
  have hx := x.isLt; have hy := y.isLt
  have hs : (x - y - b).toNat = (2 ^ 64 * 2 + x.toNat - y.toNat - b.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub]; omega
  rcases bool_cases _ _ (bit63 x) with ⟨ha, a⟩ | ⟨ha, a⟩ <;>
  rcases bool_cases _ _ (bit63 y) with ⟨he, e⟩ | ⟨he, e⟩ <;>
  rcases bool_cases _ _ (bit63 (x - y - b)) with ⟨hc', s⟩ | ⟨hc', s⟩ <;>
  rw [ha, he, hc'] <;> simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.toNat_true,
    Bool.toNat_false, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_not] <;>
    split_ifs <;> omega

/-- `x &&& !3` clears the low two bits. -/
theorem and_not3 (x : BitVec 64) : (x &&& ~~~3#64).toNat = x.toNat - x.toNat % 4 := by
  have e : x &&& ~~~3#64 = (x >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    by_cases h2 : i < 2
    · interval_cases i <;> simp
    · have : (3#64).getLsbD i = false := by
        rw [BitVec.getLsbD, BitVec.toNat_ofNat]
        apply Nat.testBit_lt_two_pow
        calc 3 % 2 ^ 64 = 3 := by norm_num
          _ < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [this, h2, show 2 + (i - 2) = i by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `x &&& 3` keeps the low two bits. -/
theorem and3 (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The low two bits of `a` above the rest of `b`, as `mul`'s reduction
shifts them. -/
theorem or_shift (a b : BitVec 64) :
    ((a <<< 62) ||| (b >>> 2)).toNat = a.toNat % 4 * 2 ^ 62 + b.toNat / 4 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb := b.isLt
  have h1 : a.toNat <<< 62 % 2 ^ 64 = (a.toNat % 4) <<< 62 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

/-- `a || b` as a number, bounded by the numbers of `a` and `b`. -/
theorem or_toNat (a b : Bool) :
    (a || b).toNat ≤ a.toNat + b.toNat ∧ a.toNat ≤ (a || b).toNat ∧ b.toNat ≤ (a || b).toNat ∧ a.toNat ≤ 1 ∧ b.toNat ≤ 1 := by
  cases a <;> cases b <;> simp

/-! ## `low::generic::poly1305`'s block multiplication -/

/-- `low::generic::poly1305`'s schoolbook product of an accumulator, three limbs
with the top one below 7, and a clamped `r`, two limbs below `2^60`: four
limbs, the top below `2^63`, whose carries never wrap. -/
theorem mul_limbs {h0 h1 h2 r0 r1 d0 d1 d2 d3 d4 e1 c e2 d01 d11 d21 d31 d41 e4 c1 e5 f1 c2 f2 c11
      f21 c21 o f3 : Nat}
    (hh0 : h0 < 2 ^ 64) (hh1 : h1 < 2 ^ 64) (hh : h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 < 7 * 2 ^ 128)
    (hr0 : r0 < 2 ^ 60) (hr1 : r1 < 2 ^ 60)
    (hd0 : d0 + 2 ^ 64 * d1 = r0 * h0) (hd0' : d0 < 2 ^ 64)
    (hd2 : d2 + 2 ^ 64 * d3 = r0 * h1) (hd2' : d2 < 2 ^ 64)
    (hd4 : d4 = r0 * h2 % 2 ^ 64)
    (he1 : e1 + 2 ^ 64 * c = d1 + d2) (he1' : e1 < 2 ^ 64)
    (he2 : e2 = ((d3 + d4) % 2 ^ 64 + c) % 2 ^ 64)
    (hd01 : d01 + 2 ^ 64 * d11 = r1 * h0) (hd01' : d01 < 2 ^ 64)
    (hd21 : d21 + 2 ^ 64 * d31 = r1 * h1) (hd21' : d21 < 2 ^ 64)
    (hd41 : d41 = r1 * h2 % 2 ^ 64)
    (he4 : e4 + 2 ^ 64 * c1 = d11 + d21) (he4' : e4 < 2 ^ 64)
    (he5 : e5 = ((d31 + d41) % 2 ^ 64 + c1) % 2 ^ 64)
    (hf1 : f1 + 2 ^ 64 * c2 = e1 + d01) (hf1' : f1 < 2 ^ 64)
    (hf2 : f2 + 2 ^ 64 * c11 = e2 + c2) (hf2' : f2 < 2 ^ 64)
    (hf21 : f21 + 2 ^ 64 * c21 = f2 + e4) (hf21' : f21 < 2 ^ 64)
    (ho : o ≤ c11 + c21) (ho2 : c21 ≤ o)
    (hf3 : f3 = (e5 + o) % 2 ^ 64) :
    d0 + 2 ^ 64 * f1 + 2 ^ 128 * f21 + 2 ^ 192 * f3 =
      (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) ∧ f3 < 2 ^ 63 := by
  have hh2 : h2 < 7 := by omega
  have p00 := Nat.mul_lt_mul'' hr0 hh0
  have p01 := Nat.mul_lt_mul'' hr0 hh1
  have p02 := Nat.mul_lt_mul'' hr0 hh2
  have p10 := Nat.mul_lt_mul'' hr1 hh0
  have p11 := Nat.mul_lt_mul'' hr1 hh1
  have p12 := Nat.mul_lt_mul'' hr1 hh2
  have hrb : r0 + 2 ^ 64 * r1 < 2 ^ 124 := by omega
  have htb := Nat.mul_lt_mul'' hh hrb
  have ht : (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) =
      r0 * h0 + 2 ^ 64 * (r0 * h1) + 2 ^ 128 * (r0 * h2) + 2 ^ 64 * (r1 * h0) + 2 ^ 128 * (r1 * h1) +
        2 ^ 192 * (r1 * h2) := by ring
  have hd1 : d1 < 2 ^ 60 := by omega
  have hd3 : d3 < 2 ^ 60 := by omega
  have hd11 : d11 < 2 ^ 60 := by omega
  have hd31 : d31 < 2 ^ 60 := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at hd4 hd41
  have hc : c ≤ 1 := by omega
  have hc1 : c1 ≤ 1 := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he2 he5
  have hc2 : c2 ≤ 1 := by omega
  have hc11 : c11 + c21 ≤ 1 := by omega
  have hE : d0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 = r0 * h0 + 2 ^ 64 * (r0 * h1) + 2 ^ 128 * (r0 * h2) := by
    omega
  have hE' : d01 + 2 ^ 64 * e4 + 2 ^ 128 * e5 = r1 * h0 + 2 ^ 64 * (r1 * h1) + 2 ^ 128 * (r1 * h2) := by
    omega
  have hsum : d0 + 2 ^ 64 * f1 + 2 ^ 128 * f21 + 2 ^ 192 * (e5 + o) =
      (d0 + 2 ^ 64 * e1 + 2 ^ 128 * e2) + 2 ^ 64 * (d01 + 2 ^ 64 * e4 + 2 ^ 128 * e5) := by omega
  rw [hE, hE'] at hsum
  have hsum' : d0 + 2 ^ 64 * f1 + 2 ^ 128 * f21 + 2 ^ 192 * (e5 + o) =
      (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) * (r0 + 2 ^ 64 * r1) := by rw [hsum, ht]; ring
  have hlt : e5 + o < 2 ^ 63 := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at hf3
  subst hf3
  exact ⟨hsum', hlt⟩

/-- `low::generic::poly1305`'s partial reduction of the four-limb product `t`:
the low 130 bits plus five times the rest, `reduce t`, in three limbs, with no
carry wrapping. -/
theorem reduce_carries {t d0 f1 f21 f3 i19 i20 c12 i24 i25 c22 i27 i29 i31 i32 c3 i33 i35 : Nat}
    (ht : t = d0 + 2 ^ 64 * f1 + 2 ^ 128 * f21 + 2 ^ 192 * f3) (hf3 : f3 < 2 ^ 63)
    (hd0 : d0 < 2 ^ 64) (hf1 : f1 < 2 ^ 64) (hf21 : f21 < 2 ^ 64)
    (h19 : i19 = f21 - f21 % 4)
    (h20 : i20 + 2 ^ 64 * c12 = d0 + i19) (h20' : i20 < 2 ^ 64)
    (h24 : i24 = f3 % 4 * 2 ^ 62 + f21 / 4)
    (h25 : i25 + 2 ^ 64 * c22 = i20 + i24) (h25' : i25 < 2 ^ 64)
    (h27 : i27 = (f3 + f3 / 4) % 2 ^ 64) (h29 : i29 = (i27 + c12) % 2 ^ 64)
    (h31 : i31 = (i29 + c22) % 2 ^ 64)
    (h32 : i32 + 2 ^ 64 * c3 = f1 + i31) (h32' : i32 < 2 ^ 64)
    (h33 : i33 = f21 % 4) (h35 : i35 = (i33 + c3) % 2 ^ 64) :
    i25 + 2 ^ 64 * i32 + 2 ^ 128 * i35 = reduce t := by
  rw [ht, reduce_limbs _ _ _ _ hd0 hf1]
  have hq := Nat.div_add_mod f21 4
  have ha := Nat.div_add_mod f3 4
  have hm := Nat.mod_lt f21 (by norm_num : 0 < 4)
  have hb := Nat.mod_lt f3 (by norm_num : 0 < 4)
  have hc12 : c12 ≤ 1 := by omega
  have hc22 : c22 ≤ 1 := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at h27
  rw [Nat.mod_eq_of_lt (by omega)] at h29
  rw [Nat.mod_eq_of_lt (by omega)] at h31
  have hc3 : c3 ≤ 1 := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at h35
  subst h19 h24 h27 h29 h31 h33 h35
  generalize f21 / 4 = q at *
  generalize f21 % 4 = m at *
  generalize f3 / 4 = a at *
  generalize f3 % 4 = b at *
  omega

/-! ## `low::generic::poly1305`'s final reduction -/

/-- `full_reduce`'s two low words: `h` itself when `h - p` borrows out of the
top word (`n = 1`), else the low words of `h - p`, are `h mod p`'s low 128
bits for any `h < 5 · 2^128`. -/
theorem full_reduce_limbs (h0 h1 h2 g0 g1 b0 b1 n : Nat) (h0l : h0 < 2 ^ 64) (h1l : h1 < 2 ^ 64)
    (g0l : g0 < 2 ^ 64) (g1l : g1 < 2 ^ 64) (hn : n ≤ 1)
    (e0 : g0 + (2 ^ 64 - 5) + 0 = h0 + 2 ^ 64 * b0) (e1 : g1 + (2 ^ 64 - 1) + b0 = h1 + 2 ^ 64 * b1)
    (e2 : 3 + b1 ≤ h2 + 2 ^ 64 * n) (e2' : h2 + 2 ^ 64 * n < 2 ^ 64 + 3 + b1) (hH : h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 < 5 * 2 ^ 128) :
    (if n = 1 then h0 + 2 ^ 64 * h1 else g0 + 2 ^ 64 * g1) =
      (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) % p % 2 ^ 128 := by
  have hp : p = 2 ^ 130 - 5 := rfl
  split
  · rename_i h1'
    subst h1'
    have hlt : h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hn0 : n = 0 := by omega
    subst hn0
    have hge : p ≤ h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 := by omega
    have hlt : h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 - p < p := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    omega

open Aeneas.Std in
/-- The mask `n - 1` keeps `x` when `n` is 1 and `y` when it is 0. -/
theorem mask_select (n x y : U64) (hn : n.val ≤ 1) :
    ((x.bv &&& ~~~(n.bv - 1#64)) ||| (y.bv &&& (n.bv - 1#64))).toNat = if n.val = 1 then x.val else y.val := by
  rcases (by omega : n.val = 0 ∨ n.val = 1) with h | h
  · have : n.bv = 0#64 := BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat, h]; rfl)
    simp [this, h]
  · have : n.bv = 1#64 := BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat, h]; rfl)
    simp [this, h]

end rind.spec.poly1305
