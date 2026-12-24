module

import VerifiedGarbage.Proof.Weierstrass.Words
public import VerifiedGarbage.Spec.Hmac
public import VerifiedGarbage.Proof.Framework.Bswap
public import VerifiedGarbage.Spec.Ecdsa.Generic
public import VerifiedGarbage.Spec.P256
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# Deterministic ECDSA: big-endian numbers

A number's encoding is determined by its value (`toBytes_ofBytes`), and a
number's value by its encoding (`ofBytes_toBytes`); and, for any curve,
`bits2int` of at least `rlen` bytes, from its leftmost `rlen`
(`hashToInt_takeR`), and `bits2octets` of a hash shorter than `n`, which
is the hash after zero bytes (`bits2octets_short`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979

open VG VG.Proof.Weierstrass

/-- The bytes at an address, whichever specification names them. -/
theorem ecdsa_bytesAt : Spec.Ecdsa.bytesAt = Spec.Sha256.bytesAt := rfl

theorem toBytes_succ (len x : Nat) :
    Spec.Weierstrass.toBytes (len + 1) x = BitVec.ofNat 8 (x >>> (8 * len)) :: Spec.Weierstrass.toBytes len x := by
  simp only [Spec.Weierstrass.toBytes, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons]

theorem toBytes_add (len a y : Nat) :
    Spec.Weierstrass.toBytes len (a * 2 ^ (8 * len) + y) = Spec.Weierstrass.toBytes len y := by
  simp only [Spec.Weierstrass.toBytes]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < len := by simpa using hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e : a * 2 ^ (8 * len) = (a * 2 ^ (8 * (len - i - 1)) * 2 ^ 8) * 2 ^ (8 * i) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega_using [hi]
  rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem ofBytes_single (b : Byte) : Spec.Weierstrass.ofBytes [b] = b.toNat := by
  simp [Spec.Weierstrass.ofBytes]

theorem pow256 (n : Nat) : (256 : Nat) ^ n = 2 ^ (8 * n) := by
  rw [Nat.pow_mul]

theorem ofBytes_lt : ∀ l : List Byte, Spec.Weierstrass.ofBytes l < 2 ^ (8 * l.length)
  | [] => by decide
  | b :: l => by
    have := ofBytes_lt l
    have hb := b.isLt
    rw [show b :: l = [b] ++ l from rfl, ofBytes_append, ofBytes_single, pow256,
      List.length_append, List.length_singleton, Nat.mul_add, Nat.pow_add, Nat.mul_one]
    have : b.toNat * 2 ^ (8 * l.length) + 2 ^ (8 * l.length) ≤ 2 ^ 8 * 2 ^ (8 * l.length) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [])
    omega_arith

theorem toBytes_ofBytes : ∀ (l : List Byte), Spec.Weierstrass.toBytes l.length (Spec.Weierstrass.ofBytes l) = l
  | [] => rfl
  | b :: l => by
    have hl := ofBytes_lt l
    have hb := b.isLt
    rw [show b :: l = [b] ++ l from rfl, ofBytes_append, ofBytes_single, pow256,
      List.length_append, List.length_singleton, Nat.add_comm 1, toBytes_succ, toBytes_add, toBytes_ofBytes l]
    refine congrArg (· :: l) ?_
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hl, Nat.zero_add, Nat.mod_eq_of_lt hb]

theorem toBytes_mod (len x : Nat) : Spec.Weierstrass.toBytes len x = Spec.Weierstrass.toBytes len (x % 2 ^ (8 * len)) := by
  conv => lhs; rw [← Nat.div_add_mod x (2 ^ (8 * len)), Nat.mul_comm]
  exact toBytes_add _ _ _

/-- A number below `2^(8 len)` is the number of its `len` bytes. -/
theorem ofBytes_toBytes : ∀ (len x : Nat), x < 2 ^ (8 * len) →
    Spec.Weierstrass.ofBytes (Spec.Weierstrass.toBytes len x) = x
  | 0, x, h => by simp only [Nat.mul_zero, Nat.pow_zero] at h; simp [Spec.Weierstrass.toBytes, Spec.Weierstrass.ofBytes]; omega_using [h]
  | len + 1, x, h => by
    rw [toBytes_succ, show BitVec.ofNat 8 (x >>> (8 * len)) :: Spec.Weierstrass.toBytes len x =
        [BitVec.ofNat 8 (x >>> (8 * len))] ++ Spec.Weierstrass.toBytes len x from rfl, ofBytes_append,
      ofBytes_single, toBytes_mod, ofBytes_toBytes len _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp only [Spec.Weierstrass.toBytes, List.length_map, List.length_reverse, List.length_range, pow256,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have h₁ : x / 2 ^ (8 * len) < 2 ^ 8 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 8 + 8 * len = 8 * (len + 1) by omega_using []]
      exact h
    rw [Nat.mod_eq_of_lt h₁, Nat.mul_comm]
    exact Nat.div_add_mod x _

/-- The bytes of a number of `len` bytes, after `k` zero bytes. -/
theorem toBytes_pad (k len x : Nat) (hx : x < 2 ^ (8 * len)) :
    Spec.Weierstrass.toBytes (k + len) x = List.replicate k 0 ++ Spec.Weierstrass.toBytes len x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + len = (k + len) + 1 by omega_using [], toBytes_succ, ih, List.replicate_succ, List.cons_append]
    refine congrArg (· :: _) ?_
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega_using []) (by omega_using [])))]
    rfl

/-- A number with zero bytes before it. -/
theorem ofBytes_zeros (k : Nat) (l : List Byte) :
    Spec.Weierstrass.ofBytes (List.replicate k 0 ++ l) = Spec.Weierstrass.ofBytes l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, show (0 : Byte) :: (List.replicate k 0 ++ l) =
      [0] ++ (List.replicate k 0 ++ l) from rfl, ofBytes_append, ofBytes_single, ih]
    simp

/-- A number with zero bytes after it. -/
theorem ofBytes_append_zeros (l : List Byte) (k : Nat) :
    Spec.Weierstrass.ofBytes (l ++ List.replicate k 0) = Spec.Weierstrass.ofBytes l * 2 ^ (8 * k) := by
  have hz : Spec.Weierstrass.ofBytes (List.replicate k 0) = 0 := by
    have := ofBytes_zeros k []
    rwa [List.append_nil] at this
  rw [ofBytes_append, List.length_replicate, pow256, hz, Nat.add_zero]

/-! ## For any curve -/

/-- A hash of at least `R` bytes is the number of its leftmost `R`, shifted
right by the bits of them beyond `nBits`. -/
theorem hashToInt_takeR {C : Spec.Weierstrass.Curve} {R : Nat} (h₁ : Spec.Ecdsa.nBits C ≤ 8 * R)
    {h : List Byte} (hl : R ≤ h.length) :
    Spec.Ecdsa.hashToInt C h = Spec.Weierstrass.ofBytes (h.take R) >>> (8 * R - Spec.Ecdsa.nBits C) := by
  have hd : (h.drop R).length = h.length - R := List.length_drop
  have key : Spec.Weierstrass.ofBytes h =
      Spec.Weierstrass.ofBytes (h.take R) * 2 ^ (8 * (h.length - R)) + Spec.Weierstrass.ofBytes (h.drop R) := by
    conv => lhs; rw [← List.take_append_drop R h]
    rw [ofBytes_append, hd, pow256]
  rw [Spec.Ecdsa.hashToInt]
  by_cases hQ : 8 * h.length ≤ Spec.Ecdsa.nBits C
  · have hR : h.length = R := by omega_using [h₁, hl, hQ]
    simp only [hQ, ite_true]
    rw [show h.take R = h from List.take_of_length_le (by omega_using [h₁, hQ]),
      show 8 * R - Spec.Ecdsa.nBits C = 0 by omega_using [hl, hQ], Nat.shiftRight_zero]
  · simp only [hQ, ite_false]
    rw [key, show 8 * h.length - Spec.Ecdsa.nBits C = 8 * (h.length - R) + (8 * R - Spec.Ecdsa.nBits C) by
      omega_using [h₁, hl], Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (_ + _),
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (by have := ofBytes_lt (h.drop R); rwa [hd] at this), Nat.zero_add]

/-- A hash of `D` bytes, fewer than `n` has bits, is its number, below `n`. -/
theorem hashToInt_short {C : Spec.Weierstrass.Curve} {h : List Byte} (hl : 8 * h.length < Spec.Ecdsa.nBits C)
    (hn : C.n ≠ 0) : Spec.Ecdsa.hashToInt C h = Spec.Weierstrass.ofBytes h ∧ Spec.Weierstrass.ofBytes h < C.n := by
  refine ⟨by rw [Spec.Ecdsa.hashToInt]; simp only [show 8 * h.length ≤ Spec.Ecdsa.nBits C by omega_using [hl], ite_true],
    Nat.lt_of_lt_of_le (ofBytes_lt h) ?_⟩
  have h₁ : 2 ^ C.n.log2 ≤ C.n := (Nat.le_log2 hn).mp (Nat.le_refl _)
  have h₂ : Spec.Ecdsa.nBits C = C.n.log2 + 1 := rfl
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega_using []) (by omega_using [hl, h₂])) h₁

/-- A hash of at least `Q` bytes is the number of its leftmost `Q`, for a
curve whose `n` has `8 Q` bits. -/
theorem hashToInt_takeQ {C : Spec.Weierstrass.Curve} {Q : Nat} (hq : Spec.Ecdsa.nBits C = 8 * Q)
    {h : List Byte} (hl : Q ≤ h.length) :
    Spec.Ecdsa.hashToInt C h = Spec.Weierstrass.ofBytes (h.take Q) := by
  have hd : (h.drop Q).length = h.length - Q := List.length_drop
  have key : Spec.Weierstrass.ofBytes h =
      Spec.Weierstrass.ofBytes (h.take Q) * 2 ^ (8 * (h.length - Q)) + Spec.Weierstrass.ofBytes (h.drop Q) := by
    conv => lhs; rw [← List.take_append_drop Q h]
    rw [ofBytes_append, hd, pow256]
  rw [Spec.Ecdsa.hashToInt, hq]
  by_cases hQ : h.length = Q
  · rw [show h.take Q = h from List.take_of_length_le (by omega_using [hQ]), hQ]; simp
  · simp only [show ¬ 8 * h.length ≤ 8 * Q by omega_using [hl, hQ], ite_false]
    rw [key, show 8 * h.length - 8 * Q = 8 * (h.length - Q) by omega_using [], Nat.shiftRight_eq_div_pow,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (by have := ofBytes_lt (h.drop Q); rwa [hd] at this), Nat.zero_add]

/-- A number below `2^K < 2N` modulo `N`: itself if subtracting `N` borrows,
the difference `D` if not. -/
theorem mod_mathK (X N D K : Nat) (c : Bool) (hsum : D + N = X + 2 ^ K * c.toNat) (hD : D < 2 ^ K)
    (hX : X < 2 ^ K) (hN : 2 ^ K < 2 * N) : (if c then X else D) = X % N := by
  cases c
  · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hsum
    simp only [Bool.false_eq_true, ite_false]
    have hge : N ≤ X := by omega_using [hsum]
    have hlt : X - N < N := by omega_using [hX, hN]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    omega_using [hsum]
  · simp only [Bool.toNat_true, Nat.mul_one] at hsum
    simp only [ite_true]
    have hlt : X < N := by omega_using [hD, hsum]
    rw [Nat.mod_eq_of_lt hlt]

/-- A number below `2N` modulo `N`, as `mod_mathK`, from a subtraction of
`K` bits. -/
theorem mod_math2 (X N D K : Nat) (c : Bool) (hsum : D + N = X + 2 ^ K * c.toNat) (hD : D < 2 ^ K)
    (hX : X < 2 * N) : (if c then X else D) = X % N := by
  cases c
  · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hsum
    simp only [Bool.false_eq_true, ite_false]
    have hge : N ≤ X := by omega_using [hsum]
    have hlt : X - N < N := by omega_using [hX]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    omega_using [hsum]
  · simp only [Bool.toNat_true, Nat.mul_one] at hsum
    simp only [ite_true]
    have hlt : X < N := by omega_using [hD, hsum]
    rw [Nat.mod_eq_of_lt hlt]

/-! ## At P-256 -/

theorem nBits_p256 : Spec.Ecdsa.nBits Spec.P256.curve = 256 := by
  have h₁ : 255 ≤ Spec.P256.curve.n.log2 := (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h₂ : Spec.P256.curve.n.log2 < 256 := (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  show Spec.P256.curve.n.log2 + 1 = 256
  omega_using [h₁, h₂]

end VG.Proof.Ecdsa.Rfc6979
