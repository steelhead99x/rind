module
public import Rind.Poly1305Limbs
public import Mathlib.Tactic
@[expose] public section

namespace rind.armv7.poly1305
open rind.spec

/-- The five radix-26 digits of a lane, least significant first. -/
structure Limbs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Limbs.value (x : Limbs) : Nat :=
  x.a + 2^26*x.b + 2^52*x.c + 2^78*x.d + 2^104*x.e

/-- One pass of the carry loop in `freeze`. -/
def Limbs.carry (x : Limbs) : Limbs :=
  let b := x.b + x.a / 2^26
  let c := x.c + b / 2^26
  let d := x.d + c / 2^26
  let e := x.e + d / 2^26
  ⟨x.a % 2^26 + 5*(e / 2^26), b % 2^26, c % 2^26, d % 2^26, e % 2^26⟩

theorem Limbs.carry_mod (x : Limbs) : x.carry.value ≡ x.value [MOD poly1305.p] := by
  simp only [Nat.ModEq, Limbs.value, Limbs.carry, poly1305.p]
  omega

/-- Every limb is below the radix after three passes, even when the two
loose lanes have just been added. -/
theorem Limbs.carry_three (x : Limbs) (ha : x.a < 2^28) (hb : x.b < 2^28)
    (hc : x.c < 2^28) (hd : x.d < 2^28) (he : x.e < 2^28) :
    x.carry.carry.carry.a < 2^26 ∧ x.carry.carry.carry.b < 2^26 ∧
    x.carry.carry.carry.c < 2^26 ∧ x.carry.carry.carry.d < 2^26 ∧
    x.carry.carry.carry.e < 2^26 := by
  let y := x.carry
  have hya : y.a < 2^26 + 25 := by dsimp [y, Limbs.carry]; omega
  have pass (z : Limbs) : z.carry.b < 2^26 ∧ z.carry.c < 2^26 ∧
      z.carry.d < 2^26 ∧ z.carry.e < 2^26 := by
    simp only [Limbs.carry]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  obtain ⟨hyb, hyc, hyd, hye⟩ := pass x
  change y.b < 2^26 at hyb
  change y.c < 2^26 at hyc
  change y.d < 2^26 at hyd
  change y.e < 2^26 at hye
  have hza : y.carry.a < 2^26 := by
    by_cases h : y.a < 2^26 <;> simp only [Limbs.carry] <;> omega
  obtain ⟨hzb, hzc, hzd, hze⟩ := pass y
  refine ⟨?_, pass y.carry⟩
  change y.carry.carry.a < 2^26
  generalize y.carry = z at hza hzb hzc hzd hze ⊢
  simp only [Limbs.carry]
  omega

/-- On normalized limbs, the final carry of x + 5 selects subtraction of
the prime. The low 130 bits are the candidate selected by the mask. -/
theorem freeze_select (x : Limbs) (ha : x.a < 2^26) (hb : x.b < 2^26)
    (hc : x.c < 2^26) (hd : x.d < 2^26) (he : x.e < 2^26) :
    let b := x.b + (x.a + 5) / 2^26
    let c := x.c + b / 2^26
    let d := x.d + c / 2^26
    let e := x.e + d / 2^26
    let y : Limbs := ⟨(x.a + 5) % 2^26, b % 2^26, c % 2^26, d % 2^26, e % 2^26⟩
    e / 2^26 ≤ 1 ∧ (if e / 2^26 = 0 then x.value else y.value) = x.value % poly1305.p := by
  intro b c d e y
  have hout : e / 2^26 ≤ 1 := by dsimp [e, d, c, b]; omega
  have hsum : y.value + 2^130*(e / 2^26) = x.value + 5 := by
    dsimp [Limbs.value, y, e, d, c, b]
    omega
  have hx : x.value < 2^130 := by dsimp [Limbs.value]; omega
  have hy : y.value < 2^130 := by dsimp [y, Limbs.value]; omega
  refine ⟨hout, ?_⟩
  by_cases hz : e / 2^26 = 0
  · rw [ite_eq_left hz, Nat.mod_eq_of_lt (by unfold poly1305.p; omega : x.value < poly1305.p)]
  · have he' : e / 2^26 = 1 := by omega
    rw [he'] at hsum
    have hp : poly1305.p ≤ x.value := by unfold poly1305.p; omega
    have hdif : x.value - poly1305.p = y.value := by unfold poly1305.p; omega
    rw [ite_eq_right hz, Nat.mod_eq_sub_mod hp, hdif, Nat.mod_eq_of_lt]
    unfold poly1305.p
    omega

/-- The 17-byte scratch in `load_lane` has a one byte immediately above
the message. Even for a full block the high digit fits in 25 bits. -/
theorem padded_block (b : List (BitVec 8)) (hb : b.length ≤ 16) :
    let t := (b ++ [1]) ++ List.replicate (16 - b.length) 0
    t.length = 17 ∧ poly1305.leNum t = poly1305.leNum b + 2^(8*b.length) ∧
    poly1305.leNum t < 2^129 := by
  dsimp only
  have zeros (n : Nat) : poly1305.leNum (List.replicate n 0) = 0 := by
    simp [poly1305.leNum, Nat.ofDigits_replicate_zero]
  have hv := poly1305.leNum_lt b
  have hp : 2^(8*b.length) ≤ 2^128 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 256 = 2^8 by decide, ← pow_mul] at hv
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  rw [poly1305.leNum_append, zeros, Nat.mul_zero, Nat.add_zero, vg.leNum_append_one]
  omega

/-- The unaligned loads at offsets 0, 3, 6, 9 and 13 in `load_lane`
partition all bits of its 17-byte scratch into four 26-bit digits and
one 32-bit digit. -/
theorem load_digits (t : BitVec 136) :
    (((t.extractLsb' 104 32 ++ ((t.extractLsb' 72 32 >>> 6).setWidth 26)) ++
        ((t.extractLsb' 48 32 >>> 4).setWidth 26)) ++
       ((t.extractLsb' 24 32 >>> 2).setWidth 26)) ++
      (t.extractLsb' 0 32).setWidth 26 = t := by bv_decide

/-- The masks used by key setup are the five digits of RFC 8439's clamp. -/
theorem clamp_limbs (k : BitVec 128) :
    (((((k.extractLsb' 96 32 >>> 8) &&& 0x00fffff).setWidth 26 ++
        (((k.extractLsb' 72 32 >>> 6) &&& 0x3f03fff).setWidth 26)) ++
       (((k.extractLsb' 48 32 >>> 4) &&& 0x3ffc0ff).setWidth 26)) ++
      (((k.extractLsb' 24 32 >>> 2) &&& 0x3ffff03).setWidth 26)) ++
      ((k.extractLsb' 0 32 &&& 0x3ffffff).setWidth 26) =
    (k &&& 0x0ffffffc0ffffffc0ffffffc0fffffff).setWidth 130 := by bv_decide

/-- The four little-endian words emitted by `fe1305x2_tobytearray`, after
its carries, are the low 128 bits of the lane. -/
theorem encode_limbs (a b c d : BitVec 26) (e : BitVec 32) :
    ((((d.setWidth 32 >>> 18) + (e <<< 8)) ++
      ((c.setWidth 32 >>> 12) + (d.setWidth 32 <<< 14))) ++
      ((b.setWidth 32 >>> 6) + (c.setWidth 32 <<< 20))) ++
      (a.setWidth 32 + (b.setWidth 32 <<< 26)) =
    ((((e ++ d) ++ c) ++ b) ++ a).setWidth 128 := by bv_decide

end rind.armv7.poly1305
