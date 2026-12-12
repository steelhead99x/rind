module
public import Rind.Armv7.Poly1305Encoding
public import Rind.Armv7.HaclPoly1305Buffer
@[expose] public section

/-!
# The 32-bit Poly1305 carry chain

Both reducers compute the same five columns. Xtensa accumulates the
low 28 bits and the rest separately. Each carry consumes the two sums
and the previous carry, producing the same digit and quotient as a
single wide addition. Only the last column needs a tighter bound, since
its carry gets multiplied by five.
-/

namespace rind.mcu.poly
open rind.spec
open rind.armv7.poly1305 (Limbs)

abbrev radix : Nat := 2^26
abbrev inputBound : Nat := 2^27 + 64
abbrev columnBound := 5 * inputBound * (5 * radix)

/-- The invariant between blocks, allowing the carry from the bottom limb. -/
def Acc (h : Limbs) : Prop :=
  h.a < radix ∧ h.b < radix + 64 ∧ h.c < radix ∧ h.d < radix ∧ h.e < radix

/-- Decompose the product of the shifted limb exactly as `mullo` and `mulhi` do. -/
theorem parts (x y : Nat) (hx : x < inputBound) (hy : y < 5 * radix) :
    let w := (x * 16 % 2^32) * y
    w < 2^64 ∧ w % 2^32 / 16 = x * y % 2^28 ∧ w / 2^32 = x * y / 2^28 := by
  intro w
  have hb := Nat.mul_lt_mul'' hx hy
  simp only [inputBound, radix] at hx hb
  have hw : w = x * y * 16 := by
    unfold w
    rw [Nat.mod_eq_of_lt (by omega : x * 16 < 2^32), Nat.mul_right_comm]
  rw [hw]
  omega

/-- In `split`, neither sum wraps. Recombining them gives the exact dot product. -/
theorem split_sum (p q r s t : Nat) (hp : p + q + r + s + t < columnBound) :
    let lo := p % 2^28 + q % 2^28 + r % 2^28 + s % 2^28 + t % 2^28
    let hi := p / 2^28 + q / 2^28 + r / 2^28 + s / 2^28 + t / 2^28
    lo < 5 * 2^28 ∧ hi < 2^30 ∧ lo + 2^28 * hi = p + q + r + s + t := by
  intro lo hi
  unfold columnBound inputBound radix at hp
  omega

/-- The carry step, including all intermediate bounds in `carry`. -/
theorem split_carry (lo hi c : Nat) (ha : lo < 5 * 2^28) (hb : hi < 2^30)
    (hc : c < 2^32) (h : lo + 2^28 * hi < columnBound) :
    let t := lo + c % radix
    let w := lo + 2^28 * hi + c
    t < 2^32 ∧ hi * 4 < 2^32 ∧ w / radix < 2^32 ∧
      t % radix = w % radix ∧ t / radix + c / radix + hi * 4 = w / radix := by
  unfold columnBound inputBound radix at h
  dsimp only [radix]
  omega

/-- The fifth carry is worth five units in the bottom limb, modulo the prime. -/
def carry (t : Limbs) : Limbs :=
  let b := t.b + t.a / radix
  let c := t.c + b / radix
  let d := t.d + c / radix
  let e := t.e + d / radix
  let a := t.a % radix + 5 * (e / radix)
  ⟨a % radix, b % radix + a / radix, c % radix, d % radix, e % radix⟩

theorem carry_mod (t : Limbs) : (carry t).value ≡ t.value [MOD poly1305.p] := by
  simp only [Nat.ModEq, Limbs.value, carry, radix, poly1305.p]
  omega

theorem carry_bounds (t : Limbs) (ha : t.a < columnBound) (hb : t.b < columnBound)
    (hc : t.c < columnBound) (hd : t.d < columnBound) (he : t.e < 5 * inputBound * radix) :
    let b := t.b + t.a / radix
    let c := t.c + b / radix
    let d := t.d + c / radix
    let e := t.e + d / radix
    t.a / radix < 2^32 ∧ b / radix < 2^32 ∧ c / radix < 2^32 ∧ d / radix < 2^32 ∧
      t.a % radix + 5 * (e / radix) < 2^32 ∧ Acc (carry t) := by
  unfold columnBound inputBound radix at ha hb hc hd
  unfold inputBound radix at he
  dsimp only [carry, Acc, radix]
  omega

/-- Five products fit, with the smaller multiplier bound in the last column. -/
theorem column_lt {a b c d e w x y z u k : Nat}
    (ha : a < inputBound) (hb : b < inputBound) (hc : c < inputBound) (hd : d < inputBound)
    (he : e < inputBound) (hw : w < k) (hx : x < k) (hy : y < k) (hz : z < k) (hu : u < k) :
    a*w + b*x + c*y + d*z + e*u < 5 * inputBound * k := by
  have := Nat.mul_lt_mul'' ha hw
  have := Nat.mul_lt_mul'' hb hx
  have := Nat.mul_lt_mul'' hc hy
  have := Nat.mul_lt_mul'' hd hz
  have := Nat.mul_lt_mul'' he hu
  rw [Nat.mul_assoc]
  omega

/-- Schoolbook multiplication with powers at or above the fifth folded by five. -/
def columns (h r : Limbs) : Limbs :=
  ⟨h.a*r.a + h.b*(5*r.e) + h.c*(5*r.d) + h.d*(5*r.c) + h.e*(5*r.b),
   h.a*r.b + h.b*r.a + h.c*(5*r.e) + h.d*(5*r.d) + h.e*(5*r.c),
   h.a*r.c + h.b*r.b + h.c*r.a + h.d*(5*r.e) + h.e*(5*r.d),
   h.a*r.d + h.b*r.c + h.c*r.b + h.d*r.a + h.e*(5*r.e),
   h.a*r.e + h.b*r.d + h.c*r.c + h.d*r.b + h.e*r.a⟩

theorem columns_lt (h r : Limbs)
    (hh : h.a < inputBound ∧ h.b < inputBound ∧ h.c < inputBound ∧ h.d < inputBound ∧ h.e < inputBound)
    (hr : r.a < radix ∧ r.b < radix ∧ r.c < radix ∧ r.d < radix ∧ r.e < radix) :
    let t := columns h r
    t.a < columnBound ∧ t.b < columnBound ∧ t.c < columnBound ∧ t.d < columnBound ∧
      t.e < 5 * inputBound * radix := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hh
  dsimp only [columns, columnBound]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply column_lt ha hb hc hd he <;> omega

/-- The folded terms account for an exact multiple of the modulus. -/
theorem product (h r : Limbs) :
    (carry (columns h r)).value ≡ h.value * r.value [MOD poly1305.p] := by
  refine (carry_mod _).trans ?_
  let q := h.b*r.e + h.c*r.d + h.d*r.c + h.e*r.b + 2^26*(h.c*r.e + h.d*r.d + h.e*r.c) +
    2^52*(h.d*r.e + h.e*r.d) + 2^78*(h.e*r.e)
  have eq : h.value * r.value = (columns h r).value + poly1305.p * q := by
    simp only [Limbs.value, columns, q, poly1305.p]
    norm_num
    ring
  rw [eq]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

/-- A block, including the high one, and a clamped multiplier fit in the radix. -/
def Tight (x : Limbs) : Prop :=
  x.a < radix ∧ x.b < radix ∧ x.c < radix ∧ x.d < radix ∧ x.e < radix

def add (h m : Limbs) : Limbs := ⟨h.a + m.a, h.b + m.b, h.c + m.c, h.d + m.d, h.e + m.e⟩

/-- A complete block step preserves the invariant and agrees with the RFC
accumulator, including a short final block whose one is already in the bytes. -/
theorem absorb (h m r : Limbs) (a : Nat) (b : List (BitVec 8))
    (hh : Acc h) (hm : Tight m) (hr : Tight r) (ha : h.value ≡ a [MOD poly1305.p])
    (hval : m.value = poly1305.leNum b + 2 ^ (8 * b.length)) (hb : b ≠ []) (hl : b.length ≤ 16) :
    let out := carry (columns (add h m) r)
    Acc out ∧ out.value ≡ rind.armv7.hacl.accumulate r.value a b [MOD poly1305.p] := by
  have bounds := columns_lt (add h m) r (by
    simp only [add, Acc, Tight, inputBound, radix] at hh hm ⊢
    omega) hr
  obtain ⟨ha',hb',hc',hd',he'⟩ := bounds
  refine ⟨(carry_bounds _ ha' hb' hc' hd' he').2.2.2.2.2, (product _ _).trans ?_⟩
  have sum : (add h m).value = h.value + m.value := by
    simp only [Limbs.value, add]
    ring
  rw [rind.armv7.hacl.accumulate_block _ _ _ hb hl, sum, hval, ← Nat.add_assoc]
  exact (((ha.add_right _).add_right _).mul_right _).trans (Nat.mod_modEq _ _).symm

/-- The final carry pass normalizes even when every carry propagates.
If the high limb carries, the second limb must already have carried. -/
theorem normalize (h : Limbs) (hh : Acc h) :
    let c := h.c + h.b / radix
    let d := h.d + c / radix
    let e := h.e + d / radix
    let a := h.a + 5 * (e / radix)
    let y : Limbs := ⟨a % radix, h.b % radix + a / radix, c % radix, d % radix, e % radix⟩
    y.a < radix ∧ y.b < radix ∧ y.c < radix ∧ y.d < radix ∧ y.e < radix ∧
      y.value ≡ h.value [MOD poly1305.p] := by
  simp only [Acc, Limbs.value, Nat.ModEq, radix, poly1305.p] at hh ⊢
  omega

end rind.mcu.poly
