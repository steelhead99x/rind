module
public import Rind.Mcu.Funs
public import Rind.Mcu.Poly1305Radix
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The Xtensa split product

The arguments to `split` are the accumulator limbs shifted left by four
and one column of the key matrix. The low and high multiplies therefore
split at bit 28 of the original product. We keep the two words together
until `carry`, including when the carry in exceeds the radix.
-/

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)

abbrev five (a b c d e : U32) := Std.Array.make 5#usize [a,b,c,d,e]
abbrev four (a b c d : U32) := Std.Array.make 4#usize [a,b,c,d]

theorem five_0 (a b c d e : U32) :
    (five a b c d e).index_usize 0#usize = ok a := rfl
theorem five_1 (a b c d e : U32) :
    (five a b c d e).index_usize 1#usize = ok b := rfl
theorem five_2 (a b c d e : U32) :
    (five a b c d e).index_usize 2#usize = ok c := rfl
theorem five_3 (a b c d e : U32) :
    (five a b c d e).index_usize 3#usize = ok d := rfl
theorem five_4 (a b c d e : U32) :
    (five a b c d e).index_usize 4#usize = ok e := rfl
theorem four_0 (a b c d : U32) :
    (four a b c d).index_usize 0#usize = ok a := rfl
theorem four_1 (a b c d : U32) :
    (four a b c d).index_usize 1#usize = ok b := rfl
theorem four_2 (a b c d : U32) :
    (four a b c d).index_usize 2#usize = ok c := rfl
theorem four_3 (a b c d : U32) :
    (four a b c d).index_usize 3#usize = ok d := rfl

def shift (x : U32) : U32 := ⟨x.bv <<< (4 : Nat)⟩
def lowPart (x y : U32) : U32 := ⟨(core.num.U32.wrapping_mul (shift x) y).bv >>> (4 : Nat)⟩
def highPart (x y : U32) : U32 :=
  let w := core.num.U64.wrapping_mul (core.convert.num.FromU64U32.from (shift x))
    (core.convert.num.FromU64U32.from y)
  UScalar.cast .U32 (⟨w.bv >>> (32 : Nat)⟩ : U64)

theorem shift_val (x : U32) : (shift x).val = x.val * 16 % 2^32 := by
  simp only [shift, UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalarTy.numBits]

theorem parts_val (x y : U32) (hx : x.val < inputBound) (hy : y.val < 5 * radix) :
    (lowPart x y).val = x.val * y.val % 2^28 ∧
    (highPart x y).val = x.val * y.val / 2^28 := by
  obtain ⟨hw, hl, hh⟩ := parts _ _ hx hy
  constructor
  · unfold lowPart
    change ((core.num.U32.wrapping_mul (shift x) y).bv >>> (4 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat,
      core.num.U32.wrapping_mul_val_eq, shift_val]
    simp only [UScalar.size, UScalarTy.numBits]
    exact hl
  · unfold highPart
    rw [UScalar.cast_val_eq]
    have shr (w : U64) : (⟨w.bv >>> (32 : Nat)⟩ : U64).val = w.val / 2^32 := by
      simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [shr, core.num.U64.wrapping_mul_val_eq, core.convert.num.FromU64U32.from_val_eq,
      shift_val, UScalar.size, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]
    exact hh

def sum5 (a b c d e : U32) : U32 :=
  let add := core.num.U32.wrapping_add
  add (add (add (add a b) c) d) e

theorem sum5_val (a b c d e : U32) (h : a.val + b.val + c.val + d.val + e.val < 2^32) :
    (sum5 a b c d e).val = a.val + b.val + c.val + d.val + e.val := by
  simp only [sum5, core.num.U32.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
  omega

def Split (n : Nat) (lo hi : U32) : Prop :=
  lo.val < 5 * 2^28 ∧ hi.val < 2^30 ∧ lo.val + 2^28 * hi.val = n ∧ n < columnBound

/-- The two wrapping sums in `split` are exact. -/
theorem split_spec (a b c d e v w x y z : U32)
    (ha : a.val < inputBound) (hb : b.val < inputBound) (hc : c.val < inputBound)
    (hd : d.val < inputBound) (he : e.val < inputBound)
    (hv : v.val < 5*radix) (hw : w.val < 5*radix) (hx : x.val < 5*radix)
    (hy : y.val < 5*radix) (hz : z.val < 5*radix) :
    low.generic.poly1305_32.split (five (shift a) (shift b) (shift c) (shift d) (shift e))
      (five v w x y z) ⦃ lo hi =>
        Split (a.val*v.val + b.val*w.val + c.val*x.val + d.val*y.val + e.val*z.val) lo hi ⦄ := by
  have hs := column_lt ha hb hc hd he hv hw hx hy hz
  obtain ⟨hl,hh,hm⟩ := split_sum _ _ _ _ _ hs
  obtain ⟨la,ua⟩ := parts_val a v ha hv
  obtain ⟨lb,ub⟩ := parts_val b w hb hw
  obtain ⟨lc,uc⟩ := parts_val c x hc hx
  obtain ⟨ld,ud⟩ := parts_val d y hd hy
  obtain ⟨le,ue⟩ := parts_val e z he hz
  have eq : low.generic.poly1305_32.split (five (shift a) (shift b) (shift c) (shift d) (shift e))
      (five v w x y z) =
      ok (sum5 (lowPart a v) (lowPart b w) (lowPart c x) (lowPart d y) (lowPart e z),
          sum5 (highPart a v) (highPart b w) (highPart c x) (highPart d y) (highPart e z)) := by
    have sh4 (u : U32) : (u >>> 4#i32) = ok (⟨u.bv >>> (4 : Nat)⟩ : U32) := rfl
    have sh32 (u : U64) : (u >>> 32#i32) = ok (⟨u.bv >>> (32 : Nat)⟩ : U64) := rfl
    simp only [low.generic.poly1305_32.split, five_0, five_1, five_2, five_3, five_4, mullo, mulhi,
      sh4, sh32, lift, bind_ok, sum5, lowPart, highPart]
  rw [eq, WP.spec_ok]
  simp only [Split, WP.uncurry'_pair]
  rw [sum5_val _ _ _ _ _ (by rw [la,lb,lc,ld,le]; omega),
      sum5_val _ _ _ _ _ (by rw [ua,ub,uc,ud,ue]; omega), la,lb,lc,ld,le,ua,ub,uc,ud,ue]
  exact ⟨hl,hh,hm,hs⟩

theorem mask_val (x : U32) : (x &&& MASK).val = x.val % radix := by
  rw [UScalar.val_and, show MASK.val = 2^26 - 1 by unfold MASK; rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem carry_spec (lo hi c : U32) (n : Nat) (hs : Split n lo hi) :
    low.generic.poly1305_32.carry lo hi c ⦃ out next =>
      out.val = (n + c.val) % radix ∧ next.val = (n + c.val) / radix ⦄ := by
  obtain ⟨ha,hb,rfl,h⟩ := hs
  obtain ⟨ht,hu,hv,hm,hd⟩ := split_carry _ _ c.val ha hb c.hBounds h
  have shr (x : U32) : (x >>> 26#i32) = ok (⟨x.bv >>> (26 : Nat)⟩ : U32) := rfl
  have shl (x : U32) : (x <<< 2#i32) = ok (⟨x.bv <<< (2 : Nat)⟩ : U32) := rfl
  have right (x : U32) : (⟨x.bv >>> (26 : Nat)⟩ : U32).val = x.val / radix := by
    simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, radix]
  have left : (⟨hi.bv <<< (2 : Nat)⟩ : U32).val = hi.val * 4 := by
    simp only [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hu
  simp only [low.generic.poly1305_32.carry, shr, shl, lift, bind_ok, WP.spec_ok, WP.uncurry'_pair,
    right, left, mask_val, core.num.U32.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits,
    Nat.mod_eq_of_lt ht]
  refine ⟨hm,?_⟩
  rw [← hd] at hv
  rw [Nat.mod_eq_of_lt (by omega : (lo.val + c.val % radix) / radix + c.val / radix < 2^32),
    Nat.mod_eq_of_lt hv, hd]


/-- A literal array exposes the five words without any bounds hypotheses. -/
def nums (a b c d e : U32) : Limbs := ⟨a.val,b.val,c.val,d.val,e.val⟩

def represents (xs : Std.Array U32 5#usize) (h : Limbs) : Prop :=
  ∃ a b c d e, xs = five a b c d e ∧ nums a b c d e = h

def fiveTimes (x : U32) := core.num.U32.wrapping_mul x 5#u32

theorem fiveTimes_val (x : U32) (hx : x.val < radix) : (fiveTimes x).val = 5*x.val := by
  unfold fiveTimes
  rw [core.num.U32.wrapping_mul_val_eq]
  simp only [UScalar.size, UScalarTy.numBits, show (5#u32).val = 5 from rfl]
  unfold radix at hx
  omega

/-- Fold the last carry at 2^130, then propagate one more carry out of word zero. -/
theorem fold_spec (o₀ o₁ o₂ o₃ o₄ c : U32) (t : Limbs)
    (ha : t.a < columnBound) (hb : t.b < columnBound) (hc : t.c < columnBound)
    (hd : t.d < columnBound) (he : t.e < 5*inputBound*radix)
    (ho : let b := t.b + t.a / radix
          let d := t.d + (t.c + b / radix) / radix
          let e := t.e + d / radix
          o₀.val = t.a % radix ∧ o₁.val = b % radix ∧ o₂.val = (t.c + b / radix) % radix ∧
            o₃.val = d % radix ∧ o₄.val = e % radix ∧ c.val = e / radix) :
    let a := core.num.U32.wrapping_add o₀ (fiveTimes c)
    let b := core.num.U32.wrapping_add o₁ ⟨a.bv >>> (26 : Nat)⟩
    represents (five (a &&& MASK) b o₂ o₃ o₄) (carry t) := by
  intro a b
  have bound := (carry_bounds t ha hb hc hd he).2.2.2.2.1
  dsimp only at ho bound
  obtain ⟨h₀,h₁,h₂,h₃,h₄,hc'⟩ := ho
  have hav : a.val = o₀.val + 5*c.val := by
    simp only [a, fiveTimes, core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq,
      UScalar.size, UScalarTy.numBits, show (5#u32).val = 5 from rfl, h₀,hc']
    omega
  have hbv : b.val = o₁.val + a.val / radix := by
    have shr : (⟨a.bv >>> (26 : Nat)⟩ : U32).val = a.val / radix := by
      simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, radix]
    unfold b
    rw [core.num.U32.wrapping_add_val_eq, shr]
    apply Nat.mod_eq_of_lt
    have hw := a.hBounds
    simp only [UScalar.size, UScalarTy.numBits, h₁, radix] at hw ⊢
    omega
  refine ⟨_,_,_,_,_,rfl,?_⟩
  simp only [nums, mask_val, hbv, hav, h₀,h₁,h₂,h₃,h₄,hc', carry]

set_option maxHeartbeats 1600000 in
/-- The five translated columns and their carry chain give exactly the
radix-26 computation of `product`. -/
theorem reduce_spec (a b c d e v w x y z : U32)
    (ha : a.val < inputBound) (hb : b.val < inputBound) (hc : c.val < inputBound)
    (hd : d.val < inputBound) (he : e.val < inputBound) (hr : Tight (nums v w x y z)) :
    reduce (five a b c d e) (five v w x y z)
      (four (fiveTimes w) (fiveTimes x) (fiveTimes y) (fiveTimes z)) ⦃ r =>
      represents r (carry (columns (nums a b c d e) (nums v w x y z))) ⦄ := by
  let t := columns (nums a b c d e) (nums v w x y z)
  obtain ⟨hta,htb,htc,htd,hte⟩ := columns_lt (nums a b c d e) (nums v w x y z)
    ⟨ha,hb,hc,hd,he⟩ hr
  simp only [Tight, nums] at hr
  obtain ⟨hv,hw,hx,hy,hz⟩ := hr
  have sw := fiveTimes_val _ hw
  have sx := fiveTimes_val _ hx
  have sy := fiveTimes_val _ hy
  have sz := fiveTimes_val _ hz
  have sh (u : U32) : (u <<< 4#i32) = ok (shift u) := rfl
  simp only [reduce, reduce_split, five_0, five_1, five_2, five_3, five_4, four_0, four_1,
    four_2, four_3, sh, bind_ok]
  apply WP.spec_bind (split_spec a b c d e v (fiveTimes z) (fiveTimes y) (fiveTimes x) (fiveTimes w)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  rintro ⟨l0,h0⟩ hs0
  rw [sz, sy, sx, sw] at hs0
  apply WP.spec_bind (split_spec a b c d e w v (fiveTimes z) (fiveTimes y) (fiveTimes x)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  rintro ⟨l1,h1⟩ hs1
  rw [sz, sy, sx] at hs1
  apply WP.spec_bind (split_spec a b c d e x w v (fiveTimes z) (fiveTimes y)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  rintro ⟨l2,h2⟩ hs2
  rw [sz, sy] at hs2
  apply WP.spec_bind (split_spec a b c d e y x w v (fiveTimes z)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  rintro ⟨l3,h3⟩ hs3
  rw [sz] at hs3
  apply WP.spec_bind (split_spec a b c d e z y x w v
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  rintro ⟨l4,h4⟩ hs4
  apply WP.spec_bind (carry_spec l0 h0 0#u32 t.a hs0)
  rintro ⟨o0,c0⟩ ⟨ho0,hc0⟩
  apply WP.spec_bind (carry_spec l1 h1 c0 t.b hs1)
  rintro ⟨o1,c1⟩ ⟨ho1,hc1⟩
  apply WP.spec_bind (carry_spec l2 h2 c1 t.c hs2)
  rintro ⟨o2,c2⟩ ⟨ho2,hc2⟩
  apply WP.spec_bind (carry_spec l3 h3 c2 t.d hs3)
  rintro ⟨o3,c3⟩ ⟨ho3,hc3⟩
  apply WP.spec_bind (carry_spec l4 h4 c3 t.e hs4)
  rintro ⟨o4,c4⟩ ⟨ho4,hc4⟩

  have shr (u : U32) : (u >>> 26#i32) = ok (⟨u.bv >>> (26 : Nat)⟩ : U32) := rfl
  simp only [uncurry_apply_pair, times5, lift, bind_ok, shr, WP.spec_ok]
  apply fold_spec o0 o1 o2 o3 o4 c4 t hta htb htc htd hte
  simp only [ho0,ho1,ho2,ho3,ho4,hc4,hc3,hc2,hc1,hc0, show (0#u32).val = 0 by rfl, Nat.add_zero,
    and_self]

end rind.mcu.poly
