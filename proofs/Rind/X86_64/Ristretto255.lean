module
public import Rind.Ristretto255
public import Proofs.Curve25519.Ristretto.SqrtRatio
public import Rind.X86_64.Field25519
public import Rind.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64

/-- RFC 9496 §4.1's constants in the translated limb arrays, including the signs
of the two roots used in MAP and ENCODE. Squaring alone cannot distinguish them. -/
theorem ristretto255_constants :
    let val := fun (a : mid.edwards25519.Fe) => wordsNat a.val
    let i := val mid.edwards25519.Fe.SQRT_M1
    let s := val mid.ristretto255.SQRT_AD_MINUS_ONE
    let t := val mid.ristretto255.INVSQRT_A_MINUS_D
    val mid.edwards25519.Fe.D = d25519 ∧
      i < p25519 ∧ i % 2 = 0 ∧ i ^ 2 % p25519 = p25519 - 1 ∧
      s < p25519 ∧ s % 2 = 1 ∧ s ^ 2 % p25519 = p25519 - 1 - d25519 ∧
      t < p25519 ∧ t % 2 = 0 ∧ t ^ 2 * (p25519 - 1 - d25519) % p25519 = 1 ∧
      val mid.ristretto255.ONE_MINUS_D_SQ = (p25519 + 1 - d25519 ^ 2 % p25519) % p25519 ∧
      val mid.ristretto255.D_MINUS_ONE_SQ = (d25519 - 1) ^ 2 % p25519 := by
  decide +kernel

/-- RFC 9496 §4.4 scalar derivation, including the multiple-of-L inputs
that reduce to zero. The two scalar types call the same translated routine. -/
theorem ristretto255_scalar_from_uniform_bytes (bytes : Std.Array U8 64#usize) :
    mid.edwards25519.Scalar.from_uniform_bytes bytes ⦃ s => wordsNat s.val = leNat bytes.val % n25519 ⦄ := by
  exact reduce_spec bytes

open curve25519 in
/-- The field and coordinate operations used by DECODE. On a nonsquare,
s2n-bignum leaves the root unspecified, and rind discards it. -/
structure DecodeField (fe : ZMod p → mid.edwards25519.Fe)
    (point : ZMod p → ZMod p → ZMod p → ZMod p → mid.edwards25519.Point) where
  zero : mid.edwards25519.Fe.ZERO = fe 0
  one : mid.edwards25519.Fe.ONE = fe 1
  coeff : mid.edwards25519.Fe.D = fe d
  read : ∀ (b : Std.Array U8 32#usize), mid.edwards25519.Fe.from_le_bytes b =
    ok (fe (leNat b.val), if leNat b.val < p then 1#u64 else 0#u64)
  add : ∀ a b, mid.edwards25519.Fe.add (fe a) (fe b) = ok (fe (a + b))
  sub : ∀ a b, mid.edwards25519.Fe.sub (fe a) (fe b) = ok (fe (a - b))
  mul : ∀ a b, mid.edwards25519.Fe.mul (fe a) (fe b) = ok (fe (a * b))
  sqr : ∀ a, mid.edwards25519.Fe.square (fe a) = ok (fe (a ^ 2))
  neg : ∀ a, mid.edwards25519.Fe.neg (fe a) = ok (fe (-a))
  abs : ∀ a, mid.edwards25519.Fe.abs (fe a) = ok (fe a.abs)
  sign : ∀ a, mid.edwards25519.Fe.is_negative (fe a) = ok (if a.IsNeg then 1#u64 else 0#u64)
  eq : ∀ a b, mid.edwards25519.Fe.ct_eq (fe a) (fe b) = ok (if a = b then 1#u64 else 0#u64)
  root : ∀ w, ∃ r, mid.edwards25519.Fe.invsqrt (fe w) =
    ok (if (sqrtRatioM1 1 w).1 then 1#u64 else 0#u64, fe r) ∧
    ((sqrtRatioM1 1 w).1 = true → r = (sqrtRatioM1 1 w).2)
  coords : ∀ x y z t, mid.edwards25519.Point.from_coordinates (fe x) (fe y) (fe z) (fe t) =
    ok (point x y z t)

private theorem decode_mask (canon neg square negT zeroY : Bool) :
    (((((if canon then 1#u64 else 0#u64) &&& (1#u64 ^^^ (if neg then 1#u64 else 0#u64))) &&&
      (if square then 1#u64 else 0#u64)) &&& (1#u64 ^^^ (if negT then 1#u64 else 0#u64))) &&&
      (1#u64 ^^^ (if zeroY then 1#u64 else 0#u64)) = 1#u64) ↔
      canon = true ∧ neg = false ∧ square = true ∧ negT = false ∧ zeroY = false := by
  decide +revert

open curve25519 in
/-- Given the field contracts, the translated decoder refuses exactly the
encodings the RFC refuses and returns its extended coordinates on success. -/
theorem ristretto255_decode {fe point} (h : DecodeField fe point)
    (held : low.entry.Entry.assert_held = ok ()) (bytes : Std.Array U8 32#usize) :
    mid.ristretto255.Element.from_bytes bytes =
    ok ((Ristretto.decodeRepNat (leNat bytes.val)).map fun P => point P.x P.y 1 (P.x * P.y)) := by
  let n := leNat bytes.val
  let s : ZMod p := n
  let u1 := 1 - s ^ 2
  let u2 := 1 + s ^ 2
  let v := -(d * u1 ^ 2) - u2 ^ 2
  let w := v * u2 ^ 2
  obtain ⟨r, hr, hr'⟩ := h.root w
  let x := (2 * s * (r * u2)).abs
  let y := u1 * (r * (r * u2) * v)
  dsimp only [w, v, u1, u2, s, n] at hr
  simp only [mid.ristretto255.Element.from_bytes, held, h.read, h.sqr, h.one, h.zero, h.coeff,
    h.add, h.sub, h.mul, h.neg, h.abs, h.sign, h.eq, bind_ok, hr, ← two_mul, low.ct.into_public,
    lift, core.bool.Bool.then, Aeneas.Std.uncurry,
    mid.ristretto255.Element.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleElement,
    mid.ristretto255.Element.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleElement.call_once,
    h.coords, decide_eq_true_eq]
  have mask := decode_mask (decide (n < p)) (decide s.IsNeg) (sqrtRatioM1 1 w).1
    (decide (x * y).IsNeg) (decide (y = 0))
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at mask
  have math := rind.spec.ristretto255.decode_with_invsqrt
    (fun x y => point x y 1 (x * y)) n r hr'
  change (if n < p ∧ ¬s.IsNeg ∧ (sqrtRatioM1 1 w).1 = true ∧ ¬(x * y).IsNeg ∧ y ≠ 0
          then some (point x y 1 (x * y)) else none) = _ at math
  rw [← math]
  by_cases accepted : n < p ∧ ¬s.IsNeg ∧ (sqrtRatioM1 1 w).1 = true ∧ ¬(x * y).IsNeg ∧ y ≠ 0
  · rw [ite_eq_left (mask.mpr accepted), ite_eq_left accepted]
    simp only [bind_tc_eq, bind_ok]
    rfl
  · rw [ite_eq_right (fun h => accepted (mask.mp h)), ite_eq_right accepted]


open curve25519 Fe25519 in
/-- The concrete decoder, including the low-level inverse root and the
coordinates returned to the caller. -/
theorem ristretto255_from_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (bytes : Std.Array U8 32#usize) :
    mid.ristretto255.Element.from_bytes bytes =
    ok ((Ristretto.decodeRepNat (leNat bytes.val)).map fun P =>
      pack (Fe25519.repr P.x) (Fe25519.repr P.y) (Fe25519.repr 1) (Fe25519.repr (P.x * P.y))) := by
  apply ristretto255_decode (fe := Fe25519.repr) (point := fun x y z t => pack (Fe25519.repr x) (Fe25519.repr y) (Fe25519.repr z) (Fe25519.repr t))
    _ held bytes
  exact {
    zero := Fe25519.zero_eq
    one := Fe25519.one_eq
    coeff := Fe25519.d_eq
    read := read h
    add := add
    sub := sub
    mul := mul h
    sqr := sqr h
    neg := neg
    abs := abs
    sign := sign
    eq := Fe25519.eq
    root := invsqrt h
    coords := fun _ _ _ _ => from_coordinates _ _ _ _
  }

open curve25519 Fe25519 in
/-- Encoding an even representative at any nonzero projective scale writes
the 32 little-endian bytes of its canonical RFC 9496 encoding. -/
theorem ristretto255_to_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (P : curve25519.edwards.Point) (even : Even P) (z : ZMod p) (hz : z ≠ 0) :
    let x := z * P.x
    let y := z * P.y
    let t := z * (P.x * P.y)
    mid.ristretto255.Element.to_bytes (pack (Fe25519.repr x) (Fe25519.repr y) (Fe25519.repr z) (Fe25519.repr t)) ⦃ b =>
      leNat b.val = Ristretto.encodeRepNat P ⦄ := by
  let x := z * P.x
  let y := z * P.y
  let t := z * (P.x * P.y)
  let w := (z + y) * (z - y) * (x * y) ^ 2
  obtain ⟨r, hr, hroot⟩ := invsqrt h w
  have ha := rind.spec.ristretto255.encode_even P even z r hz hroot
  have hi : mid.edwards25519.Fe.SQRT_M1 = Fe25519.repr curve25519.sqrtM1 := Fe25519.sqrtM1_eq
  have hd : mid.ristretto255.INVSQRT_A_MINUS_D = Fe25519.repr invsqrtAMinusD := Fe25519.invsqrtAMinusD_eq
  have selectSign (v a b : ZMod p) :
      mid.edwards25519.Fe.select (if v.IsNeg then 1#u64 else 0#u64) (Fe25519.repr a) (Fe25519.repr b) =
        ok (Fe25519.repr (if v.IsNeg then a else b)) := by
    simpa using select (decide v.IsNeg) a b
  let coords := Array.make 4#usize [Fe25519.repr x, Fe25519.repr y, Fe25519.repr z, Fe25519.repr t]
  have ix : Array.index_usize coords 0#usize = ok (Fe25519.repr x) := by rfl
  have iy : Array.index_usize coords 1#usize = ok (Fe25519.repr y) := by rfl
  have iz : Array.index_usize coords 2#usize = ok (Fe25519.repr z) := by rfl
  have it : Array.index_usize coords 3#usize = ok (Fe25519.repr t) := by rfl
  dsimp only [coords, x, y, t] at ix iy iz it
  dsimp only [w, x, y] at hr
  simp only [mid.ristretto255.Element.to_bytes, held, coordinates, ix, iy, iz, it, Aeneas.Std.uncurry, bind_ok, hi, hd,
    Fe25519.add, Fe25519.sub, Fe25519.mul h, Fe25519.sqr h, hr, sign, selectSign, Fe25519.abs,
    mid.edwards25519.Fe.negate_if, Fe25519.neg, mid.edwards25519.Fe.to_le_bytes]
  apply WP.spec_mono (u64x4_to_le_spec _)
  intro b hb
  exact hb.trans ((value _).trans ha)

open Classical curve25519 Fe25519 in
/-- The identity test at any nonzero projective scale is RFC 9496's equality
with the identity: `X` or `Y` is zero exactly when `P` is 4-torsion. -/
theorem ristretto255_is_identity (held : low.entry.Entry.assert_held = ok ())
    (P : curve25519.edwards.Point) (z : ZMod p) (hz : z ≠ 0) :
    mid.ristretto255.Element.is_identity (pack (Fe25519.repr (z * P.x)) (Fe25519.repr (z * P.y))
      (Fe25519.repr z) (Fe25519.repr (z * (P.x * P.y)))) =
      ok (if edwards.Rel P 0 then 1#u64 else 0#u64) := by
  let coords := Array.make 4#usize [Fe25519.repr (z * P.x), Fe25519.repr (z * P.y),
    Fe25519.repr z, Fe25519.repr (z * (P.x * P.y))]
  have ix : Array.index_usize coords 0#usize = ok (Fe25519.repr (z * P.x)) := by rfl
  have iy : Array.index_usize coords 1#usize = ok (Fe25519.repr (z * P.y)) := by rfl
  dsimp only [coords] at ix iy
  have rel : edwards.Rel P 0 ↔ P.x = 0 ∨ P.y = 0 := by
    rw [TwistedEdwardsModel.rel_iff_sub_mem, sub_zero, TwistedEdwardsModel.mem_torsionBy_four_iff]
  simp only [mid.ristretto255.Element.is_identity, held, coordinates, ix, iy, bind_ok, zero_eq, Fe25519.eq,
    mul_eq_zero, hz, false_or, rel]
  by_cases hx : P.x = 0 <;> by_cases hy : P.y = 0 <;> simp [hx, hy] <;> rfl

/-- Clearing the last byte's high bit reduces the 256-bit integer modulo 2²⁵⁵. -/
private theorem masked_leNat (bytes : Std.Array U8 32#usize) (last : U8)
    (hlast : last = bytes.val[31]'(by simp)) :
    leNat (bytes.val.set 31 (last &&& 127#u8)) = leNat bytes.val % 2 ^ 255 := by
  have hlen : bytes.val.length = 32 := bytes.property
  let lo := bytes.val.take 31
  have hlo : lo.length = 31 := by simp [lo, hlen]
  have hb := leNat_lt lo
  rw [hlo] at hb
  have split : bytes.val = lo ++ [last] := by
    have hd : bytes.val.drop 31 = [last] := by
      rw [List.drop_eq_getElem_cons (i := 31) (by omega), ← hlast]
      simp [List.drop_eq_nil_of_le (show bytes.val.length ≤ 31 + 1 by omega)]
    simpa only [hd] using (List.take_append_drop 31 bytes.val).symm
  have mask : (last &&& 127#u8).val = last.val % 128 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod last.val 7
  rw [split, List.set_append_right _ _ (by omega), hlo]
  simp only [Nat.sub_self, List.set_cons_zero]
  rw [leNat_append, leNat_append, hlo]
  simp only [leNat, List.map_cons, List.map_nil,
    Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero, mask]
  change leNat lo + 256^31 * (last.val % 128) = (leNat lo + 256^31 * last.val) % 2^255
  omega

open curve25519 Fe25519 in
/-- MAP returns extended coordinates of the RFC point, with nonzero Z. -/
theorem ristretto255_map (h : Runs) (bytes : Std.Array U8 32#usize) :
    let P := Ristretto.mapRepField (decodeU (leNat bytes.val))
    mid.ristretto255.map bytes ⦃ pt => ∃ z : ZMod p, z ≠ 0 ∧
      pt = pack (Fe25519.repr (P.x * z)) (Fe25519.repr (P.y * z)) (Fe25519.repr z) (Fe25519.repr (P.x * P.y * z)) ⦄ := by
  have i : mid.edwards25519.Fe.SQRT_M1 = Fe25519.repr curve25519.sqrtM1 := Fe25519.sqrtM1_eq
  have o : mid.edwards25519.Fe.ONE = Fe25519.repr 1 := Fe25519.one_eq
  have d' : mid.edwards25519.Fe.D = Fe25519.repr d := Fe25519.d_eq
  have u' : mid.ristretto255.ONE_MINUS_D_SQ = Fe25519.repr oneMinusDSq := Fe25519.oneMinusDSq_eq
  have v' : mid.ristretto255.D_MINUS_ONE_SQ = Fe25519.repr dMinusOneSq := Fe25519.dMinusOneSq_eq
  have w' : mid.ristretto255.SQRT_AD_MINUS_ONE = Fe25519.repr sqrtAdMinusOne := Fe25519.sqrtAdMinusOne_eq
  have hm := rind.spec.ristretto255.map_extended (decodeU (leNat bytes.val))
  dsimp only at hm
  obtain ⟨hn, hx, hy, ht⟩ := hm
  unfold mid.ristretto255.map
  step as ⟨last, hlast⟩
  step as ⟨masked, hmask⟩
  step as ⟨updated, hup⟩
  have hb : leNat updated.val = leNat bytes.val % 2 ^ 255 := by
    rw [hup, Array.set_val_eq, UScalar.eq_of_val_eq hmask]
    exact masked_leNat bytes last hlast
  have ht0 : ((leNat updated.val : ℕ) : ZMod p) = decodeU (leNat bytes.val) := by rw [hb]; rfl
  simp only [read h, ht0, sqr h, mul h, Fe25519.add, Fe25519.sub, Fe25519.abs,
    Fe25519.neg, Fe25519.select, Fe25519.sqrt_ratio_m1 h, o, d', i, u', v', w', bind_ok,
    ← two_mul, Aeneas.Std.uncurry, from_coordinates, WP.spec_ok]
  exact ⟨_, hn, by rw [hx, hy, ht]⟩

open curve25519 Fe25519 in
theorem exProjective_pack (P : curve25519.edwards.Point) (z : ZMod p) (hz : z ≠ 0) :
    ExProjective (ofDalek P)
      (pack (Fe25519.repr (P.x * z)) (Fe25519.repr (P.y * z)) (Fe25519.repr z) (Fe25519.repr (P.x * P.y * z))).val := by
  let q := pack (Fe25519.repr (P.x * z)) (Fe25519.repr (P.y * z))
    (Fe25519.repr z) (Fe25519.repr (P.x * P.y * z))
  have hx : q.val.take 4 = (Fe25519.repr (P.x * z)).val := by rfl
  have hy : (q.val.drop 4).take 4 = (Fe25519.repr (P.y * z)).val := by rfl
  have hZ : (q.val.drop 8).take 4 = (Fe25519.repr z).val := by rfl
  have ht : (q.val.drop 12).take 4 = (Fe25519.repr (P.x * P.y * z)).val := by rfl
  change ExProjective (ofDalek P) q.val
  simp only [ExProjective, Projective, hx, hy, hZ, ht, value, ← p_eq, ZMod.val_lt,
    ofDalek, (ZMod.val_eq_zero _).not.mpr hz, true_and]
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨⟨(ZMod.val_eq_zero _).not.mpr hz, ?_, ?_⟩, ?_⟩ <;> first | trivial | ring

open curve25519 Fe25519 in
/-- The two halves of the uniform input map to points whose sum represents §4.3.4. -/
theorem ristretto255_from_uniform_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (bytes : Std.Array U8 64#usize) :
    mid.ristretto255.Element.from_uniform_bytes bytes ⦃ pt =>
      ExProjective (ofDalek (Ristretto.fromUniformRepNat (leNat bytes.val))) pt.val ⦄ := by
  unfold mid.ristretto255.Element.from_uniform_bytes
  simp only [held, lift, bind_ok]
  step as ⟨lo, hi, hlo, hhi, elo, ehi⟩
  step with try_from_shared_ok 32#usize lo hlo as ⟨bb, b₀, hbb, hb₀⟩
  rw [hbb]
  simp only [core.result.Result.unwrap, bind_ok]
  step with ristretto255_map h b₀ as ⟨q₀, z₀, hz₀, eq₀⟩
  step with try_from_shared_ok 32#usize hi (by scalar_tac) as ⟨bb, b₁, hbb, hb₁⟩
  rw [hbb]
  simp only [core.result.Result.unwrap, bind_ok]
  step with ristretto255_map h b₁ as ⟨q₁, z₁, hz₁, eq₁⟩
  unfold mid.edwards25519.Point.add
  step as ⟨out, hout⟩
  have hbytes : b₀.val ++ b₁.val = bytes.val := by
    rw [hb₀, hb₁, elo, ehi, List.take_append_drop, Array.val_to_slice]
  have hsplit := congrArg leNat hbytes
  rw [leNat_append, b₀.property] at hsplit
  have hbound := leNat_lt b₀.val
  rw [b₀.property] at hbound
  change leNat b₀.val + 2^256 * leNat b₁.val = leNat bytes.val at hsplit
  change leNat b₀.val < 2^256 at hbound
  have lo' : leNat bytes.val % 2^256 = leNat b₀.val := by omega
  have hi' : leNat bytes.val / 2^256 = leNat b₁.val := by omega
  rw [Ristretto.fromUniformRepNat_def, lo', hi', ofDalek_add]
  exact hout _ _ (edOnCurve_ofDalek _) (edOnCurve_ofDalek _)
    (eq₀ ▸ exProjective_pack _ _ hz₀) (eq₁ ▸ exProjective_pack _ _ hz₁)

open curve25519 Fe25519 rind.spec.ristretto255 in
/-- Any reduced extended-coordinate result from s2n can be fed back to the
encoder at the same projective scale. -/
theorem pack_of_exProjective (P : curve25519.edwards.Point) (q : mid.edwards25519.Point)
    (hp : ExProjective (ofDalek P) q.val) :
    ∃ z : ZMod p, z ≠ 0 ∧ q = pack (Fe25519.repr (z * P.x)) (Fe25519.repr (z * P.y))
      (Fe25519.repr z) (Fe25519.repr (z * (P.x * P.y))) := by
  obtain ⟨hz, hx, hy⟩ := projective_coords hp.1
  obtain ⟨⟨h0,h4,h8,_,_,_⟩,h12,ht⟩ := hp
  rw [← p_eq, ← ZMod.intCast_eq_intCast_iff] at ht
  have htz : coord q.val 12 * coord q.val 8 = coord q.val 0 * coord q.val 4 := by
    simpa [coord] using ht
  let z := coord q.val 8
  have hT : coord q.val 12 = z * (P.x * P.y) := by
    apply mul_right_cancel₀ hz
    rw [htz, hx, hy]
    ring
  have piece (i : Nat) (hi : i ≤ 12) (bound : wordsNat ((q.val.drop i).take 4) < p25519) :
      (q.val.drop i).take 4 = (Fe25519.repr (coord q.val i)).val := by
    apply rsa.wordsNat_inj _ _ (by simp [List.length_take, List.length_drop]; omega)
    rw [value, coord, ZMod.val_natCast, Nat.mod_eq_of_lt (p_eq ▸ bound)]
  refine ⟨z, hz, Std.Array.ext _ _ ?_⟩
  have sum : q.val = (q.val.drop 0).take 4 ++ (q.val.drop 4).take 4 ++
      (q.val.drop 8).take 4 ++ (q.val.drop 12).take 4 := by
    have end' : (q.val.drop 12).take 4 = q.val.drop 12 := List.take_of_length_le (by simp)
    rw [end', List.append_assoc, List.append_assoc]
    simp only [show q.val.drop 12 = (q.val.drop 8).drop 4 by simp,
      List.take_append_drop, show q.val.drop 8 = (q.val.drop 4).drop 4 by simp,
      show q.val.drop 4 = (q.val.drop 0).drop 4 by simp, List.drop_zero]
    exact List.take_append_drop 4 q.val |>.symm
  calc
    q.val = _ := sum
    _ = _ := by
      rw [piece 0 (by decide) h0, piece 4 (by decide) h4, piece 8 (by decide) h8,
        piece 12 (by decide) h12, hx, hy, hT]
      simp only [pack, Array.from_val, z, mul_comm P.x (coord q.val 8), mul_comm P.y (coord q.val 8)]

open curve25519 Fe25519 in
/-- The base multiplication wrapper returns the Edwards representative of
the scalar multiple of the ristretto generator at scale one. -/
theorem ristretto255_mul_base (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (s : mid.edwards25519.Scalar) :
    let P := wordsNat s.val • basepoint
    mid.ristretto255.Element.mul_base s ⦃ q => q = pack (Fe25519.repr P.x) (Fe25519.repr P.y)
      (Fe25519.repr 1) (Fe25519.repr (P.x * P.y)) ⦄ := by
  let P := wordsNat s.val • basepoint
  have base : ofDalek P = edPow edB (wordsNat s.val) := by
    exact (ofDalek_nsmul (wordsNat s.val) basepoint).trans (congrArg (fun Q => edPow Q (wordsNat s.val)) ofDalek_basepoint)
  have pair : edModEncodePair (edPow edB (wordsNat s.val)) = (P.x.val, P.y.val) := by
    rw [← base]
    simp only [edModEncodePair, ofDalek, edModEncode_val]
  unfold mid.ristretto255.Element.mul_base mid.edwards25519.Point.mul_base
  simp only [held, bind_ok]
  step as ⟨aff, eq⟩
  rw [pair] at eq
  step as ⟨xs, hex, hxl⟩
  step with try_from_copy_ok 4#usize core.marker.CopyU64 xs (by scalar_tac) as ⟨r, x, rx, xv⟩
  rw [rx]
  simp only [core.result.Result.unwrap, bind_ok]
  step as ⟨ys, hey, hyl⟩
  step with try_from_copy_ok 4#usize core.marker.CopyU64 ys (by scalar_tac) as ⟨r, y, ry, yv⟩
  rw [ry]
  have ex : x = Fe25519.repr P.x := by
    apply eq_limbArray
    simpa [xv, hex, List.slice, pairNat] using congrArg Prod.fst eq
  have ey : y = Fe25519.repr P.y := by
    apply eq_limbArray
    simpa [yv, hey, List.slice, pairNat] using congrArg Prod.snd eq
  have one : mid.edwards25519.Fe.ONE = Fe25519.repr 1 := Fe25519.one_eq
  simp only [core.result.Result.unwrap, bind_ok, ex, ey, one, Fe25519.mul h, from_coordinates, WP.spec_ok]
  rfl

end rind.x86_64
