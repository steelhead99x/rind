module
public import Rind.X86_64.Ed25519Sum
public import Rind.X86_64.RistrettoMul
public import Rind.Vrf
import all ForHumans.Specs.Constants -- Reduce curve25519.p in pow_sub_two and one_repr.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec curve25519

/-!
# `mid::edwards25519`'s points and scalars on x86_64

The point and scalar operations of `mid::edwards25519` that ECVRF's
Edwards25519 suite runs, over `Msm.Rep`'s extended coordinates of the points
of `edwards25519_group`: RFC 8032's decoding and encoding, negation, the
multiples by the cofactor, of the base point, and of a point by a reduced
scalar, the paired public multiplication, and the scalar operations.

`admin/prove` writes the aarch64 copy by renaming the target and the routines
that x86_64 dispatches on BMI2 and ADX.
-/

namespace rind.x86_64.Edwards25519

open Msm (Rep)

/-- A point of the group in extended coordinates is a dalek point at a
nonzero scale. -/
theorem rep_pack {g : EdG} {q : mid.edwards25519.Point} (hq : Rep g q.val) :
    ∃ D : curve25519.edwards.Point, ∃ z : ZMod p, ofDalek D = g.1 ∧ z ≠ 0 ∧
      q = Fe25519.pack (Fe25519.repr (z * D.x)) (Fe25519.repr (z * D.y)) (Fe25519.repr z)
        (Fe25519.repr (z * (D.x * D.y))) := by
  obtain ⟨D, hD⟩ := exists_ofDalek g.2
  obtain ⟨z, hz, e⟩ := pack_of_exProjective D q (by rw [hD]; exact hq)
  exact ⟨D, z, hD, hz, e⟩

/-- A dalek point at a nonzero scale holds its point of the group. -/
theorem pack_rep (D : curve25519.edwards.Point) (z : ZMod p) (hz : z ≠ 0) :
    Rep ⟨ofDalek D, edOnCurve_ofDalek D⟩
      (Fe25519.pack (Fe25519.repr (z * D.x)) (Fe25519.repr (z * D.y)) (Fe25519.repr z)
        (Fe25519.repr (z * (D.x * D.y)))).val := by
  show ExProjective (ofDalek D) _
  rw [mul_comm z D.x, mul_comm z D.y, mul_comm z (D.x * D.y)]
  exact exProjective_pack D z hz

/-- Fermat's inverse. -/
theorem pow_sub_two (a : ZMod p) : a ^ (p - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow (by norm_num [p]), inv_zero]
  · have h1 := ZMod.pow_card_sub_one_eq_one ha
    rw [show p - 1 = (p - 2) + 1 by norm_num [p], pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1

/-- `Fe::invert`, `x^(p - 2)` by the square-root ratio's addition chain. -/
theorem invert (h : Runs) (a : ZMod p) :
    mid.edwards25519.Fe.invert (Fe25519.repr a) = ok (Fe25519.repr a⁻¹) := by
  simp only [mid.edwards25519.Fe.invert, Fe25519.pow_p58 h, Fe25519.square_times h, Fe25519.sqr h,
    Fe25519.mul h, bind_ok]
  rw [← pow_sub_two, show (3#u32).val = 3 from rfl, ← pow_mul, ← pow_succ, ← pow_add]
  congr 3

/-- Setting bit 255 of 32 little-endian bytes whose value is below 2²⁵⁵. -/
theorem set_sign (bytes : Std.Array U8 32#usize) (hb : leNat bytes.val < 2 ^ 255) (s : U64)
    (hs : s.val < 2) :
    (do
      let i1 ← lift (UScalar.cast .U8 s)
      let i2 ← i1 <<< 7#i32
      let i3 ← Array.index_usize bytes 31#usize
      let i4 ← lift (i3 ||| i2)
      Array.update bytes 31#usize i4) ⦃ r => leNat r.val = leNat bytes.val + 2 ^ 255 * s.val ⦄ := by
  have hl : bytes.val.length = 32 := bytes.property
  obtain ⟨a, b, hab, ha⟩ : ∃ a b, bytes.val = a ++ [b] ∧ a.length = 31 :=
    ⟨bytes.val.take 31, bytes.val[31]!, by
      rw [getElem!_pos bytes.val 31 (by omega)]
      conv_lhs => rw [← List.take_append_drop 31 bytes.val]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)], by simp [hl]⟩
  have hsplit : leNat bytes.val = leNat a + 256 ^ 31 * b.val := by
    rw [hab, leNat_append, ha]
    simp [leNat]
  have hb128 : b.val < 128 := by
    have := Nat.zero_le (leNat a)
    have : 256 ^ 31 * b.val < 256 ^ 31 * 128 := by
      calc 256 ^ 31 * b.val ≤ leNat a + 256 ^ 31 * b.val := Nat.le_add_left _ _
        _ < 2 ^ 255 := hsplit ▸ hb
        _ = 256 ^ 31 * 128 := by norm_num
    exact Nat.lt_of_mul_lt_mul_left this
  step*
  have hi1 : i1.val = s.val := by
    rw [i1_post]; simp [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  have hi2 : i2.val = 128 * s.val := by
    rw [i2_post, hi1, Nat.shiftLeft_eq]
    interval_cases s.val <;> norm_num [U8.size, UScalar.size, UScalarTy.numBits, U8.numBits]
  have hi3 : i3 = b := by
    rw [i3_post]; simp [hab, List.getElem_append_right, ha]
  have hi4 : i4.val = b.val + 128 * s.val := by
    rw [i4_post, UScalar.val_or, hi2, hi3]
    interval_cases hsv : s.val
    · simp
    · have e := Nat.two_pow_add_eq_or_of_lt (i := 7) (show b.val < 2 ^ 7 by omega) 1
      rw [mul_one] at e
      rw [show 128 * 1 = 2 ^ 7 by rfl, Nat.or_comm, ← e]
      ring
  have hset : (a ++ [b]).set 31 i4 = a ++ [i4] := by
    rw [List.set_append_right _ _ (by omega), ha]; simp
  rw [r_post, Std.Array.set_val_eq, hab, show (31#usize).val = 31 from rfl, hset]
  simp only [leNat_append, ha]
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, hi4]
  ring

/-- `to_bytes`: RFC 8032 section 5.1.2's encoding, `point_to_string`. -/
theorem to_bytes_spec (h : Runs) (q : mid.edwards25519.Point) (g : EdG) (hq : Rep g q.val) :
    mid.edwards25519.Point.to_bytes q ⦃ b => b.val = edPointToString g.1 ⦄ := by
  obtain ⟨D, z, hD, hz, rfl⟩ := rep_pack hq
  let c := Array.make 4#usize [Fe25519.repr (z * D.x), Fe25519.repr (z * D.y), Fe25519.repr z,
    Fe25519.repr (z * (D.x * D.y))]
  have ix : Array.index_usize c 0#usize = ok (Fe25519.repr (z * D.x)) := by rfl
  have iy : Array.index_usize c 1#usize = ok (Fe25519.repr (z * D.y)) := by rfl
  have iz : Array.index_usize c 2#usize = ok (Fe25519.repr z) := by rfl
  have ex : z * D.x * z⁻¹ = D.x := by field_simp
  have ey : z * D.y * z⁻¹ = D.y := by field_simp
  dsimp only [c] at ix iy iz
  unfold mid.edwards25519.Point.to_bytes
  simp only [Fe25519.coordinates, ix, iy, iz, invert h, Fe25519.mul h, ex, ey, bind_ok,
    mid.edwards25519.Fe.to_le_bytes]
  apply WP.spec_bind (u64x4_to_le_spec _)
  intro bytes hbytes
  rw [Fe25519.value] at hbytes
  simp only [Fe25519.sign, bind_ok]
  have hy : leNat bytes.val < 2 ^ 255 := by
    rw [hbytes]; exact lt_of_lt_of_le (ZMod.val_lt _) (by norm_num [p])
  apply WP.spec_mono (set_sign bytes hy _ (by split_ifs <;> decide))
  intro r hr
  have hpair : edEncode g.1 = 2 ^ 255 * (D.x.val % 2) + D.y.val := by
    rw [← hD]; simp only [edEncode, ofDalek, edModEncode_val]
  have hsign : (if D.x.IsNeg then 1#u64 else 0#u64).val = D.x.val % 2 := by
    split_ifs with hn
    · rw [ZMod.isNeg_iff.mp hn]; rfl
    · rw [ZMod.not_isNeg_iff.mp hn]; rfl
  have hl : leNat r.val = edEncode g.1 := by rw [hr, hbytes, hsign, hpair]; ring
  have hr32 : r.val.length = 32 := r.property
  have e := leBytesOf_leNat r.val
  rw [hr32, hl] at e
  rw [edPointToString, e]

/-- A point given by its coordinates as numbers below p, in the group, as a
dalek point. -/
theorem pair_dalek (g : EdG) :
    ∃ D : curve25519.edwards.Point, ofDalek D = g.1 ∧ edModEncodePair g.1 = (D.x.val, D.y.val) := by
  obtain ⟨D, hD⟩ := exists_ofDalek g.2
  exact ⟨D, hD, by rw [← hD]; simp only [edModEncodePair, ofDalek, edModEncode_val]⟩

/-- The affine point `(x, y)` at scale one, `(x, y, 1, xy)`. -/
theorem affine_rep (D : curve25519.edwards.Point) (g : EdG) (hD : ofDalek D = g.1) :
    Rep g (Fe25519.pack (Fe25519.repr D.x) (Fe25519.repr D.y) (Fe25519.repr 1)
      (Fe25519.repr (D.x * D.y))).val := by
  have e := pack_rep D 1 one_ne_zero
  simp only [one_mul] at e
  rw [show g = ⟨ofDalek D, edOnCurve_ofDalek D⟩ from Subtype.ext hD.symm]
  exact e

theorem one_repr : mid.edwards25519.Fe.ONE = Fe25519.repr 1 := eq_limbArray _ (by decide +kernel)

open Classical in
/-- `from_bytes`: RFC 8032 section 5.1.3's decoding, `string_to_point`. -/
theorem from_bytes_spec (h : Runs) (c : Std.Array U8 32#usize) :
    mid.edwards25519.Point.from_bytes c ⦃ o =>
      if hv : edValidEncode (leNat c.val) then
        ∃ q, o = some q ∧ Rep ⟨edDecode (leNat c.val), (edDecode_spec _ hv).1⟩ q.val
      else o = none ⦄ := by
  unfold mid.edwards25519.Point.from_bytes
  step with edwards25519_decode_mux_spec h _ c as ⟨b, xy, hb, hxy⟩
  split
  · rename_i hbt
    have hv := hb.mp hbt
    simp only [hv, ↓reduceDIte]
    obtain ⟨D, hD, pair⟩ := pair_dalek ⟨edDecode (leNat c.val), (edDecode_spec _ hv).1⟩
    have eq := hxy hv
    rw [pair] at eq
    step as ⟨xs, hex, hxl⟩
    step with try_from_copy_ok 4#usize core.marker.CopyU64 xs (by scalar_tac) as ⟨r, x, rx, xv⟩
    rw [rx]
    simp only [core.result.Result.unwrap, bind_ok]
    step as ⟨ys, hey, hyl⟩
    step with try_from_copy_ok 4#usize core.marker.CopyU64 ys (by scalar_tac) as ⟨r, y, ry, yv⟩
    rw [ry]
    have ex : x = Fe25519.repr D.x := by
      apply eq_limbArray
      simpa [xv, hex, List.slice, pairNat] using congrArg Prod.fst eq
    have ey : y = Fe25519.repr D.y := by
      apply eq_limbArray
      simpa [yv, hey, List.slice, pairNat] using congrArg Prod.snd eq
    simp only [bind_ok, ex, ey, one_repr, Fe25519.mul h,
      Fe25519.from_coordinates, WP.spec_ok]
    exact ⟨_, rfl, affine_rep D _ hD⟩
  · rename_i hbf
    have hv : ¬ edValidEncode (leNat c.val) := fun hv => hbf (hb.mpr hv)
    simp [hv]

/-- `mul_base`: the base point times the scalar. -/
theorem mul_base_spec (h : Runs) (s : mid.edwards25519.Scalar) :
    mid.edwards25519.Point.mul_base s ⦃ q => Rep (Msm.gB ^ wordsNat s.val) q.val ⦄ := by
  obtain ⟨D, hD, pair⟩ := pair_dalek (Msm.gB ^ wordsNat s.val)
  unfold mid.edwards25519.Point.mul_base
  step as ⟨aff, eq⟩
  rw [← Msm.gB_val, ← Msm.pow_val', pair] at eq
  step as ⟨xs, hex, hxl⟩
  step with try_from_copy_ok 4#usize core.marker.CopyU64 xs (by scalar_tac) as ⟨r, x, rx, xv⟩
  rw [rx]
  simp only [core.result.Result.unwrap, bind_ok]
  step as ⟨ys, hey, hyl⟩
  step with try_from_copy_ok 4#usize core.marker.CopyU64 ys (by scalar_tac) as ⟨r, y, ry, yv⟩
  rw [ry]
  have ex : x = Fe25519.repr D.x := by
    apply eq_limbArray
    simpa [xv, hex, List.slice, pairNat] using congrArg Prod.fst eq
  have ey : y = Fe25519.repr D.y := by
    apply eq_limbArray
    simpa [yv, hey, List.slice, pairNat] using congrArg Prod.snd eq
  simp only [bind_ok, ex, ey, one_repr, Fe25519.mul h, Fe25519.from_coordinates, WP.spec_ok]
  exact affine_rep D _ hD

/-- `neg`: the point's inverse in the group. -/
theorem neg_spec (q : mid.edwards25519.Point) (g : EdG) (hq : Rep g q.val) :
    mid.edwards25519.Point.neg q ⦃ r => Rep g⁻¹ r.val ⦄ := by
  obtain ⟨D, z, hD, hz, rfl⟩ := rep_pack hq
  let c := Array.make 4#usize [Fe25519.repr (z * D.x), Fe25519.repr (z * D.y), Fe25519.repr z,
    Fe25519.repr (z * (D.x * D.y))]
  have ix : Array.index_usize c 0#usize = ok (Fe25519.repr (z * D.x)) := by rfl
  have iy : Array.index_usize c 1#usize = ok (Fe25519.repr (z * D.y)) := by rfl
  have iz : Array.index_usize c 2#usize = ok (Fe25519.repr z) := by rfl
  have it : Array.index_usize c 3#usize = ok (Fe25519.repr (z * (D.x * D.y))) := by rfl
  dsimp only [c] at ix iy iz it
  unfold mid.edwards25519.Point.neg
  simp only [Fe25519.coordinates, ix, iy, iz, it, Fe25519.neg, Fe25519.from_coordinates, bind_ok,
    WP.spec_ok]
  have e := pack_rep (-D) z hz
  have hinv : g⁻¹ = ⟨ofDalek (-D), edOnCurve_ofDalek (-D)⟩ := by
    apply Subtype.ext
    show edNeg g.1 = ofDalek (-D)
    rw [ofDalek_neg, hD]
  rw [hinv]
  have nx : (-D).x = -D.x := TwistedEdwardsModel.neg_x D
  have ny : (-D).y = D.y := TwistedEdwardsModel.neg_y D
  have a1 : z * -D.x = -(z * D.x) := by ring
  have a2 : z * (-D.x * D.y) = -(z * (D.x * D.y)) := by ring
  rw [nx, ny, a1, a2] at e
  exact e

/-- `projective`: the first twelve words, `(X, Y, Z)`. -/
theorem projective_spec (q : mid.edwards25519.Point) :
    mid.edwards25519.Point.projective q ⦃ r => r.val = q.val.take 12 ⦄ :=
  Msm.projective_spec q

/-- `mul_by_cofactor`: the point times 8. -/
theorem mul_by_cofactor_spec (h : Runs) (q : mid.edwards25519.Point) (g : EdG) (hq : Rep g q.val) :
    mid.edwards25519.Point.mul_by_cofactor q ⦃ r => Rep (g ^ 8) r.val ⦄ := by
  unfold mid.edwards25519.Point.mul_by_cofactor
  step with projective_spec q as ⟨pq, hpq⟩
  step with Msm.pdouble_spec h _ pq g (by rw [hpq, Msm.prep_take]; exact hq.1) as ⟨a, ha⟩
  step with Msm.pdouble_spec h _ a (g * g) ha as ⟨b, hb⟩
  step with Msm.epdouble_spec h _ b (g * g * (g * g)) hb as ⟨r, hr⟩
  have e : g * g * (g * g) * (g * g * (g * g)) = g ^ 8 := by
    rw [show (8 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [pow_add, pow_one, mul_assoc]
  rw [e] at hr
  exact hr

/-- `public_mul_base_add`: `[s]B + [c]P` for public scalars, in variable time. -/
theorem public_mul_base_add_spec (h : Runs) (hmsm : Msm.MsmRuns) (q : mid.edwards25519.Point) (g : EdG)
    (hq : Rep g q.val) (s c : mid.edwards25519.Scalar)
    -- BEGIN mux
    (hc : wordsNat c.val < 2 ^ 255)
    -- END mux
    :
    mid.edwards25519.Point.public_mul_base_add q s c ⦃ r =>
      Rep (Msm.gB ^ wordsNat s.val * g ^ wordsNat c.val) r.val ⦄ := by
  unfold mid.edwards25519.Point.public_mul_base_add
  have hm := Ed25519Sum.public_msm_base_spec h hmsm s q mid.edwards25519.Point.IDENTITY c
    (Std.Array.repeat 4#usize 0#u64) g 1 hq Ed25519Sum.identity_rep
    -- BEGIN mux
    hc (by simp [wordsNat, Nat.ofDigits])
    -- END mux
  have h0 : wordsNat (Std.Array.repeat 4#usize 0#u64).val = 0 := by simp [wordsNat, Nat.ofDigits]
  rw [h0, pow_zero, mul_one] at hm
  exact hm

/-- `Scalar::mul_add`: `a * b + c mod L`. -/
theorem scalar_mul_add_spec (h : Runs) (a b c : mid.edwards25519.Scalar) :
    mid.edwards25519.Scalar.mul_add a b c ⦃ r =>
      wordsNat r.val = (wordsNat a.val * wordsNat b.val + wordsNat c.val) % n25519 ⦄ := by
  unfold mid.edwards25519.Scalar.mul_add
  step with bignum_madd_n25519_mux_spec h _ a b c as ⟨r, hr⟩
  exact hr

/-- `Scalar::to_bytes`: the scalar's 32 little-endian bytes. -/
theorem scalar_to_bytes_spec (s : mid.edwards25519.Scalar) :
    mid.edwards25519.Scalar.to_bytes s ⦃ b => leNat b.val = wordsNat s.val ⦄ := by
  unfold mid.edwards25519.Scalar.to_bytes
  exact u64x4_to_le_spec s

end rind.x86_64.Edwards25519
