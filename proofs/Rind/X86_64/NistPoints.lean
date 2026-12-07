module
public import Rind.X86_64.NistHash
public import Rind.X86_64.P384Ecdsa
public import Rind.X86_64.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

set_option exponentiation.threshold 576

namespace rind.x86_64

private theorem jacobian_values {p : Nat} [Fact p.Prime] (x y z : ZMod p) :
    nist.ofJacobian p x.val y.val z.val = swuPoint x y z := by
  simp only [nist.ofJacobian, swuPoint, ZMod.val_eq_zero, ZMod.natCast_zmod_val, div_eq_mul_inv]


namespace P256.Swu

theorem jacobian_bytes (x y z : mid.p256.FieldElement) :
    mid.p256.hash_to_curve.jacobian (Array.make 3#usize [x,y,z])
      ⦃ r => r.xyz.val = x.val ++ y.val ++ z.val ⦄ := by
  have ix : Array.index_usize (Array.make 3#usize [x,y,z]) 0#usize = ok x := by rfl
  have iy : Array.index_usize (Array.make 3#usize [x,y,z]) 1#usize = ok y := by rfl
  have iz : Array.index_usize (Array.make 3#usize [x,y,z]) 2#usize = ok z := by rfl
  simp only [mid.p256.hash_to_curve.jacobian, ix, iy, iz, bind_ok,
    mid.p256.JacobianMontPoint.X, mid.p256.JacobianMontPoint.Y, mid.p256.JacobianMontPoint.Z]
  step* <;> try solve | simp_all [Slice.length]
  have hz : (Array.repeat 12#usize 0#u64).val = [] ++ List.replicate 12 0#u64 := by simp
  rw [s6_post2, s3_post2, s_post2, hz, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post]
  simp only [Array.val_to_slice]
  rw [setSlice!_at [] _ _ 0 rfl (by simp)]
  rw [setSlice!_at _ _ _ 4 (by simp) (by simp)]
  rw [setSlice!_at _ _ _ 8 (by simp) (by simp)]
  simp

private theorem read_coordinates (pt : mid.p256.JacobianMontPoint) :
    mid.p256.hash_to_curve.coordinates pt ⦃ q =>
      ∃ x y z : mid.p256.FieldElement, q = Array.make 3#usize [x,y,z] ∧
      x.val = (pt.xyz.val.drop 0).take 4 ∧ y.val = (pt.xyz.val.drop 4).take 4 ∧
      z.val = (pt.xyz.val.drop 8).take 4 ⦄ := by
  unfold mid.p256.hash_to_curve.coordinates
  step with jac_x_spec pt as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨y, hy⟩
  step with jac_z_spec pt as ⟨z, hz⟩
  exact ⟨x,y,z,rfl,hx,hy,hz⟩

private def decoded (x : mid.p256.FieldElement) : ZMod p256 :=
  (wordsNat x.val : Nat) * (p256RInv : ZMod p256)

private theorem decode_repr (x : ZMod p256) : decoded (repr x) = x := by
  have inv : R * (p256RInv : ZMod p256) = 1 := by decide +kernel
  simp only [decoded, value, ZMod.natCast_zmod_val, mul_assoc, inv, mul_one]

private theorem repr_decode (x : mid.p256.FieldElement) (small : wordsNat x.val < p256) :
    x = repr (decoded x) := by
  apply eq_limbArray
  have inv : (p256RInv : ZMod p256) * R = 1 := by decide +kernel
  simp only [decoded, mul_assoc, inv, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt small]

private theorem decode_val (x : mid.p256.FieldElement) :
    p256RInv * wordsNat x.val % p256 = (decoded x).val := by
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  simp [decoded, mul_comm]

private theorem coordinates_rep (pt : mid.p256.JacobianMontPoint) (P : nist.Point)
    (x y z : mid.p256.FieldElement)
    (hx : x.val = (pt.xyz.val.drop 0).take 4) (hy : y.val = (pt.xyz.val.drop 4).take 4)
    (hz : z.val = (pt.xyz.val.drop 8).take 4) :
    p256Represents P (tripleNat pt.xyz.val) ↔
      wordsNat x.val < p256 ∧ wordsNat y.val < p256 ∧ wordsNat z.val < p256 ∧
      swuPoint (decoded x) (decoded y) (decoded z) = P := by
  simp only [List.drop_zero] at hx
  simp only [p256Represents, tripleNat, ← hx, ← hy, ← hz, decode_val]
  change (_ ∧ _ ∧ _ ∧ nist.ofJacobian _ _ _ _ = P) ↔ _
  rw [jacobian_values]


private theorem packed_rep (x y z : ZMod p256) (pt : mid.p256.JacobianMontPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    p256Represents (swuPoint x y z) (tripleNat pt.xyz.val) := by
  apply (coordinates_rep pt _ (repr x) (repr y) (repr z) (by simp [bytes, List.drop_append])
    (by simp [bytes, List.drop_append]) (by simp [bytes, List.drop_append])).mpr
  simp [value, decode_repr, ZMod.val_lt]

private theorem added (h : Runs) (x y z X Y Z : ZMod p256) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) ⦃ q =>
      ∃ ax ay az, q = Array.make 3#usize [ax,ay,az] ∧
        (swuPoint x y z ≠ swuPoint X Y Z → ∃ a b c,
          ax = repr a ∧ ay = repr b ∧ az = repr c ∧
          swuPoint a b c = nist.add p256 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  unfold mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  step with jacobian_bytes as ⟨q, hq⟩
  simp only [mid.p256.JacobianMontPoint.add, mid.p256.JacobianMontPoint.infinity, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  refine ⟨ax, ay, az, eq, ?_⟩
  intro ne
  have post := hr _ _ (packed_rep _ _ _ p hp) (packed_rep _ _ _ q hq) (fun eq => (ne eq).elim)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  exact ⟨decoded ax, decoded ay, decoded az, repr_decode _ bx, repr_decode _ by', repr_decode _ bz, hc⟩

private theorem doubled (h : Runs) (x y z : ZMod p256) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.double_point (triple repr x y z) ⦃ q =>
      JacobianRep repr q (nist.add p256 (swuPoint x y z) (swuPoint x y z)) ⦄ := by
  unfold mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  simp only [mid.p256.JacobianMontPoint.double, mid.p256.JacobianMontPoint.zero, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  have post := hr _ (packed_rep _ _ _ p hp)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  refine ⟨decoded ax, decoded ay, decoded az, ?_, hc⟩
  simpa only [triple, ← repr_decode _ bx, ← repr_decode _ by', ← repr_decode _ bz] using eq

/-- The suite's translated complete addition represents the group sum for
any two finite inputs, including equal and opposite points. -/
theorem sum (h : Runs) (x y z X Y Z : ZMod p256) (hz : z ≠ 0) (hZ : Z ≠ 0) :
    mid.hash_to_curve.sum mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve
      (triple repr x y z) (triple repr X Y Z)
      ⦃ q => JacobianRep repr q (nist.add p256 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  apply complete_group_sum _ _ _ _ _ _ (contract h) select _ _ _ _ _ _ hz hZ
  · have spec := added h x y z X Y Z
    cases e : mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) <;> simp_all
  · have spec := doubled h x y z
    cases e : mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
      (triple repr x y z) <;> simp_all [JacobianRep]

end P256.Swu

namespace P384.Swu

theorem jacobian_bytes (x y z : mid.p384.FieldElement) :
    mid.p384.hash_to_curve.jacobian (Array.make 3#usize [x,y,z])
      ⦃ r => r.xyz.val = x.val ++ y.val ++ z.val ⦄ := by
  have ix : Array.index_usize (Array.make 3#usize [x,y,z]) 0#usize = ok x := by rfl
  have iy : Array.index_usize (Array.make 3#usize [x,y,z]) 1#usize = ok y := by rfl
  have iz : Array.index_usize (Array.make 3#usize [x,y,z]) 2#usize = ok z := by rfl
  simp only [mid.p384.hash_to_curve.jacobian, ix, iy, iz, bind_ok,
    mid.p384.JacobianMontPoint.X, mid.p384.JacobianMontPoint.Y, mid.p384.JacobianMontPoint.Z]
  step* <;> try solve | simp_all [Slice.length]
  have hz : (Array.repeat 18#usize 0#u64).val = [] ++ List.replicate 18 0#u64 := by simp
  rw [s6_post2, s3_post2, s_post2, hz, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post]
  simp only [Array.val_to_slice]
  rw [setSlice!_at [] _ _ 0 rfl (by simp)]
  rw [setSlice!_at _ _ _ 6 (by simp) (by simp)]
  rw [setSlice!_at _ _ _ 12 (by simp) (by simp)]
  simp

private theorem read_coordinates (pt : mid.p384.JacobianMontPoint) :
    mid.p384.hash_to_curve.coordinates pt ⦃ q =>
      ∃ x y z : mid.p384.FieldElement, q = Array.make 3#usize [x,y,z] ∧
      x.val = (pt.xyz.val.drop 0).take 6 ∧ y.val = (pt.xyz.val.drop 6).take 6 ∧
      z.val = (pt.xyz.val.drop 12).take 6 ⦄ := by
  unfold mid.p384.hash_to_curve.coordinates
  step with jac_x_spec pt as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨y, hy⟩
  step with jac_z_spec pt as ⟨z, hz⟩
  refine ⟨x,y,z,rfl,?_,?_,?_⟩
  all_goals apply rsa.wordsNat_inj _ _ (by simp)
  · exact hx
  · exact hy
  · exact hz

private def decoded (x : mid.p384.FieldElement) : ZMod p384 :=
  (wordsNat x.val : Nat) * (p384RInv : ZMod p384)

private theorem decode_repr (x : ZMod p384) : decoded (repr x) = x := by
  have inv : R * (p384RInv : ZMod p384) = 1 := by decide +kernel
  simp only [decoded, value, ZMod.natCast_zmod_val, mul_assoc, inv, mul_one]

private theorem repr_decode (x : mid.p384.FieldElement) (small : wordsNat x.val < p384) :
    x = repr (decoded x) := by
  apply eq_limbArray
  have inv : (p384RInv : ZMod p384) * R = 1 := by decide +kernel
  simp only [decoded, mul_assoc, inv, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt small]

private theorem decode_val (x : mid.p384.FieldElement) :
    p384RInv * wordsNat x.val % p384 = (decoded x).val := by
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  simp [decoded, mul_comm]

private theorem coordinates_rep (pt : mid.p384.JacobianMontPoint) (P : nist.Point)
    (x y z : mid.p384.FieldElement)
    (hx : x.val = (pt.xyz.val.drop 0).take 6) (hy : y.val = (pt.xyz.val.drop 6).take 6)
    (hz : z.val = (pt.xyz.val.drop 12).take 6) :
    p384Represents P (tripleNat6 pt.xyz.val) ↔
      wordsNat x.val < p384 ∧ wordsNat y.val < p384 ∧ wordsNat z.val < p384 ∧
      swuPoint (decoded x) (decoded y) (decoded z) = P := by
  simp only [List.drop_zero] at hx
  simp only [p384Represents, tripleNat6, ← hx, ← hy, ← hz, decode_val]
  change (_ ∧ _ ∧ _ ∧ nist.ofJacobian _ _ _ _ = P) ↔ _
  rw [jacobian_values]


private theorem packed_rep (x y z : ZMod p384) (pt : mid.p384.JacobianMontPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    p384Represents (swuPoint x y z) (tripleNat6 pt.xyz.val) := by
  apply (coordinates_rep pt _ (repr x) (repr y) (repr z) (by simp [bytes, List.drop_append])
    (by simp [bytes, List.drop_append]) (by simp [bytes, List.drop_append])).mpr
  simp [value, decode_repr, ZMod.val_lt]

private theorem added (h : Runs) (x y z X Y Z : ZMod p384) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) ⦃ q =>
      ∃ ax ay az, q = Array.make 3#usize [ax,ay,az] ∧
        (swuPoint x y z ≠ swuPoint X Y Z → ∃ a b c,
          ax = repr a ∧ ay = repr b ∧ az = repr c ∧
          swuPoint a b c = nist.add p384 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  unfold mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  step with jacobian_bytes as ⟨q, hq⟩
  simp only [mid.p384.JacobianMontPoint.add, mid.p384.JacobianMontPoint.infinity, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  refine ⟨ax, ay, az, eq, ?_⟩
  intro ne
  have post := hr _ _ (packed_rep _ _ _ p hp) (packed_rep _ _ _ q hq) (fun eq => (ne eq).elim)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  exact ⟨decoded ax, decoded ay, decoded az, repr_decode _ bx, repr_decode _ by', repr_decode _ bz, hc⟩

private theorem doubled (h : Runs) (x y z : ZMod p384) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.double_point (triple repr x y z) ⦃ q =>
      JacobianRep repr q (nist.add p384 (swuPoint x y z) (swuPoint x y z)) ⦄ := by
  unfold mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  simp only [mid.p384.JacobianMontPoint.double, mid.p384.JacobianMontPoint.zero, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  have post := hr _ (packed_rep _ _ _ p hp)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  refine ⟨decoded ax, decoded ay, decoded az, ?_, hc⟩
  simpa only [triple, ← repr_decode _ bx, ← repr_decode _ by', ← repr_decode _ bz] using eq

/-- The suite's translated complete addition represents the group sum for
any two finite inputs, including equal and opposite points. -/
theorem sum (h : Runs) (x y z X Y Z : ZMod p384) (hz : z ≠ 0) (hZ : Z ≠ 0) :
    mid.hash_to_curve.sum mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve
      (triple repr x y z) (triple repr X Y Z)
      ⦃ q => JacobianRep repr q (nist.add p384 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  apply complete_group_sum _ _ _ _ _ _ (contract h) select _ _ _ _ _ _ hz hZ
  · have spec := added h x y z X Y Z
    cases e : mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) <;> simp_all
  · have spec := doubled h x y z
    cases e : mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
      (triple repr x y z) <;> simp_all [JacobianRep]

end P384.Swu

namespace P521.Swu

local instance : Fact (3 < p521) := ⟨by decide +kernel⟩

theorem jacobian_bytes (x y z : mid.p521.FieldElement) :
    mid.p521.hash_to_curve.jacobian (Array.make 3#usize [x,y,z])
      ⦃ r => r.xyz.val = x.val ++ y.val ++ z.val ⦄ := by
  have ix : Array.index_usize (Array.make 3#usize [x,y,z]) 0#usize = ok x := by rfl
  have iy : Array.index_usize (Array.make 3#usize [x,y,z]) 1#usize = ok y := by rfl
  have iz : Array.index_usize (Array.make 3#usize [x,y,z]) 2#usize = ok z := by rfl
  simp only [mid.p521.hash_to_curve.jacobian, ix, iy, iz, bind_ok,
    mid.p521.JacobianPoint.X, mid.p521.JacobianPoint.Y, mid.p521.JacobianPoint.Z]
  step* <;> try solve | simp_all [Slice.length]
  have hz : (Array.repeat 27#usize 0#u64).val = [] ++ List.replicate 27 0#u64 := by simp
  rw [s6_post2, s3_post2, s_post2, hz, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post]
  simp only [Array.val_to_slice]
  rw [setSlice!_at [] _ _ 0 rfl (by simp)]
  rw [setSlice!_at _ _ _ 9 (by simp) (by simp)]
  rw [setSlice!_at _ _ _ 18 (by simp) (by simp)]
  simp

theorem jac_x_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.x pt ⦃ fe => fe.val = (pt.xyz.val.drop 0).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.x
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.X, List.slice, Slice.length]

theorem jac_y_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.y pt ⦃ fe => fe.val = (pt.xyz.val.drop 9).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.y
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.Y, List.slice, Slice.length]

theorem jac_z_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.z pt ⦃ fe => fe.val = (pt.xyz.val.drop 18).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.z
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.Z, List.slice, Slice.length]

private theorem read_coordinates (pt : mid.p521.JacobianPoint) :
    mid.p521.hash_to_curve.coordinates pt ⦃ q =>
      ∃ x y z : mid.p521.FieldElement, q = Array.make 3#usize [x,y,z] ∧
      x.val = (pt.xyz.val.drop 0).take 9 ∧ y.val = (pt.xyz.val.drop 9).take 9 ∧
      z.val = (pt.xyz.val.drop 18).take 9 ⦄ := by
  unfold mid.p521.hash_to_curve.coordinates
  step with jac_x_spec pt as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨y, hy⟩
  step with jac_z_spec pt as ⟨z, hz⟩
  exact ⟨x,y,z,rfl,hx,hy,hz⟩

private def decoded (x : mid.p521.FieldElement) : ZMod p521 := wordsNat x.val

private theorem decode_repr (x : ZMod p521) : decoded (repr x) = x := by
  simp [decoded]

private theorem repr_decode (x : mid.p521.FieldElement) (small : wordsNat x.val < p521) :
    x = repr (decoded x) := eq_limbArray _ (by simp [decoded, ZMod.val_natCast, Nat.mod_eq_of_lt small])

private theorem coordinates_rep (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (x y z : mid.p521.FieldElement)
    (hx : x.val = (pt.xyz.val.drop 0).take 9) (hy : y.val = (pt.xyz.val.drop 9).take 9)
    (hz : z.val = (pt.xyz.val.drop 18).take 9) :
    p521Represents P pt.xyz.val ↔
      wordsNat x.val < p521 ∧ wordsNat y.val < p521 ∧ wordsNat z.val < p521 ∧
      swuPoint (decoded x) (decoded y) (decoded z) = P := by
  simp only [List.drop_zero] at hx
  simp only [p521Represents, ← hx, ← hy, ← hz]
  apply and_congr_right; intro bx
  apply and_congr_right; intro by'
  apply and_congr_right; intro bz
  have val (a : mid.p521.FieldElement) (ha : wordsNat a.val < p521) :
      (decoded a).val = wordsNat a.val := by simp [decoded, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  rw [← jacobian_values, val _ bx, val _ by', val _ bz]


private theorem packed_rep (x y z : ZMod p521) (pt : mid.p521.JacobianPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    p521Represents (swuPoint x y z) pt.xyz.val := by
  apply (coordinates_rep pt _ (repr x) (repr y) (repr z) (by simp [bytes, List.drop_append])
    (by simp [bytes, List.drop_append]) (by simp [bytes, List.drop_append])).mpr
  simp [value, decode_repr, ZMod.val_lt]

private theorem added (h : Runs) (x y z X Y Z : ZMod p521) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) ⦃ q =>
      ∃ ax ay az, q = Array.make 3#usize [ax,ay,az] ∧
        (swuPoint x y z ≠ swuPoint X Y Z → ∃ a b c,
          ax = repr a ∧ ay = repr b ∧ az = repr c ∧
          swuPoint a b c = nist.add p521 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  unfold mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  step with jacobian_bytes as ⟨q, hq⟩
  simp only [mid.p521.JacobianPoint.add, mid.p521.JacobianPoint.infinity, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  refine ⟨ax, ay, az, eq, ?_⟩
  intro ne
  have post := hr _ _ (packed_rep _ _ _ p hp) (packed_rep _ _ _ q hq) (fun eq => (ne eq).elim)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  exact ⟨decoded ax, decoded ay, decoded az, repr_decode _ bx, repr_decode _ by', repr_decode _ bz, hc⟩

private theorem doubled (h : Runs) (x y z : ZMod p521) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.double_point (triple repr x y z) ⦃ q =>
      JacobianRep repr q (nist.add p521 (swuPoint x y z) (swuPoint x y z)) ⦄ := by
  unfold mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
  unfold triple
  step with jacobian_bytes as ⟨p, hp⟩
  simp only [mid.p521.JacobianPoint.double, mid.p521.JacobianPoint.infinity, bind_ok]
  step as ⟨r, hr⟩
  step with read_coordinates as ⟨out, ax, ay, az, eq, ex, ey, ez⟩
  have post := hr _ (packed_rep _ _ _ p hp)
  obtain ⟨bx, by', bz, hc⟩ := (coordinates_rep _ _ _ _ _ ex ey ez).mp post
  refine ⟨decoded ax, decoded ay, decoded az, ?_, hc⟩
  simpa only [triple, ← repr_decode _ bx, ← repr_decode _ by', ← repr_decode _ bz] using eq

/-- The suite's translated complete addition represents the group sum for
any two finite inputs, including equal and opposite points. -/
theorem sum (h : Runs) (x y z X Y Z : ZMod p521) (hz : z ≠ 0) (hZ : Z ≠ 0) :
    mid.hash_to_curve.sum mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve
      (triple repr x y z) (triple repr X Y Z)
      ⦃ q => JacobianRep repr q (nist.add p521 (swuPoint x y z) (swuPoint X Y Z)) ⦄ := by
  apply complete_group_sum _ _ _ _ _ _ (contract h) select _ _ _ _ _ _ hz hZ
  · have spec := added h x y z X Y Z
    cases e : mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.add_points
      (triple repr x y z) (triple repr X Y Z) <;> simp_all
  · have spec := doubled h x y z
    cases e : mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.double_point
      (triple repr x y z) <;> simp_all [JacobianRep]

end P521.Swu

end rind.x86_64
