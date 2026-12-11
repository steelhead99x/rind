module
public import Rind.X86_64.NistSuites
public import Rind.X86_64.NistScalars
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd

set_option exponentiation.threshold 576
namespace rind.x86_64

private theorem inv_eq_of_product {p : Nat} [Fact p.Prime] {a : ZMod p} {b : Nat}
    (ha : a ≠ 0) (h : a.val * b % p = 1) : (b : ZMod p) = a⁻¹ := by
  apply mul_left_cancel₀ ha
  rw [mul_inv_cancel₀ ha]
  have eq := congrArg (fun n : Nat => (n : ZMod p)) h
  simpa using eq

namespace P256.Swu

private theorem invert (z : ZMod p256) (hz : z ≠ 0) :
    mid.p256.FieldElement.inv (limbArray 4#usize z.val) ⦃ y =>
      (wordsNat y.val : ZMod p256) = z⁻¹ ⦄ := by
  have input : feNat (limbArray 4#usize z.val) = z.val :=
    limbArray_value (z.val_lt.trans (by decide +kernel))
  apply WP.spec_mono (fe_inv_spec _)
  rintro y ⟨_, prod, _⟩
  apply inv_eq_of_product hz
  rw [input] at prod
  exact prod (by simpa [Nat.mod_eq_of_lt z.val_lt] using hz)

private theorem affine (h : Runs) (x y z : ZMod p256) (hz : z ≠ 0) (pt : mid.p256.JacobianMontPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p256.JacobianMontPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  unfold mid.p256.JacobianMontPoint.as_affine mid.p256.JacobianMontPoint.as_affine_by
  step with jac_z_spec pt as ⟨az, haz⟩
  have ez : az = repr z := by
    apply Std.Array.ext
    simpa [feNat, bytes, List.drop_append, List.take_of_length_le] using haz
  rw [ez]
  simp only [demont h, bind_ok]
  step with invert z hz as ⟨zi, hi⟩
  simp only [as_mont h, hi, bind_ok, sqr h, mul h]
  step with jac_x_spec pt as ⟨ax, hax⟩
  have ex : ax = repr x := by
    apply Std.Array.ext
    simpa [feNat, bytes, List.drop_append, List.take_of_length_le] using hax
  simp only [ex, mul h, bind_ok]
  step with jac_y_spec pt as ⟨ay, hay⟩
  have ey : ay = repr y := by
    apply Std.Array.ext
    simpa [feNat, bytes, List.drop_append, List.take_of_length_le] using hay
  simp only [ey, mul h, bind_ok]
  apply WP.spec_mono (from_xy_spec _ _)
  intro out eq
  rw [eq]
  have xx : x * z⁻¹ ^ 2 = x / z^2 := by simp [div_eq_mul_inv]
  have yy : y * (z⁻¹ ^ 2 * z⁻¹) = y / z^3 := by simp [div_eq_mul_inv, pow_succ, mul_assoc]
  rw [xx, yy]

/-- The key stores both reduced affine coordinates in the suite's field representation. -/
def KeyResult (P : nist.Point) (r : core.result.Result mid.p256.PublicKey error.Error) : Prop :=
  match P with
  | none => r = .Err (.KeyRejected .SmallOrder)
  | some (x,y) => ∃ key, r = .Ok key ∧ key.point.xy.val = (repr x).val ++ (repr y).val

theorem public_key (h : Runs) (pt : Array mid.p256.FieldElement 3#usize) (P : nist.Point)
    (hp : JacobianRep repr pt P) :
    mid.p256.hash_to_curve.public_key pt ⦃ r => KeyResult P r ⦄ := by
  obtain ⟨x,y,z,rfl,rfl⟩ := hp
  unfold mid.p256.hash_to_curve.public_key
  rw [affine_or_small_order_spec _ _ _ _ _ _ _ _ _ (contract h)]
  by_cases hz : z = 0
  · simp [hz, swuPoint, KeyResult]
  · simp only [if_neg hz, swuPoint]
    unfold mid.p256.hash_to_curve.public_key.closure.Insts.CoreOpsFunctionFnOnceTupleArrayFieldElement3PublicKey.call_once
    unfold triple
    step with jacobian_bytes as ⟨j, hj⟩
    step with affine h x y z hz j hj as ⟨out, hout⟩
    exact ⟨_, rfl, by simpa only [ZMod.natCast_zmod_val] using hout⟩

/-- The concrete random-oracle entry point returns the affine sum of the
two RFC maps. An empty DST and a sum at infinity have distinct errors. -/
theorem hash_to_key (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : Sha256Blocks) (msg dst : Slice U8)
    (bound : valid 96 32 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize)
      maxInput (bv msg.val) (bv dst.val)) :
    mid.p256.hash_to_curve.hash_to_curve msg dst ⦃ r =>
      match expand sha256.hash 64 32 (bv msg.val) (bv dst.val) 96 with
      | none => r = .Err .WrongLength
      | some bytes => KeyResult (nist.add p256
          (rfcMap (p := p256) (-3) b256 (-10) (beNat ((ofBv bytes).take 48)))
          (rfcMap (p := p256) (-3) b256 (-10) (beNat ((ofBv bytes).drop 48)))) r ⦄ := by
  unfold mid.p256.hash_to_curve.hash_to_curve
  step with new_secret_spec h
  step with hash_to_curve h h64 sha msg dst bound as ⟨r, hr⟩
  cases e : expand sha256.hash 64 32 (bv msg.val) (bv dst.val) 96 with
  | none =>
    rw [e] at hr
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [e] at hr
    obtain ⟨pt,rfl,hp⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact public_key h pt _ hp

end P256.Swu

namespace P384.Swu

private theorem affine_xy (x y : mid.p384.FieldElement) :
    mid.p384.AffineMontPoint.from_xy x y ⦃ pt => pt.xy.val = x.val ++ y.val ⦄ := by
  unfold mid.p384.AffineMontPoint.from_xy mid.p384.AffineMontPoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step*
  · simp [mid.p384.AffineMontPoint.X]
  · simp [mid.p384.AffineMontPoint.X]
  · simp [s_post1, mid.p384.AffineMontPoint.X]
  · simp [mid.p384.AffineMontPoint.Y]
  · simp [mid.p384.AffineMontPoint.Y]
  · simp [s3_post1, mid.p384.AffineMontPoint.Y]
  · have hx : (x.val).length = 6 := x.property
    have hy : (y.val).length = 6 := y.property
    rw [s3_post2, s5_post, s2_post, s_post2]
    have h8 : (Array.repeat 12#usize core.default.DefaultU64.default).val =
        [] ++ List.replicate 6 core.default.DefaultU64.default ++
          List.replicate 6 core.default.DefaultU64.default := by
      simp [Array.repeat]
    simp only [mid.p384.AffineMontPoint.X, mid.p384.AffineMontPoint.Y, Array.val_to_slice, h8]
    rw [show (0#usize).val = ([] : List U64).length by simp,
      setSlice!_append _ _ _ _ (by simp [hx]), List.nil_append,
      show (6#usize).val = x.val.length by simp [hx],
      ← List.append_nil (x.val ++ List.replicate 6 _), setSlice!_append _ _ _ _ (by simp [hy])]
    simp

private theorem invert (z : ZMod p384) (hz : z ≠ 0) :
    mid.p384.FieldElement.inv (limbArray 6#usize z.val) ⦃ y =>
      (wordsNat y.val : ZMod p384) = z⁻¹ ⦄ := by
  have input : feNat (limbArray 6#usize z.val) = z.val :=
    limbArray_value (z.val_lt.trans (by decide +kernel))
  apply WP.spec_mono (inv_spec _)
  rintro y ⟨_, _, prod⟩
  apply inv_eq_of_product hz
  rw [input] at prod
  exact prod (by simpa [Nat.mod_eq_of_lt z.val_lt] using hz)

private theorem affine (h : Runs) (x y z : ZMod p384) (hz : z ≠ 0) (pt : mid.p384.JacobianMontPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p384.JacobianMontPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  unfold mid.p384.JacobianMontPoint.as_affine mid.p384.JacobianMontPoint.as_affine_by
  step with jac_z_spec pt as ⟨az, haz⟩
  have ez : az = repr z := by
    apply Std.Array.ext
    apply rsa.wordsNat_inj _ _ (by simp)
    simpa [feNat, tripleNat6, bytes, List.drop_append, List.take_of_length_le] using haz
  rw [ez]
  simp only [demont h, bind_ok]
  step with invert z hz as ⟨zi, hi⟩
  simp only [as_mont h, hi, bind_ok, sqr h, mul h]
  step with jac_x_spec pt as ⟨ax, hax⟩
  have ex : ax = repr x := by
    apply Std.Array.ext
    apply rsa.wordsNat_inj _ _ (by simp)
    simpa [feNat, tripleNat6, bytes, List.drop_append, List.take_of_length_le] using hax
  simp only [ex, mul h, bind_ok]
  step with jac_y_spec pt as ⟨ay, hay⟩
  have ey : ay = repr y := by
    apply Std.Array.ext
    apply rsa.wordsNat_inj _ _ (by simp)
    simpa [feNat, tripleNat6, bytes, List.drop_append, List.take_of_length_le] using hay
  simp only [ey, mul h, bind_ok]
  apply WP.spec_mono (affine_xy _ _)
  intro out eq
  rw [eq]
  have xx : x * z⁻¹ ^ 2 = x / z^2 := by simp [div_eq_mul_inv]
  have yy : y * (z⁻¹ ^ 2 * z⁻¹) = y / z^3 := by simp [div_eq_mul_inv, pow_succ, mul_assoc]
  rw [xx, yy]

/-- The key stores both reduced affine coordinates in the suite's field representation. -/
def KeyResult (P : nist.Point) (r : core.result.Result mid.p384.PublicKey error.Error) : Prop :=
  match P with
  | none => r = .Err (.KeyRejected .SmallOrder)
  | some (x,y) => ∃ key, r = .Ok key ∧ key.point.xy.val = (repr x).val ++ (repr y).val

theorem public_key (h : Runs) (pt : Array mid.p384.FieldElement 3#usize) (P : nist.Point)
    (hp : JacobianRep repr pt P) :
    mid.p384.hash_to_curve.public_key pt ⦃ r => KeyResult P r ⦄ := by
  obtain ⟨x,y,z,rfl,rfl⟩ := hp
  unfold mid.p384.hash_to_curve.public_key
  rw [affine_or_small_order_spec _ _ _ _ _ _ _ _ _ (contract h)]
  by_cases hz : z = 0
  · simp [hz, swuPoint, KeyResult]
  · simp only [if_neg hz, swuPoint]
    unfold mid.p384.hash_to_curve.public_key.closure.Insts.CoreOpsFunctionFnOnceTupleArrayFieldElement3PublicKey.call_once
    unfold triple
    step with jacobian_bytes as ⟨j, hj⟩
    step with affine h x y z hz j hj as ⟨out, hout⟩
    exact ⟨_, rfl, by simpa only [ZMod.natCast_zmod_val] using hout⟩

/-- The concrete random-oracle entry point returns the affine sum of the
two RFC maps. An empty DST and a sum at infinity have distinct errors. -/
theorem hash_to_key (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : RunsSha512) (msg dst : Slice U8)
    (bound : valid 144 48 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize)
      (2^64-1) (bv msg.val) (bv dst.val)) :
    mid.p384.hash_to_curve.hash_to_curve msg dst ⦃ r =>
      match expand sha384Bytes 128 48 (bv msg.val) (bv dst.val) 144 with
      | none => r = .Err .WrongLength
      | some bytes => KeyResult (nist.add p384
          (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv bytes).take 72)))
          (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv bytes).drop 72)))) r ⦄ := by
  unfold mid.p384.hash_to_curve.hash_to_curve
  step with new_secret_spec h
  step with hash_to_curve h h64 sha msg dst bound as ⟨r, hr⟩
  cases e : expand sha384Bytes 128 48 (bv msg.val) (bv dst.val) 144 with
  | none =>
    rw [e] at hr
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [e] at hr
    obtain ⟨pt,rfl,hp⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact public_key h pt _ hp

end P384.Swu

namespace P521.Swu

private theorem affine_xy (x y : mid.p521.FieldElement) :
    mid.p521.AffinePoint.from_xy x y ⦃ pt => pt.xy.val = x.val ++ y.val ⦄ := by
  unfold mid.p521.AffinePoint.from_xy mid.p521.AffinePoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step*
  · simp [mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.X]
  · simp [s_post1, mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · simp [s3_post1, mid.p521.AffinePoint.Y]
  · have hx : (x.val).length = 9 := x.property
    have hy : (y.val).length = 9 := y.property
    rw [s3_post2, s5_post, s2_post, s_post2]
    have h8 : (Array.repeat 18#usize core.default.DefaultU64.default).val =
        [] ++ List.replicate 9 core.default.DefaultU64.default ++
          List.replicate 9 core.default.DefaultU64.default := by
      simp [Array.repeat]
    simp only [mid.p521.AffinePoint.X, mid.p521.AffinePoint.Y, Array.val_to_slice, h8]
    rw [show (0#usize).val = ([] : List U64).length by simp,
      setSlice!_append _ _ _ _ (by simp [hx]), List.nil_append,
      show (9#usize).val = x.val.length by simp [hx],
      ← List.append_nil (x.val ++ List.replicate 9 _), setSlice!_append _ _ _ _ (by simp [hy])]
    simp

private theorem invert (z : ZMod p521) : mid.p521.FieldElement.inv (repr z) = ok (repr z⁻¹) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.inv mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  exact (hr z.val_lt).trans (nist.inv_val z)

/-- Normalize the three reduced Jacobian coordinates to affine coordinates. -/
theorem affine (h : Runs) (x y z : ZMod p521) (hz : z ≠ 0) (pt : mid.p521.JacobianPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  unfold mid.p521.JacobianPoint.as_affine mid.p521.JacobianPoint.as_affine_by
  step with jac_z_spec pt as ⟨az, haz⟩
  have ez : az = repr z := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using haz
  rw [ez]
  simp only [invert, bind_ok, sqr h, mul h]
  step with jac_x_spec pt as ⟨ax, hax⟩
  have ex : ax = repr x := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using hax
  simp only [ex, mul h, bind_ok]
  step with jac_y_spec pt as ⟨ay, hay⟩
  have ey : ay = repr y := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using hay
  simp only [ey, mul h, bind_ok]
  apply WP.spec_mono (affine_xy _ _)
  intro out eq
  rw [eq]
  have xx : x * z⁻¹ ^ 2 = x / z^2 := by simp [div_eq_mul_inv]
  have yy : y * (z⁻¹ ^ 2 * z⁻¹) = y / z^3 := by simp [div_eq_mul_inv, pow_succ, mul_assoc]
  rw [xx, yy]

private theorem affine_coordinates (h : Runs) (x y z : ZMod p521) (pt : mid.p521.JacobianPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  by_cases hz : z = 0
  · subst z
    unfold mid.p521.JacobianPoint.as_affine mid.p521.JacobianPoint.as_affine_by
    step with jac_z_spec pt as ⟨az, haz⟩
    have ez : az = repr 0 := by
      apply Std.Array.ext
      simpa [bytes, List.drop_append, List.take_of_length_le] using haz
    simp only [ez, invert, inv_zero, bind_ok, sqr h, mul h, zero_mul,
      zero_pow (by decide : 2 ≠ 0)]
    step with jac_x_spec pt as ⟨ax, hax⟩
    have ex : ax = repr x := by
      apply Std.Array.ext
      simpa [bytes, List.take_of_length_le] using hax
    simp only [ex, mul h, mul_zero, bind_ok]
    step with jac_y_spec pt as ⟨ay, hay⟩
    have ey : ay = repr y := by
      apply Std.Array.ext
      simpa [bytes, List.drop_append, List.take_of_length_le] using hay
    simp only [ey, mul h, mul_zero, bind_ok, div_zero, zero_pow (by decide : 3 ≠ 0)]
    exact affine_xy _ _
  · exact affine h x y z hz pt bytes

private theorem repr_words (w : List U64) (hlen : w.length = 9) (hw : wordsNat w < p521) :
    (repr (wordsNat w : ZMod p521)).val = w := by
  apply rsa.wordsNat_inj _ _ (by simp [hlen])
  rw [value, ZMod.val_natCast_of_lt hw]

/-- Normalize reduced Jacobian coordinates to the corresponding affine coordinates.
At infinity, where the input's Z coordinate is zero, the operation returns (0, 0). -/
@[step]
theorem as_affine_spec (h : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (hrep : p521Represents P pt.xyz.val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out =>
      let x := wordsNat (out.xy.val.take 9)
      let y := wordsNat ((out.xy.val.drop 9).take 9)
      x < p521 ∧ y < p521 ∧ (x, y) = P.getD (0, 0) ⦄ := by
  let X := pt.xyz.val.take 9
  let Y := (pt.xyz.val.drop 9).take 9
  let Z := (pt.xyz.val.drop 18).take 9
  have hlen : pt.xyz.val.length = 27 := pt.xyz.property
  obtain ⟨hX, hY, hZ, hP⟩ := hrep
  change wordsNat X < p521 at hX
  change wordsNat Y < p521 at hY
  change wordsNat Z < p521 at hZ
  change nist.ofJacobian p521 (wordsNat X) (wordsNat Y) (wordsNat Z) = P at hP
  have bytes : pt.xyz.val =
      (repr (wordsNat X)).val ++ (repr (wordsNat Y)).val ++ (repr (wordsNat Z)).val := by
    rw [repr_words X (by simp [X, hlen]) hX, repr_words Y (by simp [Y, hlen]) hY,
      repr_words Z (by simp [Z, hlen]) hZ]
    have tail : Z = (pt.xyz.val.drop 9).drop 9 := by
      simp [Z, List.drop_drop, hlen, List.take_of_length_le]
    rw [tail, List.append_assoc]
    change pt.xyz.val = pt.xyz.val.take 9 ++
      ((pt.xyz.val.drop 9).take 9 ++ (pt.xyz.val.drop 9).drop 9)
    simp only [List.take_append_drop]
  apply WP.spec_mono (affine_coordinates h (wordsNat X) (wordsNat Y) (wordsNat Z) pt bytes)
  intro out coords
  dsimp only
  rw [coords, List.take_left' (by simp), List.drop_left' (by simp),
    List.take_of_length_le (by simp), value, value, ← hP]
  exact ⟨ZMod.val_lt _, ZMod.val_lt _, by
    unfold nist.ofJacobian
    split_ifs with hz
    · change wordsNat Z = 0 at hz
      simp [hz]
    · simp [div_eq_mul_inv]⟩

/-- The key stores both reduced affine coordinates in the suite's field representation. -/
def KeyResult (P : nist.Point) (r : core.result.Result mid.p521.PublicKey error.Error) : Prop :=
  match P with
  | none => r = .Err (.KeyRejected .SmallOrder)
  | some (x,y) => ∃ key, r = .Ok key ∧ key.point.xy.val = (repr x).val ++ (repr y).val

theorem public_key (h : Runs) (pt : Array mid.p521.FieldElement 3#usize) (P : nist.Point)
    (hp : JacobianRep repr pt P) :
    mid.p521.hash_to_curve.public_key pt ⦃ r => KeyResult P r ⦄ := by
  obtain ⟨x,y,z,rfl,rfl⟩ := hp
  unfold mid.p521.hash_to_curve.public_key
  rw [affine_or_small_order_spec _ _ _ _ _ _ _ _ _ (contract h)]
  by_cases hz : z = 0
  · simp [hz, swuPoint, KeyResult]
  · simp only [if_neg hz, swuPoint]
    unfold mid.p521.hash_to_curve.public_key.closure.Insts.CoreOpsFunctionFnOnceTupleArrayFieldElement3PublicKey.call_once
    unfold triple
    step with jacobian_bytes as ⟨j, hj⟩
    step with affine h x y z hz j hj as ⟨out, hout⟩
    exact ⟨_, rfl, by simpa only [ZMod.natCast_zmod_val] using hout⟩

/-- The concrete random-oracle entry point returns the affine sum of the
two RFC maps. An empty DST and a sum at infinity have distinct errors. -/
theorem hash_to_key (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : RunsSha512) (msg dst : Slice U8)
    (bound : valid 196 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize)
      (2^64-1) (bv msg.val) (bv dst.val)) :
    mid.p521.hash_to_curve.hash_to_curve msg dst ⦃ r =>
      match expand sha512Bytes 128 64 (bv msg.val) (bv dst.val) 196 with
      | none => r = .Err .WrongLength
      | some bytes => KeyResult (nist.add p521
          (rfcMap (p := p521) (-3) b521 (-4) (beNat ((ofBv bytes).take 98)))
          (rfcMap (p := p521) (-3) b521 (-4) (beNat ((ofBv bytes).drop 98)))) r ⦄ := by
  unfold mid.p521.hash_to_curve.hash_to_curve
  step with new_secret_spec h
  step with hash_to_curve h h64 sha msg dst bound as ⟨r, hr⟩
  cases e : expand sha512Bytes 128 64 (bv msg.val) (bv dst.val) 196 with
  | none =>
    rw [e] at hr
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some bytes =>
    rw [e] at hr
    obtain ⟨pt,rfl,hp⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact public_key h pt _ hp

end P521.Swu

end rind.x86_64
