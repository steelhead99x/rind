module
public import Rind.X86_64.P256Field
public import Rind.X86_64.VgP256
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-256 ECDH

`diffie_hellman_spec` states P-256's shared secret in terms of `p256Pow`.
The shared parsing and field proofs are in `P256Field`, and the agreement
API's `p256_agree` over this is `Rind.X86_64.P256Agreement`'s. The 64-bit
backends multiply plain coordinates with s2n-bignum or use verified-garbage.
ARMv7 uses the Jacobian multiplier proved in `Rind.Armv7.P256Multiply`.
-/

namespace rind.x86_64

/-! ## What the theorems state -/

-- BEGIN vg
-- BEGIN x86_64
/-- pyca/verified-garbage's P-256 checks return, reading no input: `check`,
for ECDH and verification, and `check_public_key`, for the public key's
derivation. Where one passes, P-256 runs VG's routine, whose contract
`Rind.X86_64.VgP256` states, and otherwise rind's own; the theorems cover
both. -/
def RunsP256 : Prop :=
  (∃ t, low.x86_64.p256_vg.P256.check = ok t) ∧ ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t
-- END x86_64
/- BEGIN aarch64
/-- pyca/verified-garbage's P-256 checks return, reading no input: `check`,
for ECDH and verification, and `check_public_key`, for the public key's
derivation. -/
def P256Checks : Prop :=
  (∃ t, low.x86_64.p256_vg.P256.check = ok t) ∧ ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t

/-- rind's calls into VG's P-256 routines compute rind's spec, as
`vg_diffie_hellman_spec`, `vg_public_key_spec` and `vg_verify_spec` state.
`Rind.Aarch64.VgCurveAudit` proves this from VG's proofs, carried to Arm's Sail model. -/
structure RunsP256Vg : Prop where
  ecdh (h : Runs) (vg : low.x86_64.p256_vg.P256) (k : mid.p256.PrivateKey) (peer : mid.p256.PublicKey)
      (P : P256Point) (hk : wordsNat k.scalar.val < n256) (hP : p256OnCurve P)
      (hrep : p256Represents2 P (pairNat peer.point.xy.val)) :
    mid.p256.PrivateKey.vg_diffie_hellman k vg peer ⦃ r =>
      match p256Pow P (wordsNat k.scalar.val) with
      | some (x, _) => ∃ s, r = .Ok s ∧ beNat s.val = x
      | none => r = .Err .Fault ⦄
  public_key (h : Runs) (vg : low.x86_64.p256_vg.P256) (k : mid.p256.PrivateKey)
      (hk : wordsNat k.scalar.val < n256) (x y : Nat)
      (hq : p256Pow p256G (wordsNat k.scalar.val) = some (x, y)) (hc : p256OnCurve (some (x, y))) :
    mid.p256.PrivateKey.vg_public_key k vg ⦃ b =>
      b.val.head? = some 4#u8 ∧ x962Coords b.val = (x, y) ⦄
  verify (h : Runs) (vg : low.x86_64.p256_vg.P256) (point : mid.p256.AffineMontPoint)
      (Q : P256Point) (hQ : p256OnCurve Q) (hpt : p256Represents2 Q (pairNat point.xy.val))
      (r s e : mid.p256.Scalar) :
    mid.p256.vg_verify vg point r s e ⦃ res =>
      (ecdsaP256Verifies Q (wordsNat e.val) (wordsNat r.val) (wordsNat s.val) ∧
          res = core.result.Result.Ok ()) ∨
        (¬ ecdsaP256Verifies Q (wordsNat e.val) (wordsNat r.val) (wordsNat s.val) ∧
          res = core.result.Result.Err error.Error.BadSignature) ⦄

/-- Where a check passes, P-256 runs VG's routine, and otherwise rind's own;
the theorems cover both. -/
def RunsP256 : Prop := P256Checks ∧ RunsP256Vg
END aarch64 -/

-- END vg
namespace P256

-- BEGIN assembly
@[step]
theorem multiply_spec (_h : Runs) (pt : mid.p256.AffineMontPoint) (k : mid.p256.Scalar) (P : P256Point)
    (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.multiply pt k ⦃ q =>
      ∃ rx ry, p256AffineZ (rx, ry) (p256Pow P (wordsNat k.val)) ∧
        pairNat q.xy.val = (2 ^ 256 * rx % p256, 2 ^ 256 * ry % p256) ⦄ := by
  obtain ⟨hX, hY, rfl⟩ := hrep
  have hl : (pt.xy.val).length = 8 := pt.xy.property
  unfold mid.p256.AffineMontPoint.multiply
  step as ⟨fx, hfx⟩
  step as ⟨dx, hdx⟩
  · simpa [feNat, hfx, pairNat] using hX
  step as ⟨fy, hfy⟩
  step as ⟨dy, hdy⟩
  · simpa [feNat, hfy, pairNat_drop _ hl] using hY
  step as ⟨q0, hq0⟩
  step*
  · simp [mid.p256.AffineMontPoint.X]
  · simp [mid.p256.AffineMontPoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.AffineMontPoint.X]) r_post
  · simp [mid.p256.AffineMontPoint.Y]
  · simp [mid.p256.AffineMontPoint.Y]
  · rcases r1 with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s1_post1, mid.p256.AffineMontPoint.Y]) r1_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    subst r1_post
    obtain ⟨ha1, -⟩ := r1_post
    have h8 : (xy1.val).length = 8 := xy1.property
    have hxa : feNat a = (pairNat xy1.val).1 := by
      simp [feNat, ha, s_post, mid.p256.AffineMontPoint.X, List.slice, pairNat]
    have hya : feNat a1 = (pairNat xy1.val).2 := by
      rw [pairNat_drop _ h8]
      simp [feNat, ha1, s1_post, mid.p256.AffineMontPoint.Y, List.slice, List.take_of_length_le, h8]
    refine ⟨(pairNat xy1.val).1, (pairNat xy1.val).2, xy1_post _ hP ?_, ?_⟩
    · rw [hq0, pairNat_append _ _ dx.property dy.property, p256Affine]
      simp only [feNat] at hdx hdy
      rw [hdx, hdy, hfx, hfy, Nat.mod_mod, Nat.mod_mod, pairNat_drop _ hl]
      rfl
    · rw [q_post, pairNat_append _ _ fe4.property fe5.property, ← hxa, ← hya]
      exact Prod.ext fe4_post fe5_post

/-- `PrivateKey::vg_diffie_hellman`: pyca/verified-garbage's ECDH of a scalar
below n with a point on the curve. -/
-- BEGIN x86_64
theorem vg_diffie_hellman_spec (h : Runs) (vg : low.x86_64.p256_vg.P256) (k : mid.p256.PrivateKey)
-- END x86_64
/- BEGIN aarch64
theorem vg_diffie_hellman_spec (h : Runs) (run : vg_p256_ecdh_exec) (vg : low.x86_64.p256_vg.P256)
    (k : mid.p256.PrivateKey)
END aarch64 -/
    (peer : mid.p256.PublicKey) (P : P256Point) (hk : wordsNat k.scalar.val < n256)
    (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat peer.point.xy.val)) :
    mid.p256.PrivateKey.vg_diffie_hellman k vg peer ⦃ r =>
      match p256Pow P (wordsNat k.scalar.val) with
      | some (x, _) => ∃ s, r = .Ok s ∧ beNat s.val = x
      | none => r = .Err .Fault ⦄ := by
  unfold mid.p256.PrivateKey.vg_diffie_hellman mid.p256.Scalar.as_bytes
  obtain ⟨hx, hy, hPe⟩ := hrep
  step with u64x4_to_be_spec k.scalar as ⟨a, ha⟩
  step with as_bytes_uncompressed_spec h peer.point hx hy as ⟨b, hb4, hbc⟩
  have hcb : some (vgNist.coords vgP256.C b.val) = P := by
    rw [← hPe]; exact congrArg some hbc
-- BEGIN x86_64
  step with vg_p256_ecdh_spec vg a b as ⟨o, ho⟩
-- END x86_64
  -- aarch64: step with vg_p256_ecdh_spec run vg a b as ⟨o, ho⟩
  simp only [vgBytes, vgNist.ofBytes_bv, ha] at ho
  rw [vgP256.exchange_eq _ hk b.val b.property hb4 (hcb ▸ hP), hcb] at ho
  rcases hq : p256Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> rw [hq] at ho <;> simp only at ho
  · subst ho; simp
  · obtain ⟨out, rfl, hout⟩ := ho
    simp only [WP.spec_ok]
    refine ⟨out, rfl, ?_⟩
    have hon : p256OnCurve (p256Pow P (wordsNat k.scalar.val)) := vgNist.pow_onCurve vgP256.curve_matches P hP _
    rw [hq] at hon
    show beNat out.val = x
    rw [← vgNist.ofBytes_bv, hout,
      vgNist.ofBytes_toBytes_lt _ _ (lt_trans hon.1 (by simp [p256]))]

-- END assembly
@[step]
theorem diffie_hellman_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (peer : mid.p256.PublicKey) (P : P256Point)
    (_hk : wordsNat k.scalar.val < n256) (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat peer.point.xy.val)) :
    mid.p256.PrivateKey.diffie_hellman k peer ⦃ r =>
      match p256Pow P (wordsNat k.scalar.val) with
      | some (x, y) =>
        if p256OnCurve (some (x, y)) then ∃ s, r = .Ok s ∧ beNat s.val = x else r = .Err .Fault
      | none => r = .Err .Fault ⦄ := by
  unfold mid.p256.PrivateKey.diffie_hellman low.ct.into_public
  step
-- BEGIN vg
  -- aarch64: obtain ⟨hvg, hv⟩ := hvg
  obtain ⟨⟨t, ht⟩, -⟩ := hvg
  simp only [ht, bind_ok]
  rcases t with _ | vg
  swap
-- BEGIN x86_64
  · apply WP.spec_mono (vg_diffie_hellman_spec h vg k peer P _hk hP hrep)
-- END x86_64
  -- aarch64: · apply WP.spec_mono (hv.ecdh h vg k peer P _hk hP hrep)
    intro r hr
    rcases hq : p256Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> simp only [hq] at hr ⊢
    · exact hr
    · have hon : p256OnCurve (p256Pow P (wordsNat k.scalar.val)) := vgNist.pow_onCurve vgP256.curve_matches P hP _
      rw [hq] at hon
      simp only [hon, ↓reduceIte]
      exact hr
  simp only
-- END vg
  -- armv7: simp only [low.generic.p256_vg.P256.check, bind_ok]
  step with multiply_spec h _ _ P hP hrep as ⟨q, rx, ry, hz, hq⟩
  have hl : (q.xy.val).length = 8 := q.xy.property
  step as ⟨b, hb⟩
  rw [hq] at hb
  simp only [rinv_tomont_mod] at hb
  unfold p256AffineZ at hz
  split_ifs at hz with h0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [hz]
    simp only [Nat.zero_mod, not_onCurve_zero, iff_false] at hb
    simp [hb]
  · rw [hz]
    simp only
    by_cases hc : p256OnCurve (some (rx % p256, ry % p256))
    · have hbt : b = true := hb.mpr hc
      simp only [hbt, hc, ↓reduceIte]
      step as ⟨fx, hfx⟩
      have hx := congrArg Prod.fst hq
      simp only [pairNat] at hx
      step as ⟨dx, hdx⟩
      step as ⟨sb, hsb⟩
      refine ⟨sb, rfl, ?_⟩
      simp only [feNat] at hdx
      rw [hsb, hdx, hfx, hx, rinv_tomont_mod]
    · have hbf : b = false := by simpa [hc] using hb
      simp [hbf, hc]

theorem public_from_x962_spec (h : Runs) (bytes : Slice U8) :
    mid.p256.PublicKey.from_x962_uncompressed bytes ⦃ r =>
      match bytes.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if bytes.length = 65 then
            if p256OnCurve (some (x962Coords bytes.val)) then
              ∃ pk, r = .Ok pk ∧ p256Represents2 (some (x962Coords bytes.val)) (pairNat pk.point.xy.val)
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄ := by
  unfold mid.p256.PublicKey.from_x962_uncompressed
  step
  step with from_x962_spec h bytes as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : bytes.length = 65 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p256OnCurve (some (x962Coords bytes.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pt, rfl, hpt⟩ := hr
          simp [hpt]
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

end P256

end rind.x86_64
