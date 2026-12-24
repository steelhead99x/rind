module
public import Rind.HypothesisWitness
public import Rind.Armv7.NistKeyWitnesses
public import Rind.Armv7.EcdsaPanicFree
public import Rind.Armv7.AgreementKeyWitnesses
public import Rind.Armv7.DigestWitnesses
public import Rind.Armv7.Rfc6979
public import Rind.Armv7.Nist.OrderOps
public import Rind.Armv7.Nist.P384.OrderOps
public import Rind.Armv7.Nist.P384.Coordinates
public import Rind.Armv7.Nist.P384.Row
public import Rind.Armv7.P256Table
public import Rind.Der.EcdsaSig
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness
open rind.armv7.nist keys

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
private abbrev scalar := Array.repeat 4#usize 0#u64
private abbrev limbs := Array.repeat 8#usize 0#u32
private abbrev wide := Array.repeat 16#usize 0#u32
private abbrev jac := Array.repeat 12#usize 0#u64
private abbrev one := (Array.repeat 8#usize 0#u32).set 0#usize 1#u32
private abbrev gen : mid.p256.AffineMontPoint := ⟨Array.from (montCoords 4 p256 p256G) (by decide)⟩
private theorem genRep : p256Represents2 p256G (pairNat gen.xy.val) := by
  unfold p256Represents2
  decide

private theorem infinity : p256Represents none (tripleNat jac.val) := by
  unfold p256Represents
  decide

theorem modinv : hypotheses_of% modinv_n256 :=
  ⟨scalar.to_slice, scalar.to_slice, scalar.to_slice, trivial⟩
theorem mulAdd : hypotheses_of% mul_add_spec := ⟨0#u32, 0#u32, 0#u32, 0#u32, trivial⟩
theorem mulWide : hypotheses_of% mul_wide_spec := ⟨limbs, limbs, trivial⟩
theorem add : hypotheses_of% add_spec := ⟨0#u32, 0#u32, 0#u32, trivial⟩
theorem reduce : hypotheses_of% reduce_spec := ⟨one, one, by decide, trivial⟩
theorem subtract : hypotheses_of% subtract_if_above_spec := ⟨one, 0#u32, one, by decide, trivial⟩
theorem nonzero : hypotheses_of% nonzero_spec := ⟨one, by decide, trivial⟩
theorem sqrWide : hypotheses_of% sqr_wide_spec := ⟨limbs, trivial⟩
theorem split : hypotheses_of% split_spec := ⟨scalar, trivial⟩
theorem reduceN : hypotheses_of% reduce_n_spec := ⟨wide, by decide, trivial⟩
theorem reduceP : hypotheses_of% reduce_p_spec := ⟨wide, by decide, trivial⟩
theorem fsMul : hypotheses_of% fs_mul_spec := ⟨one, one, by decide, by decide, trivial⟩
theorem fsSqr : hypotheses_of% fs_sqr_spec := ⟨one, by decide, trivial⟩
theorem words : hypotheses_of% bignum_mod_n256_spec := ⟨scalar, scalar, trivial⟩
theorem unary : hypotheses_of% bignum_demont_p256_spec := ⟨scalar, scalar, by decide, trivial⟩
theorem binary : hypotheses_of% bignum_add_p256_spec :=
  ⟨scalar, scalar, scalar, by decide, by decide, trivial⟩
theorem select : hypotheses_of% select_point_spec := ⟨0#u8, origin, origin, by decide, trivial⟩
theorem double : hypotheses_of% p256_montjdouble_spec := ⟨jac, jac, none, infinity, trivial⟩
theorem jacAdd : hypotheses_of% p256_montjadd_spec :=
  ⟨jac, jac, jac, none, none, infinity, infinity, trivial⟩
theorem mixAdd : hypotheses_of% p256_montjmixadd_spec :=
  ⟨jac, jac, gen.xy, none, p256G, infinity, genRep, trivial⟩

theorem naf : hypotheses_of% Naf.naf_spec :=
  ⟨5#u32, by decide, scalar.to_slice, 256, rfl, by decide, by decide,
    (Array.repeat 257#usize 0#i8).to_slice, by simp, trivial⟩

theorem sec1 : hypotheses_of% sec1_decode_spec := ⟨empty, oidOfDer rind.der.prime256v1Oid, trivial⟩
theorem der : hypotheses_of% rind.der.der_to_fixed_correct :=
  ⟨empty, (Array.repeat 64#usize 0#u8).to_slice, 32, rfl, by decide, trivial⟩

theorem invert : hypotheses_of% fs_invert_spec :=
  ⟨(0 : ZMod n256), limbs, ⟨by decide, by rw [show eval256 limbs = 0 by decide]; simp⟩, trivial⟩

theorem orderBinary : hypotheses_of% bignum_montmul_spec :=
  ⟨scalar.to_slice, scalar.to_slice, scalar.to_slice, rfl, rfl, rfl, by decide, by decide, trivial⟩
theorem orderUnary : hypotheses_of% bignum_demont_spec :=
  ⟨scalar.to_slice, scalar.to_slice, rfl, rfl, by decide, trivial⟩
theorem orderInverse : hypotheses_of% bignum_modinv_spec :=
  ⟨scalar.to_slice, scalar.to_slice, scalar.to_slice, rfl, rfl, trivial⟩

theorem multiply : hypotheses_of% p256_montjscalarmul_spec := by
  obtain ⟨pt, hp⟩ := WP.spec_exists (P256.from_affine_spec gen p256G genRep)
  exact ⟨jac, scalar, pt.xyz, p256G, p256OnCurve_G, by decide, hp, trivial⟩

theorem table : hypotheses_of% tabulated :=
  ⟨0, by decide, 1, by decide, by decide, trivial⟩

theorem base : hypotheses_of% p256_scalarmulbase_spec :=
  ⟨gen.xy, scalar, _, tabulated, by decide, trivial⟩

theorem mux : hypotheses_of% bignum_mux_spec :=
  ⟨0#u64, scalar.to_slice, scalar.to_slice, scalar.to_slice, rfl, rfl, trivial⟩

namespace p384arith
open rind.armv7.nist.P384
set_option exponentiation.threshold 384

private abbrev sc := Array.repeat 6#usize 0#u64
private abbrev limbs384 := Array.repeat 12#usize 0#u32
private abbrev wide384 := Array.repeat 24#usize 0#u32
private abbrev jac384 := Array.repeat 18#usize 0#u64
private abbrev g : mid.p384.AffineMontPoint := ⟨Array.from (montCoords 6 p384 p384G) (by decide)⟩
private theorem rep : p384Represents2 p384G (pairNat6 g.xy.val) := by
  unfold p384Represents2
  decide

private theorem inf : p384Represents none (tripleNat6 jac384.val) := by
  unfold p384Represents
  decide

theorem mulWide : hypotheses_of% nist.P384.mul_wide_spec := ⟨limbs384, limbs384, trivial⟩
theorem sqrWide : hypotheses_of% nist.P384.sqr_wide_spec := ⟨limbs384, trivial⟩
theorem split : hypotheses_of% nist.P384.split_spec := ⟨sc, trivial⟩
theorem reduceN : hypotheses_of% nist.P384.reduce_n_spec := ⟨wide384, by decide, trivial⟩
theorem reduceP : hypotheses_of% nist.P384.reduce_p_spec := ⟨wide384, by decide, trivial⟩
theorem words : hypotheses_of% bignum_mod_n384_spec := ⟨sc, sc, trivial⟩
theorem unary : hypotheses_of% bignum_demont_p384_spec := ⟨sc, sc, by decide, trivial⟩
theorem binary : hypotheses_of% bignum_add_p384_spec := ⟨sc, sc, sc, by decide, by decide, trivial⟩
theorem orderBinary : hypotheses_of% nist.P384.bignum_montmul_spec :=
  ⟨sc.to_slice, sc.to_slice, sc.to_slice, rfl, rfl, rfl, by decide, by decide, trivial⟩
theorem orderUnary : hypotheses_of% nist.P384.bignum_demont_spec :=
  ⟨sc.to_slice, sc.to_slice, rfl, rfl, by decide, trivial⟩
theorem orderInverse : hypotheses_of% nist.P384.bignum_modinv_spec :=
  ⟨sc.to_slice, sc.to_slice, sc.to_slice, rfl, rfl, trivial⟩
theorem double : hypotheses_of% p384_montjdouble_spec := ⟨jac384, jac384, none, inf, trivial⟩
theorem jacAdd : hypotheses_of% p384_montjadd_spec :=
  ⟨jac384, jac384, jac384, none, none, inf, inf, trivial⟩
theorem mixAdd : hypotheses_of% p384_montjmixadd_spec :=
  ⟨jac384, jac384, g.xy, none, p384G, inf, rep, trivial⟩

theorem affineRow : hypotheses_of% bignum_aff_point_select_p384_rows16 :=
  ⟨g.xy, (Array.repeat 192#usize 0#u64).to_slice, 1#u8, by simp, trivial⟩
theorem jacRow : hypotheses_of% bignum_jac_point_select_p384_spec :=
  ⟨jac384, (Array.repeat 288#usize 0#u64).to_slice, 1#u8, by simp, trivial⟩

theorem precomp : hypotheses_of% rind.armv7.P384.precomp_spec := by
  obtain ⟨x, hx, hx0, hn⟩ := p384_fromM_G
  exact ⟨x, addOrderOf_eq_prime hn hx0, g, by rw [hx]; exact rep, trivial⟩

theorem multiply (h : Runs) : hypotheses_of% rind.armv7.P384.multiply_spec :=
  ⟨h, sc, g, p384G, p384OnCurve_G, rep, by decide, trivial⟩

theorem table : hypotheses_of% rind.armv7.P384.tabulated :=
  ⟨0, by decide, 1, by decide, by decide, trivial⟩

theorem base (h : Runs) : hypotheses_of% rind.armv7.P384.base_multiply_spec :=
  ⟨h, rind.armv7.P384.tabulated, sc, by decide, trivial⟩

theorem twin (h : Runs) : hypotheses_of% rind.armv7.P384.twin_multiply_spec := by
  obtain ⟨odd, ho⟩ := WP.spec_exists (rind.armv7.P384.odd_multiples_spec h g p384G
    p384OnCurve_G (p384_order _ p384OnCurve_G (by decide)) rep)
  exact ⟨h, sc, sc, p384G, p384OnCurve_G, odd, ho, trivial⟩

theorem demont : hypotheses_of% rind.armv7.P384.scalar_demont_spec := ⟨sc, by decide, trivial⟩

end p384arith

theorem sha384 (h : RunsSha512) : hypotheses_of% sha384_hashSpec := ⟨h, trivial⟩

open agreementKeys in
theorem p256Agree (h : Runs) : hypotheses_of% p256_agree :=
  ⟨h, ⟨.P256 p256k, pk256⟩, p256k, rfl, by decide, empty, trivial⟩

open agreementKeys in
theorem p384Agree (h : Runs) : hypotheses_of% p384_agree :=
  ⟨h, ⟨.P384 p384k, pk384⟩, p384k, rfl, empty, by decide, trivial⟩

open rind.armv7.curves in
theorem p521Agree (h : Runs) : hypotheses_of% p521_agree_panic_free := by
  let k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey := ⟨⟨scalarOne 9#usize⟩, ()⟩
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.ECDH_P521, Array.from (encode 66 p521G) (by decide), 133#usize⟩
  exact ⟨h, ⟨.P521 k, pk⟩, k, rfl, empty, trivial⟩

theorem p256Secret : hypotheses_of% p256_shared_secret := ⟨Array.repeat 32#usize 0#u8, trivial⟩
theorem p384Secret : hypotheses_of% p384_shared_secret := ⟨Array.repeat 48#usize 0#u8, trivial⟩

theorem p256Generate (h : Runs)
    (hd : ∀ i, ∃ p, mid.p256.PrivateKey.draw i (Array.repeat 32#usize 0#u8).to_slice = ok p) :
    hypotheses_of% p256_generate :=
  ⟨h, fun i => (hd i).choose, fun i => (hd i).choose_spec, trivial⟩

theorem p384Generate (h : Runs)
    (hd : ∀ i, ∃ p, mid.p384.PrivateKey.draw i (Array.repeat 48#usize 0#u8).to_slice = ok p) :
    hypotheses_of% p384_generate :=
  ⟨h, fun i => (hd i).choose, fun i => (hd i).choose_spec, trivial⟩

theorem load (h : Runs) : hypotheses_of% p256_from_scalar := ⟨h, empty, trivial⟩

theorem ecdsaLoad (h : Runs) (held : Held) : hypotheses_of% p256_ecdsa_from_pkcs8 :=
  ⟨h, held, empty, trivial⟩

theorem ecdsaFromScalar (h : Runs) (held : Held) : hypotheses_of% p256_ecdsa_from_scalar_and_public_key :=
  ⟨h, held, empty, empty, trivial⟩

theorem p256EcdsaGenerate (h : Runs) (held : Held) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% p256_ecdsa_generate := ⟨h, held, hf, trivial⟩

theorem p384EcdsaGenerate (h : Runs) (held : Held) (hf : getrandom.Returns 48#usize) :
    hypotheses_of% p384_ecdsa_generate := ⟨h, held, hf, trivial⟩

theorem p256EcdsaPublic : hypotheses_of% p256_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hk⟩ := p256KeyPair
  exact ⟨kp, 1, hk, trivial⟩

theorem p384EcdsaPublic : hypotheses_of% p384_ecdsa_key_pair_public_key := by
  obtain ⟨kp, hk⟩ := p384KeyPair
  exact ⟨kp, 1, hk, trivial⟩

private theorem bound : empty.length ≤ min maxInput (2 ^ 32 - 1) := by decide
private theorem blocks (h : HashChecks) : Sha256Blocks := sha256Blocks h.1 h.2.1 h.2.2.1 h.2.2.2

theorem p256Verify (h : Runs) (hs : HashChecks) : hypotheses_of% p256_ecdsa_key_pair_verify := by
  obtain ⟨kp, hk⟩ := p256KeyPair
  exact ⟨h, blocks hs, kp, 1, hk, empty, empty, bound, trivial⟩

theorem p384Verify (h : Runs) (hs : RunsSha512) : hypotheses_of% p384_ecdsa_key_pair_verify := by
  obtain ⟨kp, hk⟩ := p384KeyPair
  exact ⟨h, hs, kp, 1, hk, empty, empty, bound, trivial⟩

theorem p256New (h : Runs) (hs : HashChecks) : hypotheses_of% p256_ecdsa_public_key_new :=
  ⟨h, hs.2.1, blocks hs, empty, trivial⟩

theorem p384New (h : Runs) (hs : RunsSha512) : hypotheses_of% p384_ecdsa_public_key_new :=
  ⟨h, hs.2.1, hs, empty, trivial⟩

theorem p256Sha512Safe (h : Runs) (hs : RunsSha512) : hypotheses_of% p256_ecdsa_sha512_verify_panic_free :=
  ⟨h, hs.2.1, hs, empty, trivial⟩

theorem p384Sha256Safe (h : Runs) (hs : HashChecks) : hypotheses_of% p384_ecdsa_sha256_verify_panic_free :=
  ⟨h, hs.2.1, blocks hs, empty, trivial⟩

theorem p521Sha256Safe (h : Runs) (hs : HashChecks) : hypotheses_of% p521_ecdsa_sha256_verify_panic_free :=
  ⟨h, hs.2.1, blocks hs, empty, trivial⟩

theorem p521Sha384Safe (h : Runs) (hs : RunsSha512) : hypotheses_of% p521_ecdsa_sha384_verify_panic_free :=
  ⟨h, hs.2.1, hs, empty, trivial⟩

theorem p256Sign (h : Runs) (hs : HashChecks) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p256_ecdsa_sign := by
  obtain ⟨kp, hk⟩ := p256KeyPair
  exact ⟨h, hf, blocks hs, kp, 1, hk, empty, bound, trivial⟩

theorem p384Sign (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := by
  obtain ⟨kp, hk⟩ := p384KeyPair
  exact ⟨h, hf, hs, kp, 1, hk, empty, bound, trivial⟩

end rind.armv7.witness
