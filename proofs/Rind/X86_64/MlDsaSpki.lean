module
public import Rind.X86_64.MlDsaPkcs8
@[expose] public section

/-!
# Loading RFC 9881 public keys on x86_64

`PublicKey::from_spki` reads a `SubjectPublicKeyInfo` with the shared DER
decoder, which requires the parameter set's OID and absent parameters, then
hands the key's octets to `PublicKey::new`. `MlDsaPkcs8.HasOid` ties the
parameter set to its OID constant. A key it returns is the DER's FIPS 204
encoding with that encoding's `tr` and a cache owning every build, which
`MlDsaApi`'s `verify_*` theorems take.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64.MlDsaSpki

open MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaPkcs8 high.signature.ml_dsa

variable {X : Type} {n m s : Usize}

abbrev Key (X : Type) (n m s : Usize) :=
  mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)

/-- A loaded key keeps the bytes `k`, their hash `tr`, and a cache that owns
every build. -/
def Holds (k : List U8) (key : Key X n m s) : Prop :=
  key.bytes.val = k ∧ bv key.key.tr.val = pkTr (bv k) ∧ ∀ b, rind.reuseCache.Owns key.key.expanded b

/-- `from_spki`'s result for `der`: malformed DER, another algorithm, or
present parameters are refused, and so is a key of the wrong length. -/
def Loads (oid : rind.der.high.asn1.ObjectId) (der : List U8)
    (r : core.result.Result (Key X n m s) error.Error) : Prop :=
  match rind.der.decodeSpki [oid] none der with
  | none => ∃ e, r = .Err e
  | some k =>
    if k.length = n.val then ∃ key, r = .Ok key ∧ Holds k key
    else r = .Err (.KeyRejected .WrongLength)

theorem from_spki_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (oid : rind.der.high.asn1.ObjectId) (ho : HasOid P (ok oid)) (der : Slice U8) :
    PublicKey.from_spki P der ⦃ r => Loads oid der.val r ⦄ := by
  obtain ⟨alg, halg, ho⟩ := ho
  obtain rfl : oid = oidToDer alg.oid := by simpa using ho
  obtain ⟨r, hr, hd⟩ := eq_ok_of_spec (rind.der.ml_dsa_decode_spki_spec der (oidToDer alg.oid))
  unfold PublicKey.from_spki decode_spki
  simp only [halg, hr, bind_ok]
  rcases r with k | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hd ⊢
    refine WP.spec_mono (new_spec h hent P hB k) fun r hr' => ?_
    simp only [Loads, hd]
    by_cases hl : k.val.length = n.val
    · obtain ⟨key, rfl, hk⟩ := hr'.1 hl
      simp only [hl, ↓reduceIte]
      exact ⟨key, rfl, hk⟩
    · simp only [hl, ↓reduceIte]
      exact hr'.2 hl
  · simp_all [Loads, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A returned key is the DER of a `SubjectPublicKeyInfo` naming `oid` with
absent parameters around exactly its bytes, of the parameter set's length. -/
theorem loads_der {oid : rind.der.high.asn1.ObjectId} {der : List U8} {key : Key X n m s}
    (h : Loads oid der (.Ok key)) :
    der = rind.der.encSpki ((oid, none), key.bytes.val) ∧ key.bytes.val.length = n.val ∧
      Holds key.bytes.val key := by
  unfold Loads at h
  rcases hd : rind.der.decodeSpki [oid] none der with _ | k <;> rw [hd] at h <;> simp only at h
  · simp at h
  by_cases hl : k.length = n.val
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨_, he, hk⟩ := h
    cases he
    rw [hk.1]
    exact ⟨rind.der.decodeSpki_der hd, hl, hk.1 ▸ hk⟩
  · simp [hl] at h

/-- A key `from_spki` returned meets the key hypotheses of `MlDsaApi`'s
`verify_*` and `verify_*_returns` for its parameter set. -/
theorem holds_verifies {k : List U8} {key : Key X n m s} (hk : Holds k key)
    (Pm : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) :
    bv key.key.tr.val = pkTr (bv key.bytes.val) ∧ Owned Pm key.key.expanded key.bytes.to_slice :=
  ⟨hk.1 ▸ hk.2.1, hk.2.2 _⟩

/-- ML-DSA-44's `from_spki` loads exactly the RFC 9881 public keys `Loads` describes. -/
theorem from_spki_44 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize) (Std.Array U8 2420#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_44)
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (der : Slice U8) :
    PublicKey.from_spki P der ⦃ r => Loads rind.der.mlDsa44Oid der.val r ⦄ := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_44_spec
  rw [he] at ho
  exact from_spki_spec h hent P hB _ ho der

/-- ML-DSA-65's `from_spki` loads exactly the RFC 9881 public keys `Loads` describes. -/
theorem from_spki_65 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize) (Std.Array U8 3309#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_65)
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (der : Slice U8) :
    PublicKey.from_spki P der ⦃ r => Loads rind.der.mlDsa65Oid der.val r ⦄ := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_65_spec
  rw [he] at ho
  exact from_spki_spec h hent P hB _ ho der

/-- ML-DSA-87's `from_spki` loads exactly the RFC 9881 public keys `Loads` describes. -/
theorem from_spki_87 (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e) {X : Type}
    (P : ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize) (Std.Array U8 4627#usize))
    (ho : HasOid P rind.der.high.asn1.oid.id_ml_dsa_87)
    (hB : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst) (der : Slice U8) :
    PublicKey.from_spki P der ⦃ r => Loads rind.der.mlDsa87Oid der.val r ⦄ := by
  obtain ⟨_, he, rfl⟩ := eq_ok_of_spec rind.der.id_ml_dsa_87_spec
  rw [he] at ho
  exact from_spki_spec h hent P hB _ ho der

end rind.x86_64.MlDsaSpki
