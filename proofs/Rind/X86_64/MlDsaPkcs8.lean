module
public import Rind.X86_64.MlDsaStream
public import Rind.Der.Keys
@[expose] public section

/-!
# Loading RFC 9881 private keys on x86_64

`from_pkcs8` calls the shared DER decoder, checks a supplied expansion
against the seed or reconstructs the public key from the expansion alone,
then checks any public key the container carried.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa rind.x86_64.mldsa

namespace rind.x86_64.MlDsaPkcs8

open rind.Loop MlDsaParams MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeygen MlDsaKeyPair
  MlDsaLoad MlDsaStream high.signature.ml_dsa

variable {X : Type} {n m s : Usize}

abbrev Pair (X : Type) (n m s : Usize) := KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)
abbrev Reply (X : Type) (n m s : Usize) := core.result.Result (Pair X n m s) error.Error

/-- The optional v2 public key must agree with the derived one. -/
def Checked (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (b : Bounds) (seed : Option (List Byte)) (pk sk : List Byte)
    (pub : Option (List U8)) (r : Reply X n m s) : Prop :=
  if (pub.map bv).getD pk = pk then ∃ kp, r = .Ok kp ∧ Valid P kp p b seed pk sk
  else r = .Err (.KeyRejected .MismatchedPkcs8PublicKey)

/-- A seed, alone or with its expansion, always goes through KeyGen_internal.
Agreement covers every expanded byte, including the length. -/
def Seeded (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (ξ : List U8) (expanded pub : Option (List U8)) (r : Reply X n m s) : Prop :=
  if ξ.length = 32 then
    ∃ b pk sk, keyGenInternal p b (bv ξ) = some (pk, sk) ∧
      if (expanded.map bv).getD sk = sk then Checked P p b (some (bv ξ)) pk sk pub r
      else r = .Err (.KeyRejected .MismatchedMlDsaSeed)
  else r = .Err (.KeyRejected .WrongLength)

open Classical in
/-- Without a seed, check the coefficient bounds, t₀ and tr against the
recomputed public key. Malformed DER or an unexpected algorithm is refused. -/
def Loads (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (oid : rind.der.high.asn1.ObjectId) (bytes : List U8) (r : Reply X n m s) : Prop :=
  match rind.der.decodeMlDsa oid bytes with
  | none => ∃ e, r = .Err e
  | some (.seed ξ, pub) => Seeded P p ξ none pub r
  | some (.both ξ sk, pub) => Seeded P p ξ (some sk) pub r
  | some (.expanded sk, pub) =>
    if sk.length = m.val then
      ∃ b Ahat, expandA p b ((bv sk).take 32) = some Ahat ∧
        if SkValid p Ahat (bv sk) then Checked P p b none (pkOfSk p Ahat (bv sk)) (bv sk) pub r
        else r = .Err (.KeyRejected .MlDsaSecretKey)
    else r = .Err (.KeyRejected .WrongLength)

/-- A checked, expanded private key supplies the same invariant with no seed. -/
theorem valid_of_loaded {p : Params} {b : Bounds} {Ahat : List (List Poly)} {sk : List Byte}
    (hA : expandA p b (sk.take 32) = some Ahat) (hv : SkValid p Ahat sk)
    (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (kp : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (pub : mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (h : kp.seed = .None ∧ bv kp.secret_key.val = sk ∧ bv pub.bytes.val = pkOfSk p Ahat sk ∧
      bv pub.key.tr.val = skTr sk ∧ Owned P.midmldsaOperationsInst.ParamsInst pub.key.expanded pub.bytes.to_slice ∧
      ∃ a, kp.expanded = some a ∧ Holds p b sk a) :
    Valid P ⟨kp, pub⟩ p b none (pkOfSk p Ahat sk) sk := by
  obtain ⟨hs, hsk, hpk, ht, ho, he⟩ := h
  have htr : skTr sk = pkTr (pkOfSk p Ahat sk) := hv.2.2.2
  exact ⟨by simp [heldSeed, hs], hpk, ht.trans htr, htr, ho, ⟨hsk, he⟩, Ahat, hA⟩

private theorem slice_ne (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y ⦃ b =>
      b ↔ x.val ≠ y.val ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  rw [slice_ne_uses_default]
  apply WP.spec_mono (core.cmp.PartialEq.ne.trait_default.spec (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun a b => by simp [liftFun2])))
  intro b hb
  rw [hb, ne_eq, ne_eq, Slice.eq_iff]

private def checkPublic (kp : Pair X n m s) (pub : Option (Slice U8)) : Result (Reply X n m s) := do
  match pub with
  | none => ok (.Ok kp)
  | some x =>
    let b ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      x (mid.mldsa.PublicKey.bytes kp.public).to_slice
    if b then ok (.Err (.KeyRejected .MismatchedPkcs8PublicKey)) else ok (.Ok kp)

private theorem check_public {P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)}
    {kp : Pair X n m s} {p : Params} {b : Bounds}
    {seed : Option (List Byte)} {pk sk : List Byte}
    (hk : Valid P kp p b seed pk sk) (pub : Option (Slice U8)) :
    checkPublic kp pub ⦃ r => Checked P p b seed pk sk (pub.map (·.val)) r ⦄ := by
  rcases pub with _ | x
  · simpa [checkPublic, Checked] using hk
  · unfold checkPublic
    step with slice_ne x _ as ⟨v, hv⟩
    rw [Std.Array.val_to_slice, ne_eq, ← bv_eq_iff, hk.bytes] at hv
    by_cases he : bv x.val = pk
    · simp [Checked, he, hv, hk]
    · simp [Checked, he, hv]

/-- Only correctly sized key material reaches rejection sampling. -/
def Halts (p : Params) (m : Usize) (oid : rind.der.high.asn1.ObjectId) (bytes : List U8) : Prop :=
  match rind.der.decodeMlDsa oid bytes with
  | none => True
  | some (.seed ξ, _) | some (.both ξ _, _) =>
    ξ.length = 32 → ∃ b pk sk, keyGenInternal p b (bv ξ) = some (pk, sk)
  | some (.expanded sk, _) =>
    sk.length = m.val → ∃ b Ahat, expandA p b ((bv sk).take 32) = some Ahat

/-- Every result satisfies the specification, and the loader returns if the
required sampling finishes. In particular, it returns on malformed encodings
and invalid seed or standalone expanded-key lengths without sampling. -/
def Spec (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (oid : rind.der.high.asn1.ObjectId) (bytes : List U8)
    (x : Result (Reply X n m s)) : Prop :=
  (x ⦃ r => Loads P p oid bytes r ⦄div) ∧ (Halts p m oid bytes → x ⦃ r => Loads P p oid bytes r ⦄)

/-- All code after the seed or expanded-key loader is total. -/
private theorem compose {α β : Type} {x : Result α} {k : α → Result β}
    {Q : α → Prop} {R : β → Prop} {halts : Prop}
    (hx : x ⦃ Q ⦄div) (ht : halts → ∃ v, x = ok v)
    (hk : ∀ v, Q v → k v ⦃ R ⦄) :
    (Std.bind x k ⦃ R ⦄div) ∧ (halts → Std.bind x k ⦃ R ⦄) := by
  refine ⟨WP.dspec_bind hx fun v hv => WP.spec_dspec _ _ _ (hk v hv), fun h => ?_⟩
  obtain ⟨v, hv⟩ := ht h
  rw [hv, WP.dspec_ok] at hx
  rw [hv, bind_ok]
  exact hk v hx

private theorem seed_total
    (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (hgen : ∀ (ξ : Slice U8) b pk sk, keyGenInternal p b (bv ξ.val) = some (pk, sk) →
      ∃ r, KeyPair.from_pkcs8_seed P ξ = ok r) (ξ : Slice U8)
    (ht : ξ.val.length = 32 → ∃ b pk sk, keyGenInternal p b (bv ξ.val) = some (pk, sk)) :
    ∃ r, KeyPair.from_pkcs8_seed P ξ = ok r := by
  by_cases hl : ξ.length = 32
  · obtain ⟨b, pk, sk, hg⟩ := ht hl
    exact hgen ξ b pk sk hg
  obtain ⟨r, hr, -⟩ := eq_ok_of_spec (api_from_seed_spec P ξ [] [] (fun _ => False)
    fun a ha => absurd (show ξ.length = 32 by rw [Slice.length, ← ha]; simp) hl)
  exact ⟨r, hr⟩

private theorem secret_len
    {P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)}
    {K L TAU OM CT : Usize} {ETA G2 : I32} {bits : U32} (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hK : K.val ≤ 8) (hL : L.val ≤ 7) (hη : ETA.val = 2 ∨ ETA.val = 4)
    (hm : m.val = 128 + 32 * bitlen (2 * ETA.val.toNat) * (L.val + K.val) + 416 * K.val) :
    mid.mldsa.secret_key_len P = ok m := by
  obtain ⟨EP, hd, hv⟩ := eq_ok_of_spec (eta_packed_default P ETA hP.ETA hη)
  have hEP : EP.val ≤ 128 := by
    rw [hv]; rcases hη with h | h <;> rw [h] <;> decide
  obtain ⟨M, hM, hMv⟩ := eq_ok_of_spec
    (secret_key_len_set P K L EP hP.K hP.L (hP.ETA_PACKED.trans hd) hK hL hEP)
  obtain rfl : M = m := UScalar.eq_of_val_eq (by rw [hMv, hm, hv])
  exact hM

private theorem expanded_total
    (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (hM : mid.mldsa.secret_key_len P.ParamsInst = ok m)
    (p : Params) (hload : ∀ (sk : Slice U8) b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat →
      ∃ r, mid.mldsa.KeyPair.from_secret_key P sk = ok r) (sk : Slice U8)
    (ht : sk.val.length = m.val → ∃ b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat) :
    ∃ r, mid.mldsa.KeyPair.from_secret_key P sk = ok r := by
  by_cases hl : sk.length = m.val
  · obtain ⟨b, Ahat, hA⟩ := ht hl
    exact hload sk b Ahat hA
  obtain ⟨e, he⟩ := hent
  have hne : (Slice.len sk != m) = true := by
    rw [bne_iff_ne]
    intro hf
    exact hl (by rw [← Slice.len_val, hf])
  simp only [mid.mldsa.KeyPair.from_secret_key, he, hM, bind_ok, ite_eq_left hne,
    core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Compose both loaders with the shared DER reader and the optional checks. -/
theorem from_pkcs8_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (hpk : IsBytes P.midmldsaOperationsInst.ParamsInst.utilByteArrayPublicKeyInst) (hI : IsKeygen P.midmldsaOperationsInst)
    (p : Params) (oid : rind.der.high.asn1.ObjectId) (ho : HasOid P oid)
    (hM : mid.mldsa.secret_key_len P.midmldsaOperationsInst.ParamsInst = ok m)
    (hgen : ∀ (ξ : Slice U8) b pk sk, keyGenInternal p b (bv ξ.val) = some (pk, sk) →
      ∃ r, KeyPair.from_pkcs8_seed P ξ = ok r)
    (hexp : ∀ (sk : Slice U8) b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat →
      ∃ r, mid.mldsa.KeyPair.from_secret_key P.midmldsaOperationsInst sk = ok r)
    (hseed : ∀ ξ : Slice U8, KeyPair.from_pkcs8_seed P ξ ⦃ r =>
      (ξ.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pk sk, keyGenInternal p b (bv ξ.val) = some (pk, sk) ∧
        Expanded P kp (bv ξ.val) pk sk (Holds p b sk)) ∧
      (ξ.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div)
    (hload : ∀ sk : Slice U8, mid.mldsa.KeyPair.from_secret_key P.midmldsaOperationsInst sk ⦃ r =>
      (sk.length = m.val → ∃ b Ahat, expandA p b ((bv sk.val).take 32) = some Ahat ∧
        Loaded P.midmldsaOperationsInst.ParamsInst sk (pkOfSk p Ahat (bv sk.val)) (SkValid p Ahat (bv sk.val))
          (Holds p b (bv sk.val)) r) ∧
      (sk.length ≠ m.val → r = .Err (.KeyRejected .WrongLength)) ⦄div) (der : Slice U8) :
    Spec P p oid der.val (KeyPair.from_pkcs8 P der) := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨alg, halg, rfl⟩ := ho
  obtain ⟨r, hr, hd⟩ := eq_ok_of_spec (rind.der.ml_dsa_decode_pkcs8_spec der (oidToDer alg.oid))
  unfold Spec Halts KeyPair.from_pkcs8 decode_pkcs8
  simp only [he, halg, hr, bind_ok, Loads,
    PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref, mid.mldsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
    utilByteArrayInst_publicKey, hpk.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, core.convert.IntoFrom.into,
    error.Error.Insts.CoreConvertFromKeyFormatError.from]
  rcases r with ⟨k, pub⟩ | err
  case Err =>
    simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp only at hd
  rw [hd]
  rcases k with ξ | sk | ⟨seed, expanded⟩
  all_goals
    simp only [mlDsaOfDer, rind.der.mlDsaV, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      uncurry_apply_pair]
  · refine compose (hseed ξ) (seed_total P p hgen ξ) fun r hξ => ?_
    unfold Seeded
    by_cases hl : ξ.val.length = 32
    · simp only [hl, ↓reduceIte]
      obtain ⟨kp, rfl, b, pk, sk, hg, hx⟩ := hξ.1 hl
      simp only [bind_ok, Option.map_none, Option.getD_none,
        ↓reduceIte]
      exact WP.spec_mono (check_public (valid_of_expanded hg hx) pub) fun r hc => ⟨b, pk, sk, hg, hc⟩
    · simp [hl, hξ.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine compose (hload sk)
      (expanded_total _ ⟨e, he⟩ hM p hexp sk) fun r hr => ?_
    by_cases hl : sk.val.length = m.val
    · simp only [hl, ↓reduceIte]
      obtain ⟨b, Ahat, hA, hld⟩ := hr.1 hl
      by_cases hv : SkValid p Ahat (bv sk.val)
      · obtain ⟨kp, pk, rfl, hk⟩ := (hld.1 hl).1 hv
        simp only [bind_ok, KeyPair.from_parts, uncurry_apply_pair]
        refine WP.spec_mono (check_public (valid_of_loaded hA hv P kp pk hk) pub) fun r hc =>
          ⟨b, Ahat, hA, ?_⟩
        rwa [ite_eq_left hv]
      · simp only [(hld.1 hl).2 hv, bind_ok, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
        exact ⟨b, Ahat, hA, by rw [ite_eq_right hv, core.convert.FromSame.from]⟩
    · simp [hl, hr.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine compose (hseed seed) (seed_total P p hgen seed) fun r hξ => ?_
    unfold Seeded
    by_cases hl : seed.val.length = 32
    · simp only [hl, ↓reduceIte]
      obtain ⟨kp, rfl, b, pk, sk, hg, hx⟩ := hξ.1 hl
      have hk := valid_of_expanded hg hx
      obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec
        (ct_equal_spec h.2.1 kp.pair.secret_key.to_slice expanded)
      have heq : v = true ↔ sk = bv expanded.val := by
        rw [hv', decide_eq_true_eq, Std.Array.val_to_slice, ← bv_eq_iff, hk.signs.1]
      have href : P.midmldsaOperationsInst.ParamsInst.utilByteArraySecretKeyInst.coreconvertAsRefSelfSliceU8Inst.as_ref
          kp.pair.secret_key = ok kp.pair.secret_key.to_slice := by
        rw [hI.sk.as_ref]
        rfl
      simp only [bind_ok, mid.mldsa.KeyPair.impl.secret_key, utilByteArrayInst_secretKey,
        href, hv, low.ct.into_public, heq, Option.map_some, Option.getD_some]
      by_cases hsk : sk = bv expanded.val
      · rw [ite_eq_left hsk]
        refine WP.spec_mono (check_public hk pub) fun r hc => ⟨b, pk, sk, hg, ?_⟩
        rwa [ite_eq_left hsk.symm]
      · rw [ite_eq_right hsk, WP.spec_ok]
        exact ⟨b, pk, sk, hg, by rw [ite_eq_right (Ne.symm hsk)]⟩
    · simp [hl, hξ.2 hl,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- ML-DSA-44 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_44 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (der : Slice U8) :
    Spec p44 mlDsa44 rind.der.mlDsa44Oid der.val (KeyPair.from_pkcs8 p44 der) := by
  refine from_pkcs8_spec h hent p44 impl44.pk gen44 mlDsa44 _ oid44 ?_ ?_ ?_
    (from_seed_44_returns h hmcdt hent)
    (from_secret_key_44_returns h hmcdt hent) der
  · exact secret_len set44 (by decide) (by decide) (by decide) (by decide)
  · intro ξ b pk sk hg
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_seed_44 h hmcdt hent ξ b pk sk hg)
    exact ⟨r, hr⟩
  · intro sk b Ahat hA
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_secret_key_44 h hmcdt hent sk b Ahat hA)
    exact ⟨r, hr⟩

/-- ML-DSA-65 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_65 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (der : Slice U8) :
    Spec p65 mlDsa65 rind.der.mlDsa65Oid der.val (KeyPair.from_pkcs8 p65 der) := by
  refine from_pkcs8_spec h hent p65 impl65.pk gen65 mlDsa65 _ oid65 ?_ ?_ ?_
    (from_seed_65_returns h hmcdt hent)
    (from_secret_key_65_returns h hmcdt hent) der
  · exact secret_len set65 (by decide) (by decide) (by decide) (by decide)
  · intro ξ b pk sk hg
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_seed_65 h hmcdt hent ξ b pk sk hg)
    exact ⟨r, hr⟩
  · intro sk b Ahat hA
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_secret_key_65 h hmcdt hent sk b Ahat hA)
    exact ⟨r, hr⟩

/-- ML-DSA-87 accepts exactly the RFC 9881 forms described by `Loads` whenever key sampling returns. -/
theorem from_pkcs8_87 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (der : Slice U8) :
    Spec p87 mlDsa87 rind.der.mlDsa87Oid der.val (KeyPair.from_pkcs8 p87 der) := by
  refine from_pkcs8_spec h hent p87 impl87.pk gen87 mlDsa87 _ oid87 ?_ ?_ ?_
    (from_seed_87_returns h hmcdt hent)
    (from_secret_key_87_returns h hmcdt hent) der
  · exact secret_len set87 (by decide) (by decide) (by decide) (by decide)
  · intro ξ b pk sk hg
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_seed_87 h hmcdt hent ξ b pk sk hg)
    exact ⟨r, hr⟩
  · intro sk b Ahat hA
    obtain ⟨r, hr, -⟩ := eq_ok_of_spec (from_secret_key_87 h hmcdt hent sk b Ahat hA)
    exact ⟨r, hr⟩

end rind.x86_64.MlDsaPkcs8
