module
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaKeygen
@[expose] public section

/-!
# ML-DSA's key pair API on x86_64, against FIPS 204

`KeyPair::from_seed` of a 32-byte seed `ξ` is FIPS 204's
`ML-DSA.KeyGen_internal(ξ)` (Algorithm 6): the key pair keeps `ξ` and the
private key `sk` it returns, and its public key holds `pk` with
`tr = H(pk, 64)`, as `PublicKey::new` makes one, so `MlDsaApi`'s `verify_44`,
`verify_65` and `verify_87` take it. The public constructor takes a fixed
32-byte array. The PKCS#8 loader rejects any other seed length.
`KeyPair::generate` is `ML-DSA.KeyGen` (Algorithm 1): the same, of the 32
bytes the system random source draws, or a refusal if the draw fails. The draw
itself is outside the functional spec.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa

namespace rind.x86_64

open rind.x86_64.mldsa

open rind.Loop MlDsaRoutines MlDsaParams MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeygen

namespace MlDsaKeyPair

/-- `Polys::new(n)`: `n` polynomials. -/
theorem polys_new_spec (n : Usize) :
    mid.mldsa.Polys.new n ⦃ p =>
      ∃ s : Slice low.generic.mldsa_poly.MldsaPoly, p = some s ∧ s.length = n.val ⦄ := by
  unfold mid.mldsa.Polys.new
  step with alloc.vec.from_elem_global_spec low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone
    low.generic.mldsa_poly.MldsaPoly.ZERO n rfl as ⟨v, hv, hvl⟩
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok, WP.spec_ok]
  exact ⟨_, rfl, by simpa [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length] using hvl⟩

/-- `polys_mut` of allocated polynomials: them, written back whole. -/
theorem polys_mut_some (s : Slice low.generic.mldsa_poly.MldsaPoly) :
    mid.mldsa.Polys.polys_mut (some s) = ok (s, fun s' => some s') := by
  simp [mid.mldsa.Polys.polys_mut, core.option.Option.as_deref_mut, core.ops.deref.DerefMutBoxInst,
    alloc.boxed.Box.deref_mut, core.option.Option.unwrap_or_default]

/-- `tr_of`: the 64 bytes after `ρ` and `K`. -/
theorem tr_of_spec (sk : Slice U8) (h : 128 ≤ sk.length) :
    mid.mldsa.tr_of sk ⦃ t => t.val = (sk.val.drop 64).take 64 ⦄ := by
  have hsl : sk.val.length = sk.length := rfl
  unfold mid.mldsa.tr_of
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8) as ⟨s, back, hs, hback⟩
  unfold mid.mldsa.SEED_LEN
  step as ⟨i, hi⟩
  step with sk_s_spec as ⟨i1, hi1⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := i, «end» := i1 } sk
    (by show i.val ≤ i1.val; omega) (by show i1.val ≤ sk.length; omega) as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1
    (by rw [hs1l]; simp [Slice.length, hs, hi, hi1]) as ⟨s2, hs2⟩
  subst hs2 hback
  rw [Std.Array.from_slice_val _ _ (by rw [hs1]; simp [List.slice, hi, hi1]; omega), hs1]
  simp [List.slice, hi, hi1]

/-- `KeyPair::tr` reads the private key's bytes. -/
theorem key_pair_tr {X Sig : Type} {n m : Usize}
    (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig) (hsk : IsBytes P.utilByteArraySecretKeyInst)
    (kp : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig) :
    mid.mldsa.KeyPair.tr P kp = mid.mldsa.tr_of kp.secret_key.to_slice := by
  unfold mid.mldsa.KeyPair.tr
  simp only [utilByteArrayInst_secretKey, hsk.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  rfl

/-- `KeyPair::from_seed` keeps the seed and the private key `keygen` writes,
and its public key holds the public key `keygen` writes, with the `tr` it
reads back from the private key. -/
theorem from_seed_spec (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hpk : IsBytes P.ParamsInst.utilByteArrayPublicKeyInst) (hI : IsKeygen P) (hm : 128 ≤ m.val)
    (E : Usize) (hE : mid.mldsa.secret_expansion_len P.ParamsInst = ok E)
    (seed : Std.Array U8 32#usize) (pkS skS : List Byte) (Q : Slice Coeffs → Prop)
    (hkg : ∀ (pk sk : Slice U8) (expanded : Slice Coeffs), pk.length = n.val → sk.length = m.val →
      expanded.length = E.val → mid.mldsa.keygen P.ParamsInst seed pk sk expanded ⦃ r =>
        bv r.1.val = pkS ∧ bv r.2.1.val = skS ∧ r.1.length = pk.length ∧ r.2.1.length = sk.length ∧
          Q r.2.2 ⦄) :
    mid.mldsa.KeyPair.from_seed P seed ⦃ r => r.1.seed = .Some seed ∧ bv r.1.secret_key.val = skS ∧
      bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = (skS.drop 64).take 64 ∧
      MlDsaVerify.Owned P.ParamsInst r.2.key.expanded r.2.bytes.to_slice ∧
      ∃ s, r.1.expanded = some s ∧ Q s ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨c, hc, hco⟩ := MlDsaVerify.Owned.new
  unfold mid.mldsa.KeyPair.from_seed
  simp only [he, low.ct.into_secret, utilByteArrayInst_secretKey, utilByteArrayInst_publicKey,
    hI.sk.zeroed, hpk.zeroed, hE, bind_ok]
  refine WP.spec_bind (polys_new_spec E) fun p hp => ?_
  obtain ⟨s, hps, hsl⟩ := hp
  subst hps
  simp only [core.mem.manually_drop.ManuallyDrop.new, hpk.as_mut, hI.sk.as_mut,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut, hI.keygen,
    polys_mut_some, uncurry_apply_pair, bind_ok, Std.bind_assoc]
  refine WP.spec_bind (hkg _ _ s ?_ ?_ hsl) fun r hr => ?_
  · simp [Slice.length]
  · simp [Slice.length]
  obtain ⟨pk1, sk1, s1⟩ := r
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hr
  simp only [uncurry_apply_pair, bind_ok] at hr1 hr2 hr3 hr4 hr5 ⊢
  have hsk1 : sk1.length = m.val := by rw [hr4]; simp [Slice.length]
  have hpk1 : pk1.length = n.val := by rw [hr3]; simp [Slice.length]
  have hsk1' : sk1.val.length = m.val := hsk1
  simp only [dite_eq_left hsk1, dite_eq_left hpk1, key_pair_tr P.ParamsInst hI.sk]
  refine WP.spec_bind (tr_of_spec _ ?_) fun a ha => ?_
  · simp [Slice.length]; omega
  simp only [low.ct.into_public, mid.mldsa.PublicKey.with_tr, mid.mldsa.VerifyingKey.new, hc, bind_ok,
    WP.spec_ok]
  refine ⟨trivial, ?_, ?_, ?_, hco _ _, _, rfl, hr5⟩
  · rw [← hr2, Std.Array.from_val]
  · rw [← hr1, Std.Array.from_val]
  · rw [ha, ← hr2, Std.Array.val_to_slice, Std.Array.from_val, bv, bv, List.map_take, List.map_drop]

/-- `secret_expansion_len`: `K·L` polynomials of `Â`, `L` of `ŝ₁`, and `K`
each of `ŝ₂` and `t̂₀`. -/
theorem secret_expansion_len_set {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : L.val ≤ 7) :
    mid.mldsa.secret_expansion_len P ⦃ E => E.val = K.val * L.val + L.val + 2 * K.val ⦄ := by
  unfold mid.mldsa.secret_expansion_len
  rw [hK, hL, bind_ok, bind_ok]
  have : K.val * L.val ≤ 56 := by nlinarith
  step*

/-- The `tr` that `ML-DSA.KeyGen_internal` puts in its private key is
`H(pk, 64)`. -/
theorem stored_tr (p : Params) (b : Bounds) (ξ pkS skS : List Byte)
    (hgen : keyGenInternal p b ξ = some (pkS, skS)) : (skS.drop 64).take 64 = pkTr pkS := by
  obtain ⟨Ahat, s1, s2, -, -, -, hsk⟩ := keyGenInternal_some p b ξ pkS skS hgen
  have hHl : (seedH p ξ).length = 128 := by
    rw [seedH, H, MlDsaExpandS.length_shake256]
  have h3 : (H pkS 64).length = 64 := by
    rw [H, MlDsaExpandS.length_shake256]
  rw [hsk, skEncode, pkTr]
  simp only [List.append_assoc]
  rw [← List.append_assoc ((seedH p ξ).take 32),
    List.drop_left' (by simp [hHl]), List.take_left' h3]

/-- ML-DSA-87's `mldsa::KeyPair::from_seed` is FIPS 204's
`ML-DSA.KeyGen_internal` (Algorithm 6). -/
theorem pair_from_seed_87 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa87 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops87 seed ⦃ r => r.1.seed = .Some seed ∧ bv r.1.secret_key.val = skS ∧
      bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
      MlDsaVerify.Owned params87 r.2.key.expanded r.2.bytes.to_slice ∧
      ∃ s, r.1.expanded = some s ∧ Holds mlDsa87 b skS s ⦄ := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params87 _ _ set87.K set87.L (by decide) (by decide))
  rw [← stored_tr _ _ _ _ _ hgen]
  exact from_seed_spec hent ops87 impl87.pk gen87 (by decide) E hE seed pkS skS _
    fun pk sk ex hpl hsl hel => keygen_87 h hmcdt seed pk sk ex hpl hsl (by rw [hel, hEv]; rfl) b pkS skS hgen

/-- ML-DSA-65's, as `pair_from_seed_87`. -/
theorem pair_from_seed_65 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa65 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops65 seed ⦃ r => r.1.seed = .Some seed ∧ bv r.1.secret_key.val = skS ∧
      bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
      MlDsaVerify.Owned params65 r.2.key.expanded r.2.bytes.to_slice ∧
      ∃ s, r.1.expanded = some s ∧ Holds mlDsa65 b skS s ⦄ := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params65 _ _ set65.K set65.L (by decide) (by decide))
  rw [← stored_tr _ _ _ _ _ hgen]
  exact from_seed_spec hent ops65 impl65.pk gen65 (by decide) E hE seed pkS skS _
    fun pk sk ex hpl hsl hel => keygen_65 h hmcdt seed pk sk ex hpl hsl (by rw [hel, hEv]; rfl) b pkS skS hgen

/-- ML-DSA-44's, as `pair_from_seed_87`. -/
theorem pair_from_seed_44 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa44 b (bv seed.val) = some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops44 seed ⦃ r => r.1.seed = .Some seed ∧ bv r.1.secret_key.val = skS ∧
      bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
      MlDsaVerify.Owned params44 r.2.key.expanded r.2.bytes.to_slice ∧
      ∃ s, r.1.expanded = some s ∧ Holds mlDsa44 b skS s ⦄ := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params44 _ _ set44.K set44.L (by decide) (by decide))
  rw [← stored_tr _ _ _ _ _ hgen]
  exact from_seed_spec hent ops44 impl44.pk gen44 (by decide) E hE seed pkS skS _
    fun pk sk ex hpl hsl hel => keygen_44 h hmcdt seed pk sk ex hpl hsl (by rw [hel, hEv]; rfl) b pkS skS hgen

/-- The seed a key pair keeps, if it has one. -/
def heldSeed {X PK SK Sig : Type} (kp : mid.mldsa.KeyPair X PK SK Sig) : Option (Std.Array U8 32#usize) :=
  match kp.seed with
  | .None => none
  | .Some seed => some seed

/-- What a key pair expanded from seed `ξ` holds: `ξ`, the private key `sk`,
the public key `pk` with `tr = H(pk, 64)`, as `MlDsaApi`'s verification
theorems take it, an expansion cache keeping only the public key's
(`MlDsaVerify.Owned`), and expanded polynomials satisfying `Q`. -/
def Expanded {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig) (ξ pkS skS : List Byte)
    (Q : Slice Coeffs → Prop) : Prop :=
  (heldSeed kp.pair).map (fun s => bv s.val) = some ξ ∧ bv kp.pair.secret_key.val = skS ∧
    bv (mid.mldsa.PublicKey.bytes kp.public).val = pkS ∧
    bv (mid.mldsa.PublicKey.key kp.public).tr.val = pkTr (bv (mid.mldsa.PublicKey.bytes kp.public).val) ∧
    MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst (mid.mldsa.PublicKey.key kp.public).expanded
      (mid.mldsa.PublicKey.bytes kp.public).to_slice ∧
    ∃ s, kp.pair.expanded = some s ∧ Q s

/-- `from_parts` of `from_seed`'s pair is `Expanded`. -/
theorem from_parts_expanded {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (seed : Std.Array U8 32#usize) (pkS skS : List Byte) (Q : Slice Coeffs → Prop)
    (p : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig ×
      mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hp : p.1.seed = .Some seed ∧ bv p.1.secret_key.val = skS ∧ bv p.2.bytes.val = pkS ∧
      bv p.2.key.tr.val = pkTr pkS ∧
      MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst p.2.key.expanded p.2.bytes.to_slice ∧
      ∃ s, p.1.expanded = some s ∧ Q s) :
    high.signature.ml_dsa.KeyPair.from_parts P p ⦃ kp => Expanded P kp (bv seed.val) pkS skS Q ⦄ := by
  obtain ⟨hs, hsk, hpk, htr, hco, hq⟩ := hp
  obtain ⟨pair, pub⟩ := p
  simp only at hs hsk hpk htr hco hq
  simp only [high.signature.ml_dsa.KeyPair.from_parts, uncurry_apply_pair, WP.spec_ok, Expanded]
  refine ⟨?_, hsk, hpk, ?_, hco, hq⟩
  · rw [heldSeed, hs]; rfl
  · rw [hpk]; exact htr

/-- `KeyPair::from_pkcs8_seed` passes a 32-byte seed to the infallible
`KeyPair::from_seed` and rejects any other length. -/
theorem api_from_seed_spec {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (seed : Slice U8) (pkS skS : List Byte) (Q : Slice Coeffs → Prop)
    (hmid : ∀ a : Std.Array U8 32#usize, a.val = seed.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ r => r.1.seed = .Some a ∧
        bv r.1.secret_key.val = skS ∧ bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
        MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst r.2.key.expanded r.2.bytes.to_slice ∧
        ∃ s, r.1.expanded = some s ∧ Q s ⦄) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed P seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ Expanded P kp (bv seed.val) pkS skS Q) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄ := by
  unfold high.signature.ml_dsa.KeyPair.from_pkcs8_seed high.signature.ml_dsa.KeyPair.from_seed core.array.TryFromSharedArraySlice.try_from
  simp only [Std.bind_assoc]
  by_cases hl : seed.length = 32
  · have hs : seed.len = 32#usize := by scalar_tac
    rw [dite_eq_left hs]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hv : (Std.Array.from seed.val (by scalar_tac) : Std.Array U8 32#usize).val = seed.val :=
      Std.Array.from_val _ _
    refine WP.spec_bind (hmid _ hv) fun p hp => ?_
    refine WP.spec_bind (from_parts_expanded P _ pkS skS Q p hp) fun kp hkp => ?_
    rw [hv] at hkp
    simp only [WP.spec_ok]
    exact ⟨fun _ => ⟨kp, rfl, hkp⟩, fun h' => absurd hl h'⟩
  · have hs : ¬ seed.len = 32#usize := by intro he; apply hl; rw [← Slice.len_val, he]; rfl
    rw [dite_eq_right hs]
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      high.signature.ml_dsa.KeyPair.from_pkcs8_seed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, hl]

/-- `KeyPair::generate` is the pair `from_seed` expands the 32 bytes the
system random source draws to, and refuses a failed draw. -/
theorem api_generate_spec (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (pkS skS : List Byte) (Q : Slice Coeffs → Prop)
    (hmid : ∀ a : Std.Array U8 32#usize, a.val = out.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ r => r.1.seed = .Some a ∧
        bv r.1.secret_key.val = skS ∧ bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
        MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst r.2.key.expanded r.2.bytes.to_slice ∧
        ∃ s, r.1.expanded = some s ∧ Q s ⦄) :
    high.signature.ml_dsa.KeyPair.generate P ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = .Ok kp ∧ Expanded P kp (bv out.val) pkS skS Q
      | .Err _ => res = .Err .RngFailed ⦄ := by
  obtain ⟨e, he⟩ := hent
  unfold high.signature.ml_dsa.KeyPair.generate mid.mldsa.KeyPair.generate
    mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, Std.Array.to_slice_mut, hfill, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  rcases r with _ | err
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Std.bind_assoc]
    have hval : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).val = out.val :=
      Std.Array.from_slice_val _ _ hout
    refine WP.spec_bind (hmid _ hval) fun p hp => ?_
    refine WP.spec_bind (from_parts_expanded P _ pkS skS Q p hp) fun kp hkp => ?_
    rw [hval] at hkp
    simp only [WP.spec_ok]
    exact ⟨kp, rfl, hkp⟩
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- ML-DSA-87's `KeyPair::from_pkcs8_seed` rejects lengths other than 32 bytes.
For a 32-byte seed `ξ` it implements FIPS 204's `ML-DSA.KeyGen_internal(ξ)`
(Algorithm 6) for any bounds within which `ExpandA` and `ExpandS` finish. -/
theorem from_seed_87 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Slice U8) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa87 b (bv seed.val) = some (pkS, skS)) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p87 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ Expanded p87 kp (bv seed.val) pkS skS (Holds mlDsa87 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  api_from_seed_spec p87 seed pkS skS _ fun a ha =>
    pair_from_seed_87 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen)

/-- ML-DSA-65's, as `from_seed_87`. -/
theorem from_seed_65 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Slice U8) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa65 b (bv seed.val) = some (pkS, skS)) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p65 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ Expanded p65 kp (bv seed.val) pkS skS (Holds mlDsa65 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  api_from_seed_spec p65 seed pkS skS _ fun a ha =>
    pair_from_seed_65 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen)

/-- ML-DSA-44's, as `from_seed_87`. -/
theorem from_seed_44 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Slice U8) (b : Bounds) (pkS skS : List Byte)
    (hgen : keyGenInternal mlDsa44 b (bv seed.val) = some (pkS, skS)) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p44 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ Expanded p44 kp (bv seed.val) pkS skS (Holds mlDsa44 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄ :=
  api_from_seed_spec p44 seed pkS skS _ fun a ha =>
    pair_from_seed_44 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen)

/-! ## What a returned key pair holds, without termination

The theorems above assume bounds within which `ExpandA` and `ExpandS` finish.
Those below assume none: whenever rind returns a key pair, some bounds make
`ML-DSA.KeyGen_internal(ξ)` return its keys. -/

/-- `KeyPair::from_seed` does not return when `keygen` does not. -/
theorem from_seed_diverges (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Operations X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hpk : IsBytes P.ParamsInst.utilByteArrayPublicKeyInst) (hI : IsKeygen P)
    (E : Usize) (hE : mid.mldsa.secret_expansion_len P.ParamsInst = ok E) (seed : Std.Array U8 32#usize)
    (hkg : ∀ (pk sk : Slice U8) (expanded : Slice Coeffs), pk.length = n.val → sk.length = m.val →
      expanded.length = E.val → mid.mldsa.keygen P.ParamsInst seed pk sk expanded ⦃ _ => False ⦄div) :
    mid.mldsa.KeyPair.from_seed P seed ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.KeyPair.from_seed
  simp only [he, low.ct.into_secret, utilByteArrayInst_secretKey, utilByteArrayInst_publicKey,
    hI.sk.zeroed, hpk.zeroed, hE, bind_ok]
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (polys_new_spec E)) fun p hp => ?_
  obtain ⟨s, hps, hsl⟩ := hp
  subst hps
  simp only [core.mem.manually_drop.ManuallyDrop.new, hpk.as_mut, hI.sk.as_mut,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut, hI.keygen,
    polys_mut_some, uncurry_apply_pair, bind_ok, Std.bind_assoc]
  exact WP.dspec_bind (hkg _ _ s (by simp [Slice.length]) (by simp [Slice.length]) hsl) fun _ h => h.elim

/-- Whenever `KeyPair::from_pkcs8_seed` returns a key pair, some bounds
make `keyGenInternal p` return its keys. The loader rejects other lengths. -/
theorem api_from_seed_returns {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (seed : Slice U8) (p : Params) (Q : Bounds → List Byte → Slice Coeffs → Prop)
    (hmid : ∀ b pkS skS, keyGenInternal p b (bv seed.val) = some (pkS, skS) →
      ∀ a : Std.Array U8 32#usize, a.val = seed.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ r => r.1.seed = .Some a ∧
        bv r.1.secret_key.val = skS ∧ bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
        MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst r.2.key.expanded r.2.bytes.to_slice ∧
        ∃ s, r.1.expanded = some s ∧ Q b skS s ⦄)
    (hdiv : (∀ b pkS skS, keyGenInternal p b (bv seed.val) ≠ some (pkS, skS)) →
      ∀ a : Std.Array U8 32#usize, a.val = seed.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ _ => False ⦄div) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed P seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pkS skS, keyGenInternal p b (bv seed.val) = some (pkS, skS) ∧
        Expanded P kp (bv seed.val) pkS skS (Q b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div := by
  by_cases hex : ∃ b pkS skS, keyGenInternal p b (bv seed.val) = some (pkS, skS)
  · obtain ⟨b, pkS, skS, hgen⟩ := hex
    refine WP.dspec_mono (WP.spec_dspec _ _ _ (api_from_seed_spec P seed pkS skS (Q b skS) (hmid b pkS skS hgen)))
      fun r hr => ⟨fun hl => ?_, hr.2⟩
    obtain ⟨kp, hkp, he⟩ := hr.1 hl
    exact ⟨kp, hkp, b, pkS, skS, hgen, he⟩
  have hno : ∀ b pkS skS, keyGenInternal p b (bv seed.val) ≠ some (pkS, skS) :=
    fun b pkS skS hg => hex ⟨b, pkS, skS, hg⟩
  by_cases hl : seed.length = 32
  · unfold high.signature.ml_dsa.KeyPair.from_pkcs8_seed high.signature.ml_dsa.KeyPair.from_seed core.array.TryFromSharedArraySlice.try_from
    simp only [Std.bind_assoc]
    have hs : seed.len = 32#usize := by scalar_tac
    rw [dite_eq_left hs]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact WP.dspec_bind (hdiv hno _ (Std.Array.from_val _ _)) fun _ h => h.elim
  · have hv : ∀ a : Std.Array U8 32#usize, a.val ≠ seed.val := fun a ha => hl (by
      rw [show seed.length = seed.val.length from rfl, ← ha]; simp)
    refine WP.dspec_mono (WP.spec_dspec _ _ _ (api_from_seed_spec P seed [] [] (fun _ => True)
      fun a ha => absurd ha (hv a))) fun r hr => ⟨fun h' => absurd h' hl, hr.2⟩

/-- `KeyPair::generate`, as `api_from_seed_returns`: whenever the draw
succeeds and it returns a key pair, some bounds make `keyGenInternal p` return
its keys. -/
theorem api_generate_returns (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (p : Params) (Q : Bounds → List Byte → Slice Coeffs → Prop)
    (hmid : ∀ b pkS skS, keyGenInternal p b (bv out.val) = some (pkS, skS) →
      ∀ a : Std.Array U8 32#usize, a.val = out.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ r => r.1.seed = .Some a ∧
        bv r.1.secret_key.val = skS ∧ bv r.2.bytes.val = pkS ∧ bv r.2.key.tr.val = pkTr pkS ∧
        MlDsaVerify.Owned P.midmldsaOperationsInst.ParamsInst r.2.key.expanded r.2.bytes.to_slice ∧
        ∃ s, r.1.expanded = some s ∧ Q b skS s ⦄)
    (hdiv : (∀ b pkS skS, keyGenInternal p b (bv out.val) ≠ some (pkS, skS)) →
      ∀ a : Std.Array U8 32#usize, a.val = out.val →
      mid.mldsa.KeyPair.from_seed P.midmldsaOperationsInst a ⦃ _ => False ⦄div) :
    high.signature.ml_dsa.KeyPair.generate P ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = .Ok kp ∧ ∃ b pkS skS, keyGenInternal p b (bv out.val) = some (pkS, skS) ∧
        Expanded P kp (bv out.val) pkS skS (Q b skS)
      | .Err _ => res = .Err .RngFailed ⦄div := by
  by_cases hex : ∃ b pkS skS, keyGenInternal p b (bv out.val) = some (pkS, skS)
  · obtain ⟨b, pkS, skS, hgen⟩ := hex
    refine WP.dspec_mono (WP.spec_dspec _ _ _
      (api_generate_spec hent P r out hout hfill pkS skS (Q b skS) (hmid b pkS skS hgen))) fun res hres => ?_
    rcases r with _ | _
    · obtain ⟨kp, hkp, he⟩ := hres
      exact ⟨kp, hkp, b, pkS, skS, hgen, he⟩
    · exact hres
  have hno : ∀ b pkS skS, keyGenInternal p b (bv out.val) ≠ some (pkS, skS) :=
    fun b pkS skS hg => hex ⟨b, pkS, skS, hg⟩
  obtain ⟨e, he⟩ := hent
  unfold high.signature.ml_dsa.KeyPair.generate mid.mldsa.KeyPair.generate
    mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, Std.Array.to_slice_mut, hfill, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  rcases r with _ | err
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Std.bind_assoc]
    exact WP.dspec_bind (hdiv hno _ (Std.Array.from_slice_val _ _ hout)) fun _ h => h.elim
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- ML-DSA-87's `mldsa::KeyPair::from_seed` does not return when no bounds let
`ML-DSA.KeyGen_internal` finish. -/
theorem pair_from_seed_87_diverges (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (hno : ∀ b pkS skS, keyGenInternal mlDsa87 b (bv seed.val) ≠ some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops87 seed ⦃ _ => False ⦄div := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params87 _ _ set87.K set87.L (by decide) (by decide))
  exact from_seed_diverges hent ops87 impl87.pk gen87 E hE seed fun pk sk ex hpl hsl hel =>
    keygen_set_diverges h hmcdt params87 _ _ _ _ _ _ _ _ set87 (by decide) (by decide) (by decide) seed pk sk ex
      hpl (by rw [hsl]; decide) (by rw [hel, hEv]; rfl) mlDsa87 rfl rfl (by decide) hno

/-- ML-DSA-65's `mldsa::KeyPair::from_seed` does not return when no bounds let
`ML-DSA.KeyGen_internal` finish. -/
theorem pair_from_seed_65_diverges (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (hno : ∀ b pkS skS, keyGenInternal mlDsa65 b (bv seed.val) ≠ some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops65 seed ⦃ _ => False ⦄div := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params65 _ _ set65.K set65.L (by decide) (by decide))
  exact from_seed_diverges hent ops65 impl65.pk gen65 E hE seed fun pk sk ex hpl hsl hel =>
    keygen_set_diverges h hmcdt params65 _ _ _ _ _ _ _ _ set65 (by decide) (by decide) (by decide) seed pk sk ex
      hpl (by rw [hsl]; decide) (by rw [hel, hEv]; rfl) mlDsa65 rfl rfl (by decide) hno

/-- ML-DSA-44's `mldsa::KeyPair::from_seed` does not return when no bounds let
`ML-DSA.KeyGen_internal` finish. -/
theorem pair_from_seed_44_diverges (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (seed : Std.Array U8 32#usize) (hno : ∀ b pkS skS, keyGenInternal mlDsa44 b (bv seed.val) ≠ some (pkS, skS)) :
    mid.mldsa.KeyPair.from_seed ops44 seed ⦃ _ => False ⦄div := by
  obtain ⟨E, hE, hEv⟩ := eq_ok_of_spec (secret_expansion_len_set params44 _ _ set44.K set44.L (by decide) (by decide))
  exact from_seed_diverges hent ops44 impl44.pk gen44 E hE seed fun pk sk ex hpl hsl hel =>
    keygen_set_diverges h hmcdt params44 _ _ _ _ _ _ _ _ set44 (by decide) (by decide) (by decide) seed pk sk ex
      hpl (by rw [hsl]; decide) (by rw [hel, hEv]; rfl) mlDsa44 rfl rfl (by decide) hno

/-- ML-DSA-87's PKCS#8 loader rejects seed lengths other than 32 bytes.
Whenever it returns a key pair, FIPS 204's `ML-DSA.KeyGen_internal(ξ)`
(Algorithm 6) returns its keys within some bounds. -/
theorem from_seed_87_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (seed : Slice U8) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p87 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pkS skS, keyGenInternal mlDsa87 b (bv seed.val) = some (pkS, skS) ∧
        Expanded p87 kp (bv seed.val) pkS skS (Holds mlDsa87 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div :=
  api_from_seed_returns p87 seed mlDsa87 (Holds mlDsa87)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_87 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_87_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-- Whenever ML-DSA-87's `KeyPair::generate` returns a key pair, the draw
succeeded and FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6) of the drawn
bytes returns its keys within some bounds. A failed draw is refused. -/
theorem generate_87_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.signature.ml_dsa.KeyPair.generate p87 ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = core.result.Result.Ok kp ∧ ∃ b pkS skS,
        keyGenInternal mlDsa87 b (bv out.val) = some (pkS, skS) ∧
          Expanded p87 kp (bv out.val) pkS skS (Holds mlDsa87 b skS)
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄div :=
  api_generate_returns hent p87 r out hout hfill mlDsa87 (Holds mlDsa87)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_87 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_87_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-- ML-DSA-65's PKCS#8 loader rejects seed lengths other than 32 bytes.
Whenever it returns a key pair, FIPS 204's `ML-DSA.KeyGen_internal(ξ)`
(Algorithm 6) returns its keys within some bounds. -/
theorem from_seed_65_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (seed : Slice U8) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p65 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pkS skS, keyGenInternal mlDsa65 b (bv seed.val) = some (pkS, skS) ∧
        Expanded p65 kp (bv seed.val) pkS skS (Holds mlDsa65 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div :=
  api_from_seed_returns p65 seed mlDsa65 (Holds mlDsa65)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_65 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_65_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-- Whenever ML-DSA-65's `KeyPair::generate` returns a key pair, the draw
succeeded and FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6) of the drawn
bytes returns its keys within some bounds. A failed draw is refused. -/
theorem generate_65_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.signature.ml_dsa.KeyPair.generate p65 ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = core.result.Result.Ok kp ∧ ∃ b pkS skS,
        keyGenInternal mlDsa65 b (bv out.val) = some (pkS, skS) ∧
          Expanded p65 kp (bv out.val) pkS skS (Holds mlDsa65 b skS)
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄div :=
  api_generate_returns hent p65 r out hout hfill mlDsa65 (Holds mlDsa65)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_65 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_65_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-- ML-DSA-44's PKCS#8 loader rejects seed lengths other than 32 bytes.
Whenever it returns a key pair, FIPS 204's `ML-DSA.KeyGen_internal(ξ)`
(Algorithm 6) returns its keys within some bounds. -/
theorem from_seed_44_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) (seed : Slice U8) :
    high.signature.ml_dsa.KeyPair.from_pkcs8_seed p44 seed ⦃ r =>
      (seed.length = 32 → ∃ kp, r = .Ok kp ∧ ∃ b pkS skS, keyGenInternal mlDsa44 b (bv seed.val) = some (pkS, skS) ∧
        Expanded p44 kp (bv seed.val) pkS skS (Holds mlDsa44 b skS)) ∧
      (seed.length ≠ 32 → r = .Err (.KeyRejected .WrongLength)) ⦄div :=
  api_from_seed_returns p44 seed mlDsa44 (Holds mlDsa44)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_44 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_44_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-- Whenever ML-DSA-44's `KeyPair::generate` returns a key pair, the draw
succeeded and FIPS 204's `ML-DSA.KeyGen_internal` (Algorithm 6) of the drawn
bytes returns its keys within some bounds. A failed draw is refused. -/
theorem generate_44_returns (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.signature.ml_dsa.KeyPair.generate p44 ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = core.result.Result.Ok kp ∧ ∃ b pkS skS,
        keyGenInternal mlDsa44 b (bv out.val) = some (pkS, skS) ∧
          Expanded p44 kp (bv out.val) pkS skS (Holds mlDsa44 b skS)
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄div :=
  api_generate_returns hent p44 r out hout hfill mlDsa44 (Holds mlDsa44)
    (fun b pkS skS hgen a ha =>
      pair_from_seed_44 h hmcdt hent a b pkS skS (by rw [ha]; exact hgen))
    fun hno a ha => pair_from_seed_44_diverges h hmcdt hent a
      fun b pkS skS hg => hno b pkS skS (by rw [← ha]; exact hg)

/-! ## Exact correspondence, including termination -/

private theorem mapM_ext {α β : Type} {f g : α → Option β} {xs : List α} {ys zs : List β}
    (hf : xs.mapM f = some ys) (hg : xs.mapM g = some zs)
    (he : ∀ i y z, f i = some y → g i = some z → y = z) : ys = zs := by
  induction xs generalizing ys zs with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hf hg; exact hf.symm.trans hg
  | cons a xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf hg
    obtain ⟨x, hx, l, hl, rfl⟩ := hf
    obtain ⟨y, hy, r, hr, rfl⟩ := hg
    rw [he a x y hx hy, ih hl hr]

-- Both samplers take the first 256 accepted coefficients of a common
-- SHAKE128 stream, even when one bound includes more of that stream.
private theorem expandA_unique {p : Params} {b c : Bounds} {ρ : List Byte} {A B : List (List Poly)}
    (ha : expandA p b ρ = some A) (hb : expandA p c ρ = some B) : A = B := by
  unfold expandA at ha hb
  refine mapM_ext ha hb fun i _ _ hi hi' => mapM_ext hi hi' fun j _ _ hj hj' => ?_
  let M := ρ ++ integerToBytes j 1 ++ integerToBytes i 1
  let L := b.rejNTT + c.rejNTT
  have sample (m : ℕ) (hm : m ≤ L) (a : Poly) (h : rejNTTPoly m M = some a) :
      a = Vector.ofFn fun k => ((accepted (rind.spec.shake128 M L)).take 256).getD k.val 0 := by
    rw [rejNTTPoly, G, ← MlDsaExpand.shake_take M m L hm] at h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(rejNTTLoop_take _ _ _ hm _ hs).2, List.take_of_length_le (le_of_eq (MlDsaExpand.length_shake M L))]
  exact (sample _ (Nat.le_add_right _ _) _ hj).trans (sample _ (Nat.le_add_left _ _) _ hj').symm

private theorem holds_all {p : Params} {b : Bounds} {sk : List Byte} {ex : Slice Coeffs}
    (h : Holds p b sk ex) (ha : ∃ A, expandA p b (sk.take 32) = some A) :
    ∀ c, Holds p c sk ex := by
  intro c ρ K tr s1 s2 t0 hd A hA
  have he : sk.take 32 = ρ := congrArg Prod.fst hd
  obtain ⟨B, hB⟩ := ha
  rw [he] at hB
  rw [expandA_unique hA hB]
  exact h ρ K tr s1 s2 t0 hd B hB

/-- A successful draw yields exactly the keys Algorithm 6 can produce within
some bounds. The stored expansion works for every bound. A failed draw always
returns RngFailed, even when no bounds suffice for the unused bytes. -/
def Generates {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (p : Params) (pk sk : List Byte) : Prop :=
  (r = .Ok () → ∃ b, keyGenInternal p b (bv out.val) = some (pk, sk)) ↔
    high.signature.ml_dsa.KeyPair.generate P ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = .Ok kp ∧ Expanded P kp (bv out.val) pk sk (fun ex => ∀ b, Holds p b sk ex)
      | .Err _ => res = .Err .RngFailed ⦄

private theorem generates_iff (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X Sig : Type} {n m : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (p : Params) (pk sk : List Byte)
    (total : ∀ b, keyGenInternal p b (bv out.val) = some (pk, sk) →
      high.signature.ml_dsa.KeyPair.generate P ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ kp, res = .Ok kp ∧ Expanded P kp (bv out.val) pk sk (Holds p b sk)
        | .Err _ => res = .Err .RngFailed ⦄)
    (returns : high.signature.ml_dsa.KeyPair.generate P ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ kp, res = .Ok kp ∧ ∃ b pk' sk', keyGenInternal p b (bv out.val) = some (pk', sk') ∧
        Expanded P kp (bv out.val) pk' sk' (Holds p b sk')
      | .Err _ => res = .Err .RngFailed ⦄div) :
    Generates P r out p pk sk := by
  unfold Generates
  rcases r with ⟨⟩ | err
  · constructor
    · intro h
      obtain ⟨b, hg⟩ := h rfl
      refine WP.spec_mono (total b hg) fun res hr => ?_
      obtain ⟨kp, hr, u, v, w, x, y, ex, he, hh⟩ := hr
      exact ⟨kp, hr, u, v, w, x, y, ex, he, holds_all hh (keyGen_expandA p b _ _ _ hg)⟩
    · intro h _
      obtain ⟨res, hr, kp, rfl, he⟩ := eq_ok_of_spec h
      rw [hr, WP.dspec_ok] at returns
      obtain ⟨kp', hk, b, pk', sk', hg, he'⟩ := returns
      cases hk
      rw [← he.2.1, ← he.2.2.1, he'.2.1, he'.2.2.1]
      exact ⟨b, hg⟩
  · constructor
    · intro _
      obtain ⟨e, he⟩ := hent
      unfold high.signature.ml_dsa.KeyPair.generate mid.mldsa.KeyPair.generate
        mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
      simp [he, lift, Std.Array.to_slice_mut, hfill, core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    · intro _ he
      cases he

/-- ML-DSA-87 key generation and Algorithm 1 have the same outcomes. -/
theorem generate_87 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (pk sk : List Byte) : Generates p87 r out mlDsa87 pk sk :=
  generates_iff hent p87 r out hfill mlDsa87 pk sk
    (fun b hg => api_generate_spec hent p87 r out hout hfill pk sk _ fun a ha =>
      pair_from_seed_87 h hmcdt hent a b pk sk (by rw [ha]; exact hg))
    (generate_87_returns h hmcdt hent r out hout hfill)

/-- ML-DSA-65 key generation and Algorithm 1 have the same outcomes. -/
theorem generate_65 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (pk sk : List Byte) : Generates p65 r out mlDsa65 pk sk :=
  generates_iff hent p65 r out hfill mlDsa65 pk sk
    (fun b hg => api_generate_spec hent p65 r out hout hfill pk sk _ fun a ha =>
      pair_from_seed_65 h hmcdt hent a b pk sk (by rw [ha]; exact hg))
    (generate_65_returns h hmcdt hent r out hout hfill)

/-- ML-DSA-44 key generation and Algorithm 1 have the same outcomes. -/
theorem generate_44 (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (pk sk : List Byte) : Generates p44 r out mlDsa44 pk sk :=
  generates_iff hent p44 r out hfill mlDsa44 pk sk
    (fun b hg => api_generate_spec hent p44 r out hout hfill pk sk _ fun a ha =>
      pair_from_seed_44 h hmcdt hent a b pk sk (by rw [ha]; exact hg))
    (generate_44_returns h hmcdt hent r out hout hfill)

end MlDsaKeyPair

end rind.x86_64
