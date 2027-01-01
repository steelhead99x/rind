module
public import Rind.X86_64.MlDsaSignApi
public import Rind.X86_64.MlDsaLoad
@[expose] public section

/-!
# Streaming pure ML-DSA on x86_64

The two streams borrow different keys but update exactly the same SHAKE256
state. The list of updates has no length bound, even in bytes. Only each
individual slice has to fit in a usize.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa rind.x86_64.mldsa

namespace rind.x86_64.MlDsaStream

open rind.Loop MlDsaParams MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeygen MlDsaKeyPair
  MlDsaSignApi MlDsaLoad high.signature.ml_dsa

variable {X : Type} {n m s : Usize}

/-- Both halves of one key pair. In particular the stream starts from the
public key's hash, whereas one-shot signing reads it from the private key. -/
structure Valid (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (kp : KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (p : Params) (b : Bounds) (seed : Option (List Byte)) (pk sk : List Byte) : Prop where
  seed_eq : (heldSeed kp.pair).map (fun a => bv a.val) = seed
  bytes : bv (mid.mldsa.PublicKey.bytes kp.public).val = pk
  tr : bv (mid.mldsa.PublicKey.key kp.public).tr.val = pkTr pk
  stored : skTr sk = pkTr pk
  owned : Owned P.midmldsaOperationsInst.ParamsInst (mid.mldsa.PublicKey.key kp.public).expanded
    (mid.mldsa.PublicKey.bytes kp.public).to_slice
  signs : Signs kp p b sk
  matrix : ∃ Ahat, expandA p b (sk.take 32) = some Ahat

/-- Key generation supplies the same invariant as private key loading. -/
theorem valid_of_expanded {P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)}
    {kp : KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)}
    {p : Params} {b : Bounds} {ξ pk sk : List Byte}
    (hg : keyGenInternal p b ξ = some (pk, sk)) (he : Expanded P kp ξ pk sk (Holds p b sk)) :
    Valid P kp p b (some ξ) pk sk :=
  ⟨he.1, he.2.2.1, he.2.2.1 ▸ he.2.2.2.1, stored_tr p b ξ pk sk hg, he.2.2.2.2.1,
    Expanded.signs he, keyGen_expandA p b ξ pk sk hg⟩

/-- FIPS 204's message, without a bound on its concatenated length. -/
def message (chunks : List (Slice U8)) : List Byte := (chunks.map (fun x => bv x.val)).flatten

/-- Updating either stream retains the borrowed key and absorbs all the chunks in order. -/
theorem updates {T : Type} (h : RunsSha3) (mk : mid.mldsa.MuHasher → T)
    (update : T → Slice U8 → Result T)
    (hu : ∀ a x, update (mk a) x = do let a' ← mid.mldsa.MuHasher.update a x; ok (mk a'))
    (chunks : List (Slice U8)) (a : mid.mldsa.MuHasher) (M : List Byte)
    (ha : SpongeAbsorbed 136 a.s a.used.val M) :
    chunks.foldlM update (mk a) ⦃ t => ∃ a', t = mk a' ∧
      SpongeAbsorbed 136 a'.s a'.used.val (M ++ message chunks) ⦄ := by
  induction chunks generalizing a M with
  | nil =>
    exact (WP.spec_ok _).mpr ⟨a, rfl, by simpa [message] using ha⟩
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_tc_eq, hu, mid.mldsa.MuHasher.update, Std.bind_assoc, bind_ok]
    step with sponge_absorb_spec h (by decide) a M ha x as ⟨a', ha'⟩
    simpa [message, List.append_assoc] using ih a' _ ha'

/-- The representative that signing and verification pass to their internal
operations is H(tr || M′, 64) for M′ formatted from the concatenation. -/
theorem representative {T : Type} (h : RunsSha3) (mk : mid.mldsa.MuHasher → T)
    (update : T → Slice U8 → Result T)
    (hu : ∀ a x, update (mk a) x = do let a' ← mid.mldsa.MuHasher.update a x; ok (mk a'))
    (tr : Std.Array U8 64#usize) (ctx : Slice U8) (chunks : List (Slice U8)) (hc : ctx.length ≤ 255) :
    ∃ a t μ M', mid.mldsa.MuHasher.new_validated tr ctx = ok a ∧
      chunks.foldlM update (mk a) = ok (mk t) ∧ mid.mldsa.MuHasher.finish t = ok μ ∧
      formatPure (bv ctx.val) (message chunks) = some M' ∧ bv μ.val = messageRep (bv tr.val) M' := by
  obtain ⟨a, ha0, ha⟩ := eq_ok_of_spec (mu_hasher_new_validated_spec h tr ctx hc)
  obtain ⟨_, he, t, rfl, ht⟩ := eq_ok_of_spec (updates h mk update hu chunks a _ ha)
  obtain ⟨μ, hf, hμ⟩ := eq_ok_of_spec (finish_spec h t _ ht)
  refine ⟨a, t, μ, integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val ++ message chunks,
    ha0, he, hf, ?_, ?_⟩
  · simp [formatPure, MlDsaApi.bv_length, hc, integerToBytes, List.range_succ]
  · rw [hμ, messageRep, H]
    simp only [List.append_assoc]

variable (P : ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
  (kp : KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
  (key : mid.mldsa.PublicKey X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
  (ctx : Slice U8) (chunks : List (Slice U8))

/-- Start, feed each chunk, then sign. -/
def sign : Result (core.result.Result (Std.Array U8 s) error.Error) := do
  let t ← KeyPair.signer P kp ctx
  let t' ← chunks.foldlM (Signer.update P) t
  Signer.sign P t'

/-- Start, feed each chunk, then check the signature. -/
def verify (sig : Slice U8) : Result (core.result.Result Unit error.Error) := do
  let t ← PublicKey.verifier P key ctx
  let t' ← chunks.foldlM (Verifier.update P) t
  Verifier.verify P t' sig

private theorem propagate {α : Type} (x : Result (core.result.Result α error.Error))
    (k : core.result.Result α error.Error → Result (core.result.Result α error.Error))
    (hk : ∀ r, k r = ok r) : Std.bind x k = x := by
  rw [funext hk, Std.bind_pure]

/-- The signing operation on the exact representative, including its RNG
draw, failures and possible divergence. -/
theorem sign_mu (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {p : Params} {b : Bounds} {seed : Option (List Byte)} {pk sk : List Byte}
    (hk : Valid P kp p b seed pk sk) (hc : ctx.length ≤ 255) :
    ∃ M', ∃ μ : Std.Array U8 64#usize, formatPure (bv ctx.val) (message chunks) = some M' ∧
      bv μ.val = messageRep (skTr sk) M' ∧
      sign P kp ctx chunks = mid.mldsa.KeyPair.sign_mu P.midmldsaOperationsInst kp.pair μ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨a, t, μ, M', ha, ht, hf, hm, hμ⟩ := representative h (Signer.mk kp)
    (Signer.update P) (by intros; rfl) (mid.mldsa.PublicKey.key kp.public).tr ctx chunks hc
  refine ⟨M', μ, hm, by rw [hμ, hk.tr, hk.stored], ?_⟩
  simp only [sign, KeyPair.signer, high.signature.ml_dsa.Context.as_bytes,
    mid.mldsa.PublicKey.hasher_validated, ha, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ht, Signer.sign, mid.mldsa.KeyPair.sign_hashed,
    he, hf]
  apply propagate
  rintro (_ | _) <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Verification uses the same public key, cache and representative as
Algorithm 8, including early refusals for malformed signatures. -/
theorem verify_mu (S : Suite) (key : S.Public) (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8)
    (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (hc : ctx.length ≤ 255) :
    ∃ M', ∃ μ : Std.Array U8 64#usize, formatPure (bv ctx.val) (message chunks) = some M' ∧
      bv μ.val = messageRep (pkTr (bv key.bytes.val)) M' ∧
      verify S.api key ctx chunks sig =
        mid.mldsa.verify_internal S.api.midmldsaOperationsInst.ParamsInst key.bytes.to_slice key.key.expanded μ sig := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨a, t, μ, M', ha, ht, hf, hm, hμ⟩ := representative h (Verifier.mk key)
    (Verifier.update S.api) (by intros; rfl) key.key.tr ctx chunks hc
  refine ⟨M', μ, hm, by rw [hμ, htr], ?_⟩
  simp only [verify, PublicKey.verifier, high.signature.ml_dsa.Context.as_bytes,
    mid.mldsa.PublicKey.hasher_validated, ha, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ht, Verifier.verify, mid.mldsa.PublicKey.verify_hashed,
    utilByteArrayInst_publicKey, S.impl.pk.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, mid.mldsa.VerifyingKey.verify_hashed, he, hf, S.impl.verify]
  rfl

/-- Uniqueness of the 64-byte representative. -/
private theorem mu_eq (h : RunsSha3) (tr : Std.Array U8 64#usize) (msg : Slice U8)
    (M' : List Byte) (μ : Std.Array U8 64#usize)
    (hm : formatPure (bv ctx.val) (bv msg.val) = some M')
    (hμ : bv μ.val = messageRep (bv tr.val) M') : mid.mldsa.mu tr ctx msg = ok (.Ok μ) := by
  obtain ⟨r, hr, hyes, -⟩ := eq_ok_of_spec (mu_spec h tr ctx msg)
  obtain ⟨μ', rfl, hμ'⟩ := hyes M' hm
  have he := Std.Array.ext μ' μ ((bv_eq_iff _ _).mp (hμ'.trans hμ.symm))
  rwa [he] at hr

/-- Whenever the concatenation fits a single slice, the entire result is
one-shot signing's for the same random draw. -/
theorem sign_eq (S : Suite) (kp : S.Pair) (ctx : Slice U8) (chunks : List (Slice U8)) (h : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {p : Params} {b : Bounds} {seed : Option (List Byte)} {pk sk : List Byte}
    (hk : Valid S.api kp p b seed pk sk) (msg : Slice U8) (hm : message chunks = bv msg.val)
    (hc : ctx.length ≤ 255) :
    sign S.api kp ctx chunks = KeyPair.sign S.api kp ctx msg := by
  have hl : 128 ≤ S.sk.val := by cases S <;> decide
  obtain ⟨M', μ, hf, hμ, hs⟩ := sign_mu S.api kp ctx chunks h hent hk hc
  rw [hm] at hf
  obtain ⟨tr, ht, ht'⟩ := eq_ok_of_spec (tr_of_spec kp.pair.secret_key.to_slice (by simp [Slice.length]; omega))
  have htr : bv tr.val = skTr sk := by
    rw [ht', Std.Array.val_to_slice, ← hk.signs.1, skTr, bv, bv, List.map_take, List.map_drop]
  obtain ⟨e, he⟩ := hent
  simp only [hs, KeyPair.sign, mid.mldsa.KeyPair.sign, mid.mldsa.KeyPair.mu, he, bind_ok,
    high.signature.ml_dsa.Context.as_bytes,
    key_pair_tr _ S.gen.sk, ht, mu_eq ctx h tr msg M' μ hf (by rwa [htr]),
    core.result.Result.Insts.CoreOpsTry.branch]
  symm
  apply propagate
  rintro (_ | _) <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- For a valid context, the stream and one-shot verification agree on
every signature. -/
theorem verify_eq (S : Suite) (key : S.Public) (ctx : Slice U8) (chunks : List (Slice U8)) (sig : Slice U8)
    (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_public = ok e)
    (htr : bv key.key.tr.val = pkTr (bv key.bytes.val))
    (msg : Slice U8) (hm : message chunks = bv msg.val) (hc : ctx.length ≤ 255) :
    verify S.api key ctx chunks sig = PublicKey.verify S.api key ctx msg sig := by
  obtain ⟨M', μ, hf, hμ, hv⟩ := verify_mu S key ctx chunks sig h hent htr hc
  rw [hm] at hf
  obtain ⟨e, he⟩ := hent
  unfold PublicKey.verify
  simp only [high.signature.ml_dsa.Context.as_bytes, bind_ok]
  rw [hv, public_key_verify_eq _ S.impl.pk]
  simp only [mid.mldsa.VerifyingKey.verify, he, bind_ok, mu_eq ctx h key.key.tr msg M' μ hf (by rwa [htr]),
    core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, S.impl.verify]

end rind.x86_64.MlDsaStream
