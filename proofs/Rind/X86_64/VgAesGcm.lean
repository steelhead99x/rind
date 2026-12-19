module
public import Rind.X86_64.AesGcmAvx512
public import Rind.X86_64.AesKw
public import Rind.X86_64.VaesKey
public import Rind.X86_64.VgAesGcmModel
public import Rind.VgGcm
public import VerifiedGarbage.Spec.Gcm.Prepared
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd
open VG.Spec.Gcm (KeyRounds PreparedRepr)

namespace rind.x86_64

/-!
# verified-garbage's prepared AES-GCM on x86_64

The axioms restate the functional postconditions of the three imported
routines at the Rust call boundary. `VgKey::new` builds the initial context
from its AES-NI key (`VgCtxOf`) and calls prepare, and `seal` and `open` pass
the prepared context and its round count to VG's. The prepare axiom states
what `LazyVgKey::get` returns on a cell `VgCellFor` its key
(`Rind.X86_64.VgAesGcmModel`), which `VaesReady` carries from `AesGcm::new`:
`None` on a failed cell, the context on a made one, and on an empty one either.
A `None` sends the record to BoringSSL's kernel, the path every other record
of the AVX-512 tier takes, so a failed cell always takes that path
(`vg_failed_none`, `seal_vg_failed`, `open_vg_failed`), and a made cell takes
VG's, as before the cell could fail (`vg_made_some`).
The open contract permits disclosure of the authentication result and leaves
ciphertext intact on failure.
-/

/-- `LazyVgKey::get`, on a cell `VgCellFor` the key it is handed, returns
`None` or the `VgKey` `VgKey::new` made for that key's round keys (`VgCtxOf`:
the one the cell holds, or one `init` makes). On a failed cell
(`VgCellFailed`) it returns `None`, and on a made one (`VgCellHolds`) the
context it holds. The context's call to
`vg_aes_gcm_prepare_vpclmul_avx512` preserved the first 256 bytes and wrote
the GHASH powers as `prepareContract` specifies:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L105
(`prepareApi`'s `_vpclmul_avx512` registration,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/X86_64.lean#L321
whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Gcm/X86_64/PrepareScrub.lean#L137 ). -/
axiom vg_aes_gcm_prepare_vpclmul_avx512_spec (c : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (hc : VgCellFor c key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get c key ⦃ o =>
      (VgCellFailed c → o = none) ∧ (VgCellHolds c key → o ≠ none) ∧
      ∀ vk, o = some vk → VgCtxOf key vk ∧ PreparedRepr vk.ctx 0 ⦄

/-- `vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512` encrypts in place and
returns the tag, as `sealPreparedContract` specifies:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L264
(`sealPreparedApi`'s registration for the variants reading 48 prepared
powers,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/X86_64.lean#L121
with the `vaesVpclmulAvx512` variant,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/X86_64.lean#L29
whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/X86_64/Leaves.lean#L862 ). -/
axiom vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds vk.ctx 0 vk.rounds key) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        VG.Spec.Gcm.aesGcmEncrypt key 16 (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄

/-- `vg_aes_gcm_open_prepared_vaes_vpclmul_avx512` returns 1 and decrypts
in place on success, or returns 0 and leaves the input intact, as
`openPreparedContract` specifies. Rust returns whether the result is 1.
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Prepared.lean#L280
(`openPreparedApi`'s registration for the variants reading 48 prepared
powers,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/X86_64.lean#L127
with the `vaesVpclmulAvx512` variant,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/X86_64.lean#L29
whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/X86_64/Leaves.lean#L875 ). -/
axiom vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec
    (vk : low.x86_64.aes_gcm_vg.VgKey) (key : List (BitVec 8))
    (hk : KeyRounds vk.ctx 0 vk.rounds key) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      match VG.Spec.Gcm.openResult (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16
          (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ r.2 = inout ⦄

private theorem split_round_keys (l : List Quad32) (n : Nat) (hl : l.length = n + 1)
    (hn : 0 < n) :
    l[0]! :: (l.drop 1).take (n - 1) ++ [l[n]!] = l := by
  cases l with
  | nil => simp at hl
  | cons k ks =>
    have hks : ks.length = n := by simpa using hl
    have e : n - 1 + 1 = n := by omega
    have hi : n - 1 < ks.length := by omega
    have hlast : (k :: ks)[n]! = ks[n - 1] := by
      conv_lhs => rw [← e]
      simp [hi]
    simp only [List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero, hlast,
      List.cons_append, List.cons.injEq]
    rw [List.take_append_getElem hi, e, List.take_of_length_le hks.le]
    exact ⟨trivial, rfl⟩

/-- The Rust context takes its round count and complete schedule from the
AES-NI key, and preserves them and the hash subkey across preparation. -/
theorem vg_get_context (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hk : HwKeyIs alg kw key) (hc : VgCellFor cell key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ o => ∀ vk, o = some vk →
      vk.rounds = nr alg ∧ PreparedRepr vk.ctx 0 ∧
      VG.Spec.Aes.bytesAt vk.ctx 0 256 =
        VG.Spec.Aes.bytesAt (vgInitialContext (keyToRoundKeys alg kw) (aesEncrypt alg kw 0)) 0 256 ⦄ := by
  have hkeys : key.round_keys.1 :: key.round_keys.2.1 ++ [key.round_keys.2.2] =
      keyToRoundKeys alg kw ∧ key.round_keys.2.1.length + 1 = nr alg := by
    cases key with
    | Aes128 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 10 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
    | Aes192 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 12 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
    | Aes256 k =>
      obtain ⟨rfl, h⟩ := hk
      rw [← h]
      exact ⟨split_round_keys _ 14 (by simp) (by decide), by simp [low.x86_64.aes.HwKey.round_keys, nr]⟩
  apply WP.spec_mono (vg_aes_gcm_prepare_vpclmul_avx512_spec cell key hc)
  rintro o ⟨-, -, hsome⟩ vk rfl
  obtain ⟨⟨hr, h, he, hctx⟩, hp⟩ := hsome vk rfl
  rw [encrypt_eq key alg kw hk, ok.injEq] at he
  subst he
  rw [hkeys.1] at hctx
  exact ⟨hr.trans hkeys.2, hp, hctx⟩

private theorem take_context (m : VG.Mem) (n : Nat) (hn : n ≤ 256) :
    (VG.Spec.Aes.bytesAt m 0 256).take n = VG.Spec.Aes.bytesAt m 0 n := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, min_eq_left hn])
  intro i _ _
  simp only [VG.Spec.Aes.bytesAt, List.getElem_take, List.getElem_map, List.getElem_range]

private theorem drop_context (m : VG.Mem) :
    (VG.Spec.Aes.bytesAt m 0 256).drop 240 = VG.Spec.Aes.bytesAt m 240 16 := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt])
  intro i _ _
  simp only [VG.Spec.Aes.bytesAt, List.getElem_drop, List.getElem_map, List.getElem_range,
    zero_add, BitVec.ofNat_add, BitVec.add_comm]
  rfl

private theorem initial_schedule (ks : List Quad32) (h : Quad32) (hn : 16 * ks.length ≤ 240) :
    VG.Spec.Aes.bytesAt (vgInitialContext ks h) 0 (16 * ks.length) = leSeqQuad32ToBytes ks := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, length_leSeqQuad32ToBytes])
  intro i hi hj
  have hi' : i < 240 := by
    simp only [VG.Spec.Aes.bytesAt, List.length_map, List.length_range] at hi
    omega
  have hi64 : i < 2 ^ 64 := by omega
  simp only [VG.Spec.Aes.bytesAt, List.getElem_map, List.getElem_range, zero_add, vgInitialContext,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.not_le.mpr hi', false_and, ite_false,
    getElem!_pos (leSeqQuad32ToBytes ks) i hj]

private theorem initial_hash_key (ks : List Quad32) (h : Quad32) :
    VG.Spec.Aes.bytesAt (vgInitialContext ks h) 240 16 = leQuad32ToBytes h := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt, leQuad32ToBytes])
  intro i hi _
  have hi' : i < 16 := by simpa [VG.Spec.Aes.bytesAt] using hi
  have hi64 : 240 + i < 2 ^ 64 := by omega
  have ha : (240 + BitVec.ofNat 64 i).toNat = 240 + i := by
    change (BitVec.ofNat 64 240 + BitVec.ofNat 64 i).toNat = _
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  simp only [VG.Spec.Aes.bytesAt, leQuad32ToBytes, List.getElem_map, List.getElem_range, vgInitialContext,
    ha, show 240 ≤ 240 + i by omega, show 240 + i < 256 by omega, true_and, ite_true,
    Nat.add_sub_cancel_left, byte]

/-- A Rust-created prepared context meets VG's key contract. -/
theorem vg_get_key_rounds (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (hc : VgCellFor cell key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ o => ∀ vk, o = some vk →
      KeyRounds vk.ctx 0 vk.rounds raw ∧ PreparedRepr vk.ctx 0 ⦄ := by
  let kw := seqNat8ToSeqNat32LE raw
  let ks := keyToRoundKeys alg kw
  let hash := aesEncrypt alg kw 0
  have hr : VG.Spec.Aes.rounds (raw.length / 4) = nr alg := by
    rw [hlen]
    cases alg <;> rfl
  have hl : raw.length = 16 ∨ raw.length = 24 ∨ raw.length = 32 := by
    rw [hlen]
    cases alg <;> decide
  have hks : ks.length = nr alg + 1 := by simp [ks, keyToRoundKeys_eq]
  have hsize : 16 * ks.length ≤ 240 := by rw [hks]; cases alg <;> decide
  have hcipher : reverseBytesQuad32 (VG.Spec.Gcm.aes raw 0) = hash := by
    rw [vg.gcm_aes_eq alg raw hlen, reverseBytesQuad32_involutive, vg.rev_zero]
  apply WP.spec_mono (vg_get_context cell key alg kw hw hc)
  rintro o ho vk rfl
  obtain ⟨hrv, hprep, hctx⟩ := ho vk rfl
  change VG.Spec.Aes.bytesAt vk.ctx 0 256 = VG.Spec.Aes.bytesAt (vgInitialContext ks hash) 0 256 at hctx
  refine ⟨⟨hl, hrv.trans hr.symm, ?_, ?_⟩, hprep⟩
  · rw [hr, ← hks, ← take_context _ _ (by omega), hctx, take_context _ _ (by omega), initial_schedule _ _ hsize]
    exact (vg.expandKey_eq alg raw hlen).symm
  · rw [VG.Spec.Gcm.ctxH, VG.Spec.Gcm.blockAt, zero_add, ← drop_context, hctx, drop_context,
      initial_hash_key, vg.ofBytes_eq _ (by simp [leQuad32ToBytes]), leBytesToQuad32_leQuad32ToBytes,
      ← hcipher, reverseBytesQuad32_involutive]

/-- A computation that meets a post returns a value meeting it. -/
private theorem spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- A failed cell's `get` returns `None`, whatever key it is handed: the
allocation failed once, and the cell does not try again. -/
theorem vg_get_failed (cell : low.x86_64.aes_gcm_vg.LazyVgKey) (key : low.x86_64.aes.HwKey)
    (hf : VgCellFailed cell) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ o => o = none ⦄ :=
  WP.spec_mono (vg_aes_gcm_prepare_vpclmul_avx512_spec cell key (.inr (.inr hf))) fun _ h => h.1 hf

/-- A made cell's `get` returns the context it holds, which meets VG's key
contract for the key it was made for. -/
theorem vg_get_made (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) key) (hlen : raw.length = 4 * nk alg)
    (hm : VgCellHolds cell key) :
    low.x86_64.aes_gcm_vg.LazyVgKey.get cell key ⦃ o => ∃ vk, o = some vk ∧
      KeyRounds vk.ctx 0 vk.rounds raw ∧ PreparedRepr vk.ctx 0 ⦄ := by
  have h := WP.spec_and (vg_aes_gcm_prepare_vpclmul_avx512_spec cell key (.inr (.inl hm)))
    (vg_get_key_rounds cell key alg raw hw hlen (.inr (.inl hm)))
  refine WP.spec_mono h ?_
  rintro o ⟨⟨-, hsome, -⟩, hk⟩
  cases o with
  | none => exact absurd rfl (hsome hm)
  | some vk => exact ⟨vk, rfl, hk vk rfl⟩

/-- The prepared VG wrapper encrypts in place and returns Vale's full tag. -/
theorem vg_seal_spec (vk : low.x86_64.aes_gcm_vg.VgKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg) (hk : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply WP.spec_mono (vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout)
  intro r hr
  rw [VG.Spec.Gcm.aesGcmEncrypt, VG.Spec.Gcm.encrypt_eq,
    vg.encryptWith_eq alg raw _ _ _ hlen (by simp [bvs])] at hr
  exact hr

/-- The prepared VG wrapper returns Vale's authentication result and leaves
the ciphertext intact if the tag does not match. -/
theorem vg_open_spec (vk : low.x86_64.aes_gcm_vg.VgKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg) (hk : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  apply WP.spec_mono (vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_spec vk raw hk hp nonce aad inout tag)
  rintro r ⟨hl, ho⟩
  rw [VG.Spec.Gcm.openResult, ite_eq_left (by decide), vg.decryptWith_eq alg raw _ _ _ _ hlen (by simp)] at ho
  refine ⟨hl, ?_⟩
  dsimp only at ho ⊢
  split at ho <;> simp_all

/-- A failed cell sends every record to BoringSSL's kernel: the dispatcher's
VG lookup returns `None`, whatever the record's length. -/
theorem vg_failed_none (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.GhashTableAvx512)
    (cell : low.x86_64.aes_gcm_vg.LazyVgKey) (hcell : t.vg = some cell) (hf : VgCellFailed cell)
    (len : Usize) :
    low.x86_64.aes_gcm.vg (.Hw hk) (.Avx512 t) len ⦃ o => o = none ⦄ := by
  by_cases hl : len < low.x86_64.aes_gcm.VG_FROM
  · exact vg_avx512_none hk t len (.inr hl)
  · simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left (le_of_not_gt hl)]
    exact vg_get_failed cell hk hf

/-- On a failed cell, the Rust seal dispatcher is BoringSSL's path: the same
`tagged` a table without a VG cell runs. -/
theorem seal_vg_failed (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.GhashTableAvx512)
    (cell : low.x86_64.aes_gcm_vg.LazyVgKey) (hcell : t.vg = some cell) (hf : VgCellFailed cell)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm.seal (.Hw hk) (.Avx512 t) nonce aad inout =
      low.x86_64.aes_gcm.tagged true (.Hw hk) (.Avx512 t) nonce aad inout := by
  obtain ⟨_, hv, rfl⟩ := spec_eq_ok (vale_avx512_none true hk t aad inout)
  obtain ⟨_, hg, rfl⟩ := spec_eq_ok (vg_failed_none hk t cell hcell hf inout.len)
  unfold low.x86_64.aes_gcm.seal
  simp only [hv, hg, bind_ok]

/-- On a failed cell, the Rust open dispatcher is BoringSSL's path: `tagged`'s
tag, compared in constant time with the one received, as a table without a
VG cell runs. -/
theorem open_vg_failed (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.GhashTableAvx512)
    (cell : low.x86_64.aes_gcm_vg.LazyVgKey) (hcell : t.vg = some cell) (hf : VgCellFailed cell)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm.open (.Hw hk) (.Avx512 t) nonce aad inout tag = (do
      let (a, out) ← low.x86_64.aes_gcm.tagged false (.Hw hk) (.Avx512 t) nonce aad inout
      let s ← lift (Std.Array.to_slice a)
      let s1 ← lift (Std.Array.to_slice tag)
      let b ← low.generic.ct_equal.ct_equal s s1
      ok (b, out)) := by
  obtain ⟨_, hv, rfl⟩ := spec_eq_ok (vale_avx512_none false hk t aad inout)
  obtain ⟨_, hg, rfl⟩ := spec_eq_ok (vg_failed_none hk t cell hcell hf inout.len)
  unfold low.x86_64.aes_gcm.open
  simp only [hv, hg, bind_ok]

/-- On a made cell, the dispatcher's VG lookup returns the context the cell
holds, as before the cell could fail, and the record runs VG's routine. -/
theorem vg_made_some (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : t.vg = some cell) (hm : VgCellHolds cell hk) (len : Usize)
    (hvg : low.x86_64.aes_gcm.VG_FROM ≤ len) :
    low.x86_64.aes_gcm.vg (.Hw hk) (.Avx512 t) len ⦃ o => ∃ vk, o = some vk ∧
      KeyRounds vk.ctx 0 vk.rounds raw ∧ PreparedRepr vk.ctx 0 ⦄ := by
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left hvg]
  exact vg_get_made cell hk alg raw hw hlen hm

/-- On the VG branch, where the cell returned a context, the Rust seal
dispatcher returns Vale's ciphertext and tag. -/
theorem seal_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (vk : low.x86_64.aes_gcm_vg.VgKey)
    (hget : low.x86_64.aes_gcm_vg.LazyVgKey.get cell hk = ok (some vk))
    (hkr : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    low.x86_64.aes_gcm.seal (.Hw hk) (.Avx512 table) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.x86_64.aes_gcm.seal
  apply WP.spec_bind (vale_avx512_none true hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left hvg, hget, bind_ok]
  exact vg_seal_spec vk alg raw hlen hkr hp nonce aad inout

/-- On the VG branch, where the cell returned a context, the Rust open
dispatcher authenticates Vale's tag. -/
theorem open_vg_dispatch (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (vk : low.x86_64.aes_gcm_vg.VgKey)
    (hget : low.x86_64.aes_gcm_vg.LazyVgKey.get cell hk = ok (some vk))
    (hkr : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    low.x86_64.aes_gcm.open (.Hw hk) (.Avx512 table) nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
      let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
      if o.2 then r.1 = true ∧ bvs r.2.val = o.1 else r.1 = false ∧ r.2 = inout ⦄ := by
  unfold low.x86_64.aes_gcm.open
  apply WP.spec_bind (vale_avx512_none false hk table aad inout)
  rintro _ rfl
  simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left hvg, hget, bind_ok]
  exact vg_open_spec vk alg raw hlen hkr hp nonce aad inout tag

/-- The VG sealing branch, where the cell returned a context, preserves the
buffers on a bad length and otherwise produces AES-GCM's ciphertext and tag. -/
theorem aes_gcm_encrypt_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (vk : low.x86_64.aes_gcm_vg.VgKey)
    (hget : low.x86_64.aes_gcm_vg.LazyVgKey.get cell hk = ok (some vk))
    (hkr : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  · simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (seal_vg_dispatch hk alg raw hlen table cell hcell vk hget hkr hp nonce aad inout hvg)
    rintro ⟨tg, out⟩ ⟨hout, htag⟩
    simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair,
      Array.from_slice_self, bind_ok, lift]
    step*

/-- The VG opening branch, where the cell returned a context, refuses bad
lengths and zeroes the buffer if the tag fails authentication. -/
theorem aes_gcm_decrypt_vg (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512) (cell : low.x86_64.aes_gcm_vg.LazyVgKey)
    (hcell : table.vg = some cell) (vk : low.x86_64.aes_gcm_vg.VgKey)
    (hget : low.x86_64.aes_gcm_vg.LazyVgKey.get cell hk = ok (some vk))
    (hkr : KeyRounds vk.ctx 0 vk.rounds raw) (hp : PreparedRepr vk.ctx 0)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hvg : low.x86_64.aes_gcm.VG_FROM ≤ inout.len) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  · simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (open_vg_dispatch hk alg raw hlen table cell hcell vk hget hkr hp nonce aad inout tag hvg)
    rintro ⟨valid, out⟩ ⟨hout, htag⟩
    dsimp only at htag ⊢
    split at htag
    · rename_i ht
      obtain ⟨rfl, hp⟩ := htag
      simp only [ht, ite_true]
      simp only [low.ct.into_public, low.ct.public_slice, bind_ok]
      step*
    · rename_i ht
      obtain ⟨rfl, rfl⟩ := htag
      simp only [ht, Bool.false_eq_true, ite_false]
      simp only [low.ct.into_public, bind_ok]
      step*

/-- A cell whose `get` returned `None`, failed or refused on its first
allocation, makes the dispatcher's VG lookup return `None`. -/
theorem vg_none_of_get (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.GhashTableAvx512)
    (cell : low.x86_64.aes_gcm_vg.LazyVgKey) (hcell : t.vg = some cell)
    (hget : low.x86_64.aes_gcm_vg.LazyVgKey.get cell hk = ok none) (len : Usize) :
    low.x86_64.aes_gcm.vg (.Hw hk) (.Avx512 t) len ⦃ o => o = none ⦄ := by
  by_cases hl : len < low.x86_64.aes_gcm.VG_FROM
  · exact vg_avx512_none hk t len (.inr hl)
  · simp only [low.x86_64.aes_gcm.vg, hcell, ite_eq_left (le_of_not_gt hl), hget, WP.spec_ok]

private theorem vg_cases (table : low.x86_64.ghash.GhashTableAvx512) (inout : Slice U8) :
    (table.vg = none ∨ inout.len < low.x86_64.aes_gcm.VG_FROM) ∨
    ∃ cell, table.vg = some cell ∧ low.x86_64.aes_gcm.VG_FROM ≤ inout.len := by
  cases h : table.vg with
  | none => exact .inl (.inl rfl)
  | some cell =>
    by_cases hlen : inout.len < low.x86_64.aes_gcm.VG_FROM
    · exact .inl (.inr hlen)
    · exact .inr ⟨cell, rfl, le_of_not_gt hlen⟩

/-- AVX-512 sealing composes VG, both intrinsic paths, and the VAES wrapper
at the lengths where the Rust dispatcher selects them. A VG cell that returns
no context, failed or refused on its first allocation, takes the intrinsic
paths, as a short message does. -/
theorem aes_gcm_encrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.vaes.lowPowers)
    (hvgc : ∀ c, table.vg = some c → VgCellFor c hk)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec true hk alg (seqNat8ToSeqNat32LE raw) table inout) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  rcases vg_cases table inout with hv | ⟨cell, hcell, hv⟩
  · simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_encrypt_avx512_tagged he hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout tag
        (vg_avx512_none hk table inout.len hv) hvaes
  · obtain ⟨o, hget, ho⟩ := spec_eq_ok (vg_get_key_rounds cell hk alg raw hkey hlen (hvgc cell hcell))
    cases o with
    | none =>
      simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
        aes_gcm_encrypt_avx512_tagged he hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout tag
          (vg_none_of_get hk table cell hcell hget inout.len) hvaes
    | some vk =>
      obtain ⟨hkr, hp⟩ := ho vk rfl
      exact aes_gcm_encrypt_vg he hk alg raw hlen table cell hcell vk hget hkr hp nonce aad inout tag hv

/-- AVX-512 opening composes the same dispatcher and clears the buffer if
authentication fails on any branch. -/
theorem aes_gcm_decrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hkey : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (table : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) table.vaes.lowPowers)
    (hvgc : ∀ c, table.vg = some c → VgCellFor c hk)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec false hk alg (seqNat8ToSeqNat32LE raw) table inout) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .Avx512 table⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  rcases vg_cases table inout with hv | ⟨cell, hcell, hv⟩
  · simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_decrypt_avx512_tagged he hheld hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout tag
        (vg_avx512_none hk table inout.len hv) hvaes
  · obtain ⟨o, hget, ho⟩ := spec_eq_ok (vg_get_key_rounds cell hk alg raw hkey hlen (hvgc cell hcell))
    cases o with
    | none =>
      simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
        aes_gcm_decrypt_avx512_tagged he hheld hk alg (seqNat8ToSeqNat32LE raw) hkey table ht htc nonce aad inout
          tag (vg_none_of_get hk table cell hcell hget inout.len) hvaes
    | some vk =>
      obtain ⟨hkr, hp⟩ := ho vk rfl
      exact aes_gcm_decrypt_vg he hk alg raw hlen table cell hcell vk hget hkr hp nonce aad inout tag hv

/-- Separate-tag seal rejects invalid lengths and otherwise implements AES-GCM. -/
abbrev AesGcmSealSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8) : Prop :=
    aead.Key.seal_in_place_separate_tag (.AesGcm g) nonce aad inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        ∃ tag, r.1 = .Ok tag ∧ r.2.length = inout.length ∧
          (bvs r.2.val, bvs tag.bytes.val) =
            gcmEncrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) ⦄

/-- Lift the mid-level encryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_seal_of_encrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8)
    (hencrypt : ∀ tag, g.encrypt nonce.bytes aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
          (bvs r.2.1.val, bvs r.2.2.val) = gcmEncrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) ⦄) :
    AesGcmSealSpec g alg raw nonce aad inout := by
  unfold AesGcmSealSpec
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (hencrypt _)
  rintro ⟨r, out, tag⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (by rw [ite_eq_left (by assumption)]; exact ⟨rfl, rfl⟩)
  · obtain ⟨rfl, hl, henc⟩ := hr
    exact (WP.spec_ok _).2 (by rw [ite_eq_right (by assumption)]; exact ⟨⟨tag⟩, rfl, hl, henc⟩)

/-- Separate-tag open implements AES-GCM and clears the buffer on authentication failure. -/
abbrev AesGcmOpenSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) : Prop :=
    aead.Key.open_in_place_separate_tag (.AesGcm g) nonce aad tag inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) (bvs tag.bytes.val)
        if o.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄

/-- Lift the mid-level decryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_open_of_decrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8)
    (hdecrypt : g.decrypt nonce.bytes aad inout tag.bytes ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.bytes.val) (bvs inout.val) (bvs aad.val) (bvs tag.bytes.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄) :
    AesGcmOpenSpec g alg raw nonce aad tag inout := by
  unfold AesGcmOpenSpec
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.open]
  apply WP.spec_bind hdecrypt
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (by simp_all)
  · split at hr <;> obtain ⟨rfl, hout⟩ := hr <;>
      exact (WP.spec_ok _).2 (by simp_all)

end rind.x86_64
