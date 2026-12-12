module
public import Rind.Aarch64.AesKey
public import Rind.VgGcm
public import VerifiedGarbage.Spec.Gcm.Powers8
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-192-GCM on pyca/verified-garbage's routines, on aarch64 cores without SHA-3

A core with the crypto extension but without the SHA-3 instructions has no
eight-way kernel for AES-192, so `low::aarch64::aes_gcm`'s `seal` and `open`
run pyca/verified-garbage's (VG's) `vg_aes_gcm_seal_with_powers_aes` and
`vg_aes_gcm_open_with_powers_aes` on an AES-192 key's messages past the
one-pass short path's blocks. `low::aarch64::aes_gcm_vg` holds the key
context they read, and the powers `vg_aes_gcm_store_powers_aes` writes, in
one cell the key's first such message fills.

The three axioms restate VG's contracts, `Spec/Gcm/Powers8.lean`, over VG's
own spec. `Rind.VgGcm` proves that spec is `Rind.Vale`'s AES-GCM for an
AES-192 key, a 96-bit IV, and a 16-byte tag, so the theorems here state the
routines in the vocabulary `Rind.Vale` states AES-GCM in. `VgKey::new`, inline
assembly and a transmute Aeneas cannot translate, is modelled by hand
(`VgCtxOf`, quoting the Rust), so that its key context is VG's `KeyRepr` for
the key is proven here from rind's round keys, which `HwKeyIs` says are
FIPS 197's, rather than assumed.

A filled cell's `get` returns the context it holds without reading its key
argument, so the get axiom asks that the cell be `VgCellFor` that key: empty,
or holding the context `VgKey::new` made for that key. `Rind.Aarch64.AesGcmAead` carries the
invariant from `AesGcm::new`, where the table's cell is made beside its key,
through `AesGcm`'s clone to every `seal` and `open`, taking that
`LazyVgKey::new` makes an empty cell (`RunsAesGcm`) and that its `clone`
keeps either state as hypotheses, as the Rust they quote is opaque to
Aeneas. `get` takes `&self`, so the Lean model cannot see it fill the cell;
the invariant still holds after it, as what it stores is the context of the
key the invariant names. An empty cell is `VgCellFor` every key, and only
`GcmReady`, which names one key, pairs it with one.

Each axiom states only what its wrapper returns, not VG's wipe of its stack
scratch, its memory safety, or that it runs in constant time
(`Rind.Aarch64.VgAesGcmCt` restates the last). VG's contracts set no bound on
the lengths: the AEAD API refuses a message past GCM's limits before it
reaches these.
-/

namespace rind.aarch64

/-- The bytes of a `VgKey` as memory from its base, as `#[repr(C)]` lays it
out: `ctx`, VG's 256-byte key context, at byte 0, and `powers`, the 128 bytes
`vg_aes_gcm_store_powers_aes` writes, at byte 256:

```rust
#[derive(Clone)]
#[repr(C, align(64))]
pub(crate) struct VgKey {
    ctx: [u64; 32],
    powers: [u64; 16],
    token: HaveCryptoExt,
}

```
-/
opaque vgMem (vk : low.aarch64.aes_gcm_vg.VgKey) : VG.Mem

/-- The key context `VgKey::new` writes for `key`: its 13 round keys' bytes
from byte 0, `words_of` storing each vector's lanes in order, zeros, and the
zero block's encryption at bytes 240 to 255, little endian as
`u128::from_le_bytes` reads it and the two words store it:

```rust
    fn new(key: &AesKey192, token: HaveCryptoExt) -> Self {
        // VG's key context of `vg_aes_gcm_init` (`VG.Spec.Gcm.KeyRepr`): the
        // FIPS 197 key schedule, which rind's round keys are, from byte 0,
        // and the hash subkey H, the zero block's encryption, at bytes 240 to
        // 255. Round keys 0 to 12 are bytes 0 to 207.
        let mut ctx = [0u64; 32];
        for (words, rk) in ctx.as_chunks_mut::<2>().0.iter_mut().zip(key.round_keys()) {
            *words = words_of(*rk);
        }
        let h = u128::from_le_bytes(key.encrypt_block(&[0; 16]));
        ctx[30] = h as u64;
        ctx[31] = (h >> 64) as u64;
        let mut powers = [0u64; 16];
        // SAFETY: `ctx` is 256 readable bytes, a key context of
        // `vg_aes_gcm_init`, and `powers` 128 writable bytes, which overlap
        // nothing on the stack; the token proves the CPU has AES.
        unsafe { asm_call!(unsafe extern "C" vg_aes_gcm_store_powers_aes(&ctx, &mut powers)) };
        Self { ctx, powers, token }
    }

fn words_of(round_key: uint8x16_t) -> [u64; 2] {
    // SAFETY: every bit pattern of a `uint8x16_t` is two valid words, and
    // both are little endian.
    unsafe { core::mem::transmute(round_key) }
}

```
-/
def VgCtxOf (k : low.aarch64.aes.AesKey192) (ctx : List VG.Byte) : Prop :=
  ∃ h, low.aarch64.aes.AesKey192.encrypt_block k (Std.Array.repeat 16#usize 0#u8) = ok h ∧
    ctx = leSeqQuad32ToBytes k.round_keys.val ++ List.replicate 32 0 ++ bvs h.val

/-- What VG's `*_with_powers_aes` routines need of a `VgKey` for the AES key
bytes `key`: its context is that key's for AES-192's 12 rounds
(`KeyRounds`, which only a 24-byte key meets), the key their contracts'
posts quantify over, and its powers are those of the context's hash subkey
(`Powers8Repr`), the rest of their preconditions. -/
def vgKeyRepr (vk : low.aarch64.aes_gcm_vg.VgKey) (key : List (BitVec 8)) : Prop :=
  VG.Spec.Gcm.KeyRounds (vgMem vk) 0 12 key ∧
    VG.Spec.Gcm.Powers8Repr (vgMem vk) 256 (VG.Spec.Gcm.ctxH (vgMem vk) 0)

/-- The cell holds no context, as `LazyVgKey::new` leaves it:

```rust
    pub(crate) fn new(token: HaveCryptoExt) -> Self {
        Self {
            ctx: AtomicPtr::new(ptr::null_mut()),
            token,
        }
    }

```
-/
opaque VgCellEmpty (c : low.aarch64.aes_gcm_vg.LazyVgKey) : Prop

/-- The cell holds a copy of the `VgKey` `VgKey::new` made for an AES-192 key
whose round keys are FIPS 197's for the key bytes `key`, as `LazyVgKey::init`
stores and `LazyVgKey`'s clone copies. -/
opaque VgCellHolds (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop

/-- The cell's invariant for the key bytes `key` it belongs to: empty, or
holding that key's context, so `get` with that key returns that key's context. -/
def VgCellFor (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop :=
  VgCellEmpty c ∨ VgCellHolds c key

/-- `LazyVgKey::get`, on a cell `VgCellFor` the key whose round keys it is
handed, returns a `VgKey` whose context `VgKey::new` made for those round keys
(`VgCtxOf`: the one the cell holds, made for a key with the same round keys,
or one `init` makes), and whose powers `vg_aes_gcm_store_powers_aes`'s
`storePowersContract` then wrote, VG's `Powers8Repr` of the context's hash
subkey:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L149
(the `_aes` registration of `storePowersApi`, whose `Spec.Gcm.storePowersContract`
is https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L76). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1930. -/
axiom vg_aes_gcm_store_powers_aes_spec (c : low.aarch64.aes_gcm_vg.LazyVgKey)
    (k : low.aarch64.aes.AesKey192) (kw : List (BitVec 32))
    (hk : HwKeyIs .AES_192 kw (.Aes192 k)) (hc : VgCellFor c (seqNat32ToSeqNat8LE kw)) :
    low.aarch64.aes_gcm_vg.LazyVgKey.get c k ⦃ vk =>
      VgCtxOf k (VG.Spec.Aes.bytesAt (vgMem vk) 0 256) ∧
        VG.Spec.Gcm.Powers8Repr (vgMem vk) 256 (VG.Spec.Gcm.ctxH (vgMem vk) 0) ⦄

/-- `vg_aes_gcm_seal_with_powers_aes`'s `sealWithPowersContract`, whose
ciphertext the wrapper leaves in `inout` and whose tag it returns:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L112
(`sealApi`'s `sealPost`, which `sealWithPowersPost` restates, registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L106
with the `aes` variant, whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1862 ). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12. -/
axiom vg_aes_gcm_seal_with_powers_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) :
    low.aarch64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
        VG.Spec.Gcm.aesGcmEncrypt key 16 (bvs nonce.val) (bvs inout.val) (bvs aad.val) =
          (bvs r.2.val, bvs r.1.val) ⦄

/-- `vg_aes_gcm_open_with_powers_aes`'s `openWithPowersContract`, whose 1 the
wrapper returns as `true`, leaving the plaintext in `inout`, and whose 0 as
`false`, leaving the ciphertext (`openPost`, which `openWithPowersPost`
restates; `openWithPowersLeak` lets it reveal which):
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Gcm/Powers8.lean#L150
(registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L110
with the `aes` variant, whose emitted code is proven by
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1872 ). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12. -/
axiom vg_aes_gcm_open_with_powers_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.aarch64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
        match VG.Spec.Gcm.openResult (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16 (bvs nonce.val)
            (bvs inout.val) (bvs aad.val) (bvs tag.val) with
        | some pt => r.1 = true ∧ bvs r.2.val = pt
        | none => r.1 = false ∧ r.2 = inout ⦄

/-! ## The key context from the round keys -/

theorem bytesAt_take (m : VG.Mem) (n k : Nat) (hk : k ≤ n) :
    (VG.Spec.Aes.bytesAt m 0 n).take k = VG.Spec.Aes.bytesAt m 0 k := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt]; omega)
  intro i h1 _
  simp [VG.Spec.Aes.bytesAt]

theorem bytesAt_drop (m : VG.Mem) (k n : Nat) :
    (VG.Spec.Aes.bytesAt m 0 (k + n)).drop k = VG.Spec.Aes.bytesAt m (0 + BitVec.ofNat 64 k) n := by
  apply List.ext_getElem (by simp [VG.Spec.Aes.bytesAt])
  intro i h1 _
  simp only [VG.Spec.Aes.bytesAt, List.getElem_drop, List.getElem_map, List.getElem_range]
  congr 1
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- The context `VgKey::new` makes from FIPS 197's round keys of an AES-192
key, with the powers of its hash subkey, is what VG's routines need for the
key's first six words. -/
theorem vgKeyRepr_of (vk : low.aarch64.aes_gcm_vg.VgKey) (k : low.aarch64.aes.AesKey192)
    (kw : List (BitVec 32)) (hk : HwKeyIs .AES_192 kw (.Aes192 k))
    (hctx : VgCtxOf k (VG.Spec.Aes.bytesAt (vgMem vk) 0 256))
    (hp : VG.Spec.Gcm.Powers8Repr (vgMem vk) 256 (VG.Spec.Gcm.ctxH (vgMem vk) 0)) :
    vgKeyRepr vk (vg.key192 kw) := by
  obtain ⟨-, hrk⟩ := hk
  obtain ⟨h, hh, hc⟩ := hctx
  rw [low.aarch64.aes.AesKey192.encrypt_block, aes_block_eq (N := 13#usize) .AES_192 rfl, ok.injEq] at hh
  have hl : (leSeqQuad32ToBytes k.round_keys.val).length = 208 := by
    rw [length_leSeqQuad32ToBytes, k.round_keys.property]; rfl
  refine ⟨⟨Or.inr (Or.inl (vg.length_key192 kw)), by rw [vg.length_key192]; rfl, ?_, ?_⟩, hp⟩
  · rw [vg.length_key192, show VG.Spec.Aes.rounds (24 / 4) = 12 from rfl, ← bytesAt_take _ 256 _ (by omega),
      hc, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      vg.expandKey_eq .AES_192 _ (vg.length_key192 kw), vg.keyToRoundKeys_key192, hrk]
  · have hd := bytesAt_drop (vgMem vk) 240 16
    rw [hc, List.drop_append_of_le_length (by simp [hl]), List.drop_eq_nil_of_le (by simp [hl]),
      List.nil_append] at hd
    rw [VG.Spec.Gcm.ctxH, VG.Spec.Gcm.blockAt, show (0 : VG.Addr) + 240 = 0 + BitVec.ofNat 64 240 from rfl,
      ← hd, ← hh, vg.ofBytes_eq _ (by simp [bvs, storeBytes, leQuad32ToBytes])]
    have hs : leBytesToQuad32 (bvs (storeBytes (evalCipher .AES_192 (loadBytes (Std.Array.repeat 16#usize 0#u8).val)
        k.round_keys.val)).val) = evalCipher .AES_192 (loadBytes (Std.Array.repeat 16#usize 0#u8).val)
        k.round_keys.val := by
      have hsb : ∀ v, bvs (storeBytes v).val = leQuad32ToBytes v := fun v => by
        simp [bvs, storeBytes, List.map_map]
      rw [hsb, leBytesToQuad32_leQuad32ToBytes]
    rw [hs, vg.gcm_aes_eq .AES_192 _ (vg.length_key192 kw), vg.rev_zero, aesEncrypt, vg.keyToRoundKeys_key192, hrk]
    rfl

/-- `LazyVgKey::get`, on a cell `VgCellFor` its key, returns a `VgKey` that is
what VG's routines need for that key's first six words. -/
theorem vg_key_spec (c : low.aarch64.aes_gcm_vg.LazyVgKey) (k : low.aarch64.aes.AesKey192)
    (kw : List (BitVec 32)) (hk : HwKeyIs .AES_192 kw (.Aes192 k)) (hc : VgCellFor c (seqNat32ToSeqNat8LE kw)) :
    low.aarch64.aes_gcm_vg.LazyVgKey.get c k ⦃ vk => vgKeyRepr vk (vg.key192 kw) ⦄ :=
  WP.spec_mono (vg_aes_gcm_store_powers_aes_spec c k kw hk hc) fun vk ⟨hctx, hp⟩ =>
    vgKeyRepr_of vk k kw hk hctx hp

/-! ## From VG's spec to Vale's -/

/-- The key bytes `KeyRounds` holds of for 12 rounds are 24. -/
theorem length_of_repr {vk : low.aarch64.aes_gcm_vg.VgKey} {key : List (BitVec 8)} (hr : vgKeyRepr vk key) :
    key.length = 24 := by
  obtain ⟨⟨hl, hr12, -⟩, -⟩ := hr
  simp only [VG.Spec.Aes.rounds] at hr12
  omega

/-- VG's seal on a `VgKey` for the key's first six words leaves Vale's
`gcm_encrypt_LE` ciphertext in place and returns its tag. -/
theorem vg_seal_spec (vk : low.aarch64.aes_gcm_vg.VgKey) (kw : List (BitVec 32))
    (hr : vgKeyRepr vk (vg.key192 kw)) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.aarch64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
        (bvs r.2.val, bvs r.1.val) =
          gcmEncrypt .AES_192 (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply WP.spec_mono (vg_aes_gcm_seal_with_powers_aes_spec vk _ hr nonce aad inout)
  rintro r ⟨hl, he⟩
  refine ⟨hl, ?_⟩
  rw [← he, VG.Spec.Gcm.aesGcmEncrypt, VG.Spec.Gcm.encrypt_eq,
    vg.encryptWith_eq .AES_192 _ _ _ _ (length_of_repr hr) (by simp [bvs]), vg.gcmEncrypt_key192]

/-- VG's open on a `VgKey` for the key's first six words returns whether
Vale's `gcm_decrypt_LE` tag matches, leaving its plaintext in place if it
does and the ciphertext if not. -/
theorem vg_open_spec (vk : low.aarch64.aes_gcm_vg.VgKey) (kw : List (BitVec 32))
    (hr : vgKeyRepr vk (vg.key192 kw)) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) :
    low.aarch64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
        let out := gcmDecrypt .AES_192 (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = true ∧ bvs r.2.val = out.1
        else r.1 = false ∧ r.2 = inout ⦄ := by
  apply WP.spec_mono (vg_aes_gcm_open_with_powers_aes_spec vk _ hr nonce aad inout tag)
  rintro r ⟨hl, he⟩
  refine ⟨hl, ?_⟩
  rw [VG.Spec.Gcm.openResult, ite_eq_left (by decide),
    vg.decryptWith_eq .AES_192 _ _ _ _ _ (length_of_repr hr) (by simp [bvs]), vg.gcmDecrypt_key192] at he
  dsimp only
  split at he <;> rename_i hv
  · split at hv
    · rename_i ho; cases hv; simpa [ho] using he
    · cases hv
  · split at hv
    · cases hv
    · rename_i ho; simpa [ho] using he

end rind.aarch64
