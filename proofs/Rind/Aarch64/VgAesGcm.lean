module
public import Rind.Aarch64.Generated.VgAesGcm
public import Rind.Aarch64.AesKey
public import Rind.VgGcm
public import VerifiedGarbage.Spec.Gcm.Contiguous
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-192-GCM on pyca/verified-garbage's routines, on aarch64 cores without SHA-3

A core with the crypto extension but without the SHA-3 instructions has no
eight-way kernel for AES-192, so `low::aarch64::aes_gcm`'s `seal` and `open`
run pyca/verified-garbage's (VG's) `vg_aes_gcm_seal_contiguous_prepared_aes` and
`vg_aes_gcm_open_prepared_aes` on an AES-192 key's messages past the
one-pass short path's blocks. `low::aarch64::aes_gcm_vg` holds the key
context they read, and the powers `vg_aes_gcm_prepare_aes` writes, in
one cell the key's first such message fills.

The three generated bindings use VG's contracts, `Spec/Gcm/Prepared.lean` and `Contiguous.lean`, over VG's
own spec. `Rind.VgGcm` proves that spec is `Rind.Vale`'s AES-GCM for an
AES-192 key, a 96-bit IV, and a 16-byte tag, so the theorems here state the
routines in the vocabulary `Rind.Vale` states AES-GCM in. `VgKey::new`, whose assembly call
Aeneas cannot translate, is modelled by hand
(`VgCtxOf`, quoting the Rust), so that its key context is VG's `KeyRepr` for
the key is proven here from rind's round keys, which `HwKeyIs` says are
FIPS 197's, rather than assumed.

A filled cell's `get` returns the context it holds without reading its key
argument, so the get theorem asks that the cell be `VgCellFor` that key: empty,
or holding the context `VgKey::new` made for that key. `Rind.Aarch64.AesGcmAead` carries the
invariant from `AesGcm::new`, where the table's cell is made beside its key,
through `AesGcm`'s clone to every `seal` and `open`. The model of
`LazyVgKey::new` makes an empty cell. Preserving the invariant on clone
remains a hypothesis. `get` takes `&self`, so the Lean model cannot see it fill the cell;
the invariant still holds after it, as what it stores is the context of the
key the invariant names. An empty cell is `VgCellFor` every key, and only
`GcmReady`, which names one key, pairs it with one.

Each theorem states only what its wrapper returns, not VG's wipe of its stack
scratch, its memory safety, or that it runs in constant time
(`Rind.Aarch64.VgAesGcmCt` proves the last from the checked registrations). VG's contracts set no bound on
the lengths: the AEAD API refuses a message past GCM's limits before it
reaches these.
-/

namespace rind.aarch64
open rind.aarch64.aes

/- The bytes of a `VgKey` as memory from its base, as `#[repr(C)]` lays it
out: 256 bytes of key context, 128 bytes of powers and an eight-byte count:

```rust
#[derive(Clone)]
#[repr(C, align(64))]
pub(crate) struct VgKey {
    ctx: [u64; 49],
    token: HaveCryptoExt,
}

```
-/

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
        let mut ctx = [0u64; 49];
        for (words, rk) in ctx.as_chunks_mut::<2>().0.iter_mut().zip(key.round_keys()) {
            *words = words_of(*rk);
        }
        let h = u128::from_le_bytes(key.encrypt_block(&[0; 16]));
        ctx[30] = h as u64;
        ctx[31] = (h >> 64) as u64;
        // SAFETY: `ctx` is 392 writable bytes with the key schedule and H
        // in its first 256 bytes. The token proves the CPU has AES.
        unsafe { asm_call!(unsafe extern "C" vg_aes_gcm_prepare_aes(&mut ctx)) };
        Self { ctx, token }
    }

fn words_of(round_key: [u8; 16]) -> [u64; 2] {
    // The assembly context stores each round key as two little-endian words.
    let mut lo = [0; 8];
    let mut hi = [0; 8];
    lo.copy_from_slice(&round_key[..8]);
    hi.copy_from_slice(&round_key[8..]);
    [u64::from_le_bytes(lo), u64::from_le_bytes(hi)]
}

```
-/
def VgCtxOf (k : low.aarch64.aes.AesKey192) (ctx : List VG.Byte) : Prop :=
  ∃ h, low.aarch64.aes.AesKey192.encrypt_block k (Std.Array.repeat 16#usize 0#u8) = ok h ∧
    ctx = (k.round_keys.val.map (fun rk => rk.val.map (·.bv))).flatten ++ List.replicate 32 0 ++ bvs h.val

/-- What VG's `*_prepared_aes` routines need of a `VgKey` for the AES key
bytes `key`: its context is that key's for AES-192's 12 rounds
(`KeyRounds`, which only a 24-byte key meets), the key their contracts'
posts quantify over, and its powers are those of the context's hash subkey
(`PreparedRepr` with the fixed count eight), the rest of their preconditions. -/
def vgKeyRepr (vk : low.aarch64.aes_gcm_vg.VgKey) (key : List (BitVec 8)) : Prop :=
  VG.Spec.Gcm.KeyRounds (vgMem vk) 0 12 key ∧
    VG.Spec.Gcm.PreparedRepr (vgMem vk) 0 .narrow

/-- The cell holds no context, as `LazyVgKey::new` leaves it. -/
def VgCellEmpty (c : low.aarch64.aes_gcm_vg.LazyVgKey) : Prop := c.ctx = none

/-- The cell holds a copy of the `VgKey` `VgKey::new` made for an AES-192 key
whose round keys are FIPS 197's for the key bytes `key`, as `LazyVgKey::init`
stores and `LazyVgKey`'s clone copies. -/
def VgCellHolds (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop :=
  ∃ vk, c.ctx = some vk ∧ ∀ k kw, HwKeyIs .AES_192 kw (.Aes192 k) →
    key = seqNat32ToSeqNat8LE kw → low.aarch64.aes_gcm_vg.VgKey.make k = ok vk

/-- The cell's invariant for the key bytes `key` it belongs to: empty, or
holding that key's context, so `get` with that key returns that key's context. -/
def VgCellFor (c : low.aarch64.aes_gcm_vg.LazyVgKey) (key : List (BitVec 8)) : Prop :=
  VgCellEmpty c ∨ VgCellHolds c key

private theorem roundKeyBytes (ks : List (Std.Array U8 16#usize)) :
    (ks.map (fun k => k.val.map (·.bv))).flatten =
      leSeqQuad32ToBytes (ks.map fun k => loadBytes k.val) := by
  simp only [leSeqQuad32ToBytes, List.flatMap_def, List.map_map, Function.comp_def, loadBytes]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k _
  exact (leQuad32ToBytes_leBytesToQuad32' _ (by simp)).symm

theorem vg_aes_gcm_prepare_aes_spec (c : low.aarch64.aes_gcm_vg.LazyVgKey)
    (k : low.aarch64.aes.AesKey192) (kw : List (BitVec 32))
    (hk : HwKeyIs .AES_192 kw (.Aes192 k)) (hc : VgCellFor c (seqNat32ToSeqNat8LE kw)) :
    low.aarch64.aes_gcm_vg.LazyVgKey.get c k ⦃ vk =>
      VgCtxOf k (VG.Spec.Aes.bytesAt (vgMem vk) 0 256) ∧
        VG.Spec.Gcm.PreparedRepr (vgMem vk) 0 .narrow ⦄ := by
  have get : low.aarch64.aes_gcm_vg.LazyVgKey.get c k = low.aarch64.aes_gcm_vg.VgKey.make k := by
    unfold low.aarch64.aes_gcm_vg.LazyVgKey.get
    rcases hc with hempty | ⟨vk, hit, made⟩
    · unfold VgCellEmpty at hempty
      rw [hempty]
    · rw [hit, made k kw hk rfl]
  rw [get]
  unfold low.aarch64.aes_gcm_vg.VgKey.make
  have roundtrip (b : Std.Array U8 16#usize) : storeBytes (loadBytes b.val) = b :=
    bytesOf_loadBytes b
  simp only [List.map_map, Function.comp_def, roundtrip]
  apply WP.spec_mono (vg_aes_gcm_prepare_aes_ffi _ (by
    simp only [roundKeyBytes, List.length_append, length_leSeqQuad32ToBytes, Std.Array.property, List.length_replicate,
      List.length_map]
    rfl))
  rintro vk ⟨m, hctx, post⟩
  refine ⟨⟨_, ?_, post.1.trans hctx⟩, post.2.1⟩
  rw [low.aarch64.aes.AesKey192.encrypt_block, aes192_block_eq]
  rfl

theorem vg_aes_gcm_seal_contiguous_prepared_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) :
    low.aarch64.aes_gcm_vg.VgKey.seal vk nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
        VG.Spec.Gcm.aesGcmEncrypt key 16 (bvs nonce.val) (bvs inout.val) (bvs aad.val) =
          (bvs r.2.val, bvs r.1.val) ⦄ := by
  obtain ⟨hk, hp⟩ := hr
  apply WP.spec_mono (vg_aes_gcm_seal_contiguous_prepared_aes_ffi vk nonce aad inout (by
    intro rounds iv a an d n t he
    refine ⟨?_, hp⟩
    change rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14
    rw [he]
    decide))
  rintro r ⟨hl, iv, a, d, t, m, m', rounds, an, n, he, _, _, hs, hh, hi, ha, hd, ho, ht, post⟩
  have hround := he.trans hk.2.1
  have hkey : VG.Spec.Gcm.KeyRounds m 0 rounds.toNat key := by
    rw [hround] at hs
    exact ⟨hk.1, hround, hs.trans hk.2.2.1, hh.trans hk.2.2.2⟩
  have h := post key hkey
  rw [show (12 : BitVec 64).toNat = 12 from rfl, hi, ha, hd, ho, ht] at h
  exact ⟨hl, h⟩

theorem vg_aes_gcm_open_prepared_aes_spec (vk : low.aarch64.aes_gcm_vg.VgKey)
    (key : List (BitVec 8)) (hr : vgKeyRepr vk key) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.aarch64.aes_gcm_vg.VgKey.open vk nonce aad inout tag ⦃ r =>
      r.2.length = inout.length ∧
        match VG.Spec.Gcm.openResult (VG.Spec.Gcm.aes key) (VG.Spec.Gcm.aes key 0) 16 (bvs nonce.val)
            (bvs inout.val) (bvs aad.val) (bvs tag.val) with
        | some pt => r.1 = true ∧ bvs r.2.val = pt
        | none => r.1 = false ∧ r.2 = inout ⦄ := by
  obtain ⟨hk, hp⟩ := hr
  apply WP.spec_mono (vg_aes_gcm_open_prepared_aes_ffi vk nonce aad inout tag (by
    intro rounds iv a an d n t he
    refine ⟨?_, hp⟩
    change rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14
    rw [he]
    decide))
  rintro r ⟨hl, iv, a, d, t, m, m', rounds, an, n, v, he, _, _, hs, hh, hi, ha, hd, ho, ht, hv, post⟩
  have hround := he.trans hk.2.1
  have hkey : VG.Spec.Gcm.KeyRounds m 0 rounds.toNat key := by
    rw [hround] at hs
    exact ⟨hk.1, hround, hs.trans hk.2.2.1, hh.trans hk.2.2.2⟩
  have h := post key hkey
  rw [show (12 : BitVec 64).toNat = 12 from rfl, hi, ha, hd, ho, show (16 : BitVec 64).toNat = 16 from rfl, ht] at h
  refine ⟨hl, ?_⟩
  unfold bvs
  split at h <;> rename_i heq <;> rw [heq, hv, h.1]
  · exact ⟨rfl, h.2⟩
  · refine ⟨rfl, Slice.ext _ _ ?_⟩
    have inj : Function.Injective (fun x : U8 => x.bv) := by
      intro x y e
      cases x; cases y; simpa using e
    exact List.map_injective_iff.2 inj h.2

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
    (hp : VG.Spec.Gcm.PreparedRepr (vgMem vk) 0 .narrow) :
    vgKeyRepr vk (vg.key192 kw) := by
  obtain ⟨-, hrk⟩ := hk
  obtain ⟨h, hh, hc⟩ := hctx
  rw [low.aarch64.aes.AesKey192.encrypt_block, aes192_block_eq, ok.injEq, aesFfi.keyList] at hh
  rw [roundKeyBytes] at hc
  have hl : (leSeqQuad32ToBytes (k.round_keys.val.map (fun rk => loadBytes rk.val))).length = 208 := by
    rw [length_leSeqQuad32ToBytes]
    simp [k.round_keys.property]
  refine ⟨⟨Or.inr (Or.inl (vg.length_key192 kw)), by rw [vg.length_key192]; rfl, ?_, ?_⟩, hp⟩
  · rw [vg.length_key192, show VG.Spec.Aes.rounds (24 / 4) = 12 from rfl, ← bytesAt_take _ 256 _ (by omega),
      hc, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      vg.expandKey_eq .AES_192 _ (vg.length_key192 kw), vg.keyToRoundKeys_key192, hrk]
    simp [Function.comp_def]
  · have hd := bytesAt_drop (vgMem vk) 240 16
    rw [hc, List.drop_append_of_le_length (by simp [hl]), List.drop_eq_nil_of_le (by simp [hl]),
      List.nil_append] at hd
    have hs (v : BitVec 128) : leBytesToQuad32 (bvs (storeBytes v).val) = v := load_store v
    have hz : loadBytes (Std.Array.repeat 16#usize 0#u8).val = 0 := by decide
    rw [VG.Spec.Gcm.ctxH, VG.Spec.Gcm.blockAt, show (0 : VG.Addr) + 240 = 0 + BitVec.ofNat 64 240 from rfl,
      ← hd, ← hh, vg.ofBytes_eq _ (by simp [bvs, storeBytes, leQuad32ToBytes]), hs, hz,
      vg.gcm_aes_eq .AES_192 _ (vg.length_key192 kw), vg.rev_zero, aesEncrypt,
      vg.keyToRoundKeys_key192, hrk]
    simp [Function.comp_def]

/-- `LazyVgKey::get`, on a cell `VgCellFor` its key, returns a `VgKey` that is
what VG's routines need for that key's first six words. -/
theorem vg_key_spec (c : low.aarch64.aes_gcm_vg.LazyVgKey) (k : low.aarch64.aes.AesKey192)
    (kw : List (BitVec 32)) (hk : HwKeyIs .AES_192 kw (.Aes192 k)) (hc : VgCellFor c (seqNat32ToSeqNat8LE kw)) :
    low.aarch64.aes_gcm_vg.LazyVgKey.get c k ⦃ vk => vgKeyRepr vk (vg.key192 kw) ⦄ :=
  WP.spec_mono (vg_aes_gcm_prepare_aes_spec c k kw hk hc) fun vk ⟨hctx, hp⟩ =>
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
  apply WP.spec_mono (vg_aes_gcm_seal_contiguous_prepared_aes_spec vk _ hr nonce aad inout)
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
  apply WP.spec_mono (vg_aes_gcm_open_prepared_aes_spec vk _ hr nonce aad inout tag)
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

/- Cache lookup and the two callers that use the powers.

```rust
    pub(crate) fn get(&self, key: &AesKey192) -> &VgKey {
        let ctx = self.ctx.load(Ordering::Acquire);
        if !ctx.is_null() {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // freed only by `wipe`, which takes `&mut self`.
            return unsafe { &*ctx };
        }
        self.init(key)
    }

    fn init(&self, key: &AesKey192) -> &VgKey {
        let new = Box::into_raw(Box::new(VgKey::new(key, self.token)));
        // Two threads may race to make it: the first one stored wins, and
        // the other wipes and frees its own.
        match self
            .ctx
            .compare_exchange(ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire)
        {
            // SAFETY: `new` is now this cell's, as above.
            Ok(_) => unsafe { &*new },
            Err(won) => {
                // SAFETY: `new` came from `Box::into_raw` and was never
                // shared; `won` is this cell's, as above.
                unsafe {
                    free(new);
                    &*won
                }
            }
        }
    }

const ROUNDS: usize = 12;

    pub(crate) fn seal(&self, nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
        let mut tag = [0u8; 16];
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: `new` prepared `self.ctx` for ROUNDS rounds. Source and
        // destination are identical. The writable regions are disjoint from
        // each other and the inputs. All regions are valid Rust objects of
        // the given lengths, disjoint from the callee's stack. The token
        // proves the CPU has AES.
        unsafe {
            asm_call!(unsafe extern "C" vg_aes_gcm_seal_contiguous_prepared_aes(
                &self.ctx,
                ROUNDS,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
                data,
                data,
                len,
                &mut tag,
            ))
        };
        tag
    }

    pub(crate) fn open(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        inout: &mut [u8],
        tag: &[u8; 16],
    ) -> bool {
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: as in `seal`, with `tag` 16 readable bytes.
        let valid = unsafe {
            asm_call!(unsafe extern "C" vg_aes_gcm_open_prepared_aes(
                &self.ctx,
                ROUNDS,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
                data,
                len,
                tag.as_ptr(),
                tag.len(),
            ))
        };
        valid == 1
    }

```
-/

end rind.aarch64
