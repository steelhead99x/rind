module
public import Rind.X86_64.AesGcmModel
public import VerifiedGarbage.Spec.Aes
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale

/-!
# Rust's verified-garbage context on x86_64

On Zen 5, `GhashTableAvx512::new` gives each key a `LazyVgKey`, a cell that
the key's first long message fills with the context `VgKey::new` makes and
later messages reuse. The context is only a speedup, so the cell allocates it
fallibly: if the allocator refuses, the cell stores a `FAILED` marker instead,
and that key's long messages take BoringSSL's kernel from then on without
trying again. So a cell is in one of three states: empty, made, or failed. A
filled cell's `get` returns the context it holds, or `None` for a failed
one, without reading its key argument, so `get` is opaque (`FunsExternal`)
and `Rind.X86_64.VgAesGcm`'s prepare axiom states what it returns only on a
cell `VgCellFor` its key: empty, holding the context `VgKey::new` made for
that key (`VgCtxOf`, quoting the Rust), or failed. On an empty cell `get`
returns a context for the key or `None`, on a made one that context, and on a
failed one `None`. `Rind.X86_64.AesGcmVaes` carries the invariant from
`AesGcm::new`, where the table's cell is made beside its key, taking that
`LazyVgKey::with` makes an empty cell (`RunsVaesAesGcm`) as a hypothesis, as
the Rust it quotes is opaque to Aeneas. `get` takes `&self`, so the Lean model
cannot see it fill the cell; the invariant still holds after it, as what it
stores is the context of the key the invariant names or the marker.
-/

namespace rind.x86_64

/-- The cell holds no context, as `LazyVgKey::with` leaves it:

```rust
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveAvx512ForVgAesGcm,
}

    pub(crate) fn with(token: HaveAvx512ForVgAesGcm) -> Self {
        Self {
            ctx: AtomicPtr::new(ptr::null_mut()),
            token,
        }
    }

```
-/
opaque VgCellEmpty (c : low.x86_64.aes_gcm_vg.LazyVgKey) : Prop

/-- The cell holds the marker `init` stores when the allocator refused the
context, so `get` returns `None`, and the dispatcher runs BoringSSL's kernel,
from then on. `place` makes the one allocation of a context, and `ready`
reads a filled cell:

```rust
const FAILED: *mut VgKey = ptr::without_provenance_mut(usize::MAX);

    fn ready(&self, ctx: *mut VgKey) -> Option<&VgKey> {
        if ptr::eq(ctx, FAILED) {
            None
        } else {
            // SAFETY: a pointer other than null and `FAILED` is a block from
            // `place` this cell owns, freed only by `wipe`, which takes
            // `&mut self`.
            Some(unsafe { &*ctx })
        }
    }

fn place(make: impl FnOnce() -> VgKey) -> *mut VgKey {
    let layout = Layout::new::<VgKey>();
    // SAFETY: `VgKey` is not zero-sized, so `layout`'s size is not zero.
    // A null return is failure; this does not abort.
    let ptr = unsafe { alloc::alloc::alloc(layout).cast::<VgKey>() };
    if ptr.is_null() {
        return FAILED;
    }
    // SAFETY: `ptr` is a unique block of `layout`'s size, aligned for
    // `VgKey`, and `VgKey` has no destructor.
    unsafe { ptr.write(make()) };
    ptr
}

```
-/
opaque VgCellFailed (c : low.x86_64.aes_gcm_vg.LazyVgKey) : Prop

/-- The cell holds the `VgKey` that `VgKey::new` made for a key with `key`'s
round keys, as `init` stores it when `allocate` succeeds and `get` then
returns it:

```rust
    pub(crate) fn get(&self, key: &HwKey) -> Option<&VgKey> {
        let ctx = self.ctx.load(Ordering::Acquire);
        if !ctx.is_null() {
            return self.ready(ctx);
        }
        self.init(key)
    }

    fn init(&self, key: &HwKey) -> Option<&VgKey> {
        // One failure decides the key: a later record does not pay for
        // another attempt.
        let new = self.allocate(key);
        // Two threads may race to make it: the first one stored wins, and
        // the other wipes and frees its own. A failure stored first stands,
        // and a context the loser allocated is freed.
        match self
            .ctx
            .compare_exchange(ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire)
        {
            Ok(_) => self.ready(new),
            Err(won) => {
                if !ptr::eq(new, FAILED) {
                    // SAFETY: `new` came from `allocate` and was never shared.
                    unsafe { free(new) };
                }
                self.ready(won)
            }
        }
    }

    fn allocate(&self, key: &HwKey) -> *mut VgKey {
        place(|| VgKey::new(key, self.token))
    }

```
-/
opaque VgCellHolds (c : low.x86_64.aes_gcm_vg.LazyVgKey) (key : low.x86_64.aes.HwKey) : Prop

/-- The cell's invariant for the key it belongs to: empty, holding that key's
context, or failed, so `get` with that key returns that key's context or
`None`. -/
def VgCellFor (c : low.x86_64.aes_gcm_vg.LazyVgKey) (key : low.x86_64.aes.HwKey) : Prop :=
  VgCellEmpty c ∨ VgCellHolds c key ∨ VgCellFailed c

/-- The context bytes before VG computes the powers. x86 stores each round
key and the hash subkey least significant byte first. -/
def vgInitialContext (roundKeys : List Quad32) (hashKey : Quad32) : VG.Mem :=
  fun a =>
    if 240 ≤ a.toNat ∧ a.toNat < 256 then byte hashKey (a.toNat - 240)
    else (leSeqQuad32ToBytes roundKeys)[a.toNat]!

/-- The `VgKey` `VgKey::new` makes for `key`, before its one assembly call:
its round count, and its context's first 256 bytes, the round keys from
byte 0, each least significant byte first as the transmute stores it, zeros,
and the zero block's encryption at bytes 240 to 255, which
`u128::from_le_bytes` and the two words store in the order the block holds.
The prepare axiom states the call keeps these bytes and writes the powers
after them:

```rust
pub(crate) struct VgKey {
    ctx: [u64; 129],
    rounds: usize,
    _token: HaveAvx512ForVgAesGcm,
}

    fn new(key: &HwKey, token: HaveAvx512ForVgAesGcm) -> Self {
        // VG's key context of `vg_aes_gcm_init` (`VG.Spec.Gcm.KeyRepr`): the
        // FIPS 197 key schedule, which rind's AES-NI round keys are, from
        // byte 0, and the hash subkey H, the zero block's encryption, at
        // bytes 240 to 255.
        let mut ctx = [0u64; 129];
        let (first, middle, last) = key.round_keys();
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "an AES key has at most 13 middle round keys"
        )]
        let rounds = middle.len() + 1;
        // At most 15 round keys, in the first 30 of the context's words.
        let round_keys = core::iter::once(&first).chain(middle).chain([&last]);
        for (words, rk) in ctx.as_chunks_mut::<2>().0.iter_mut().zip(round_keys) {
            // SAFETY: every bit pattern of an `__m128i` is two valid words,
            // in the order x86_64 stores them.
            let rk: [u64; 2] = unsafe { core::mem::transmute(*rk) };
            *words = rk;
        }
        let h = u128::from_le_bytes(key.encrypt_block(&[0; 16]));
        ctx[30] = h as u64;
        ctx[31] = (h >> 64) as u64;
        // SAFETY: `ctx` is 1032 readable and writable bytes, a key context
        // of `vg_aes_gcm_init` in its first 256, and overlaps nothing on the
        // stack; the token proves the CPU has SSSE3, PCLMULQDQ, AVX, AVX2,
        // VPCLMULQDQ, and AVX-512 F.
        unsafe { asm_call!(unsafe extern "sysv64" vg_aes_gcm_prepare_vpclmul_avx512(&mut ctx)) };
        Self {
            ctx,
            rounds,
            _token: token,
        }
    }

```
-/
def VgCtxOf (key : low.x86_64.aes.HwKey) (vk : low.x86_64.aes_gcm_vg.VgKey) : Prop :=
  vk.rounds = key.round_keys.2.1.length + 1 ∧
  ∃ h, low.x86_64.aes_gcm.encrypt 0 key.round_keys.1 key.round_keys.2.1 key.round_keys.2.2 = ok h ∧
    VG.Spec.Aes.bytesAt vk.ctx 0 256 = VG.Spec.Aes.bytesAt
      (vgInitialContext (key.round_keys.1 :: key.round_keys.2.1 ++ [key.round_keys.2.2]) h) 0 256

/-! `VgKey::seal` and `VgKey::open`, whose calls `Rind.X86_64.VgAesGcm`'s seal
and open axioms restate:

```rust
    pub(crate) fn seal(&self, nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
        let mut tag = [0u8; 16];
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: `self.ctx` is a prepared key context for `self.rounds`
        // rounds, 10, 12, or 14 (`new`). Each pointer is to a distinct Rust
        // object of the length the routine reads or writes, none of which
        // overlaps the stack below the return address or wraps the address
        // space, as no object does. The token proves the CPU has SSSE3,
        // PCLMULQDQ, AVX, AVX2, AVX-512 F and BW, VAES, VPCLMULQDQ, and
        // AES-NI.
        unsafe {
            asm_call!(unsafe extern "sysv64" vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512(
                &self.ctx,
                self.rounds,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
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
            asm_call!(unsafe extern "sysv64" vg_aes_gcm_open_prepared_vaes_vpclmul_avx512(
                &self.ctx,
                self.rounds,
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

end rind.x86_64
