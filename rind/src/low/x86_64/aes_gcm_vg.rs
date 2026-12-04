// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM on AVX-512, VAES, and VPCLMULQDQ with pyca/verified-garbage's
//! `vg_aes_gcm_{seal,open}_prepared_vaes_vpclmul_avx512`, imported by
//! `admin/import-vg`, for the CPUs and lengths where they are faster than
//! BoringSSL's 512-bit kernel.

use alloc::boxed::Box;
use core::alloc::Layout;
use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

use super::aes::HwKey;
use super::cpu::{HaveAvx512ForAesGcm, HaveAvx512ForVgAesGcm};
use super::vg::vg_aes_gcm_open_prepared_vaes_vpclmul_avx512::vg_aes_gcm_open_prepared_vaes_vpclmul_avx512;
use super::vg::vg_aes_gcm_prepare_vpclmul_avx512::vg_aes_gcm_prepare_vpclmul_avx512;
use super::vg::vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512::vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512;
use crate::low;

/// VG's key context for one AES key, made on the first message long enough
/// to run VG's code: preparing it costs more than the rest of the key's
/// setup, which QUIC runs for every connection, and most keys never see such
/// a message. If the context cannot be allocated, the cell records that and
/// later messages run BoringSSL's kernel instead of trying again.
///
/// All-zero bytes are the empty cell, so the key's whole-value wipe, after
/// [`Self::wipe`] has wiped and freed the context, leaves one. A wipe that
/// skips this cell's drop must call [`Self::wipe`] first, or it leaks the
/// context unwiped: see `GhashTable::release`. The context lives on the heap,
/// not in the key, because 1 KB more to move and wipe took every key's setup
/// and drop from about 80 ns to 105 ns on Zen 5.
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveAvx512ForVgAesGcm,
}

/// Not a context. Stored when allocating one failed, so a later message does
/// not try again.
const FAILED: *mut VgKey = ptr::without_provenance_mut(usize::MAX);

impl LazyVgKey {
    /// An empty cell, on the CPUs where VG's AES-GCM is faster: see
    /// [`HaveAvx512ForAesGcm::vg`].
    pub(crate) fn new(token: HaveAvx512ForAesGcm) -> Option<Self> {
        token.vg().map(Self::with)
    }

    /// An empty cell, on any CPU VG's AES-GCM runs on.
    pub(crate) fn with(token: HaveAvx512ForVgAesGcm) -> Self {
        Self {
            ctx: AtomicPtr::new(ptr::null_mut()),
            token,
        }
    }

    /// The context for `key`, the key this cell was made for, making it if
    /// no call has. `None` if it could not be allocated: the cell remembers
    /// that, and later calls stay `None`.
    pub(crate) fn get(&self, key: &HwKey) -> Option<&VgKey> {
        let ctx = self.ctx.load(Ordering::Acquire);
        if !ctx.is_null() {
            return self.ready(ctx);
        }
        self.init(key)
    }

    /// A non-null cell: the context, or `None` when allocation failed.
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

    #[cold]
    #[inline(never)]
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

    /// A fresh context, or `FAILED` if it could not be allocated.
    fn allocate(&self, key: &HwKey) -> *mut VgKey {
        place(|| VgKey::new(key, self.token))
    }

    /// Wipes and frees the context, if any, leaving the cell empty.
    pub(crate) fn wipe(&mut self) {
        let ctx = core::mem::replace(self.ctx.get_mut(), ptr::null_mut());
        if !ctx.is_null() && !ptr::eq(ctx, FAILED) {
            // SAFETY: a pointer other than null and `FAILED` is a block from
            // `place` this cell owns, and `&mut self` means no reference to
            // it is live.
            unsafe { free(ctx) };
        }
    }
}

/// A copy of the context, if one was made, in a block of the clone's own:
/// a bitwise copy would share the block, which each cell's drop frees. The
/// copy is allocated as the first fill's context is: if the block cannot be
/// allocated, the clone holds `FAILED` and runs BoringSSL's kernel, rather
/// than aborting.
impl Clone for LazyVgKey {
    fn clone(&self) -> Self {
        let ctx = self.ctx.load(Ordering::Acquire);
        // An empty cell's clone is empty, and a failed one's stays failed.
        let ctx = if ctx.is_null() || ptr::eq(ctx, FAILED) {
            ctx
        } else {
            // SAFETY: a pointer other than null and `FAILED` is a block from
            // `place` this cell owns, freed only by `wipe`, which takes
            // `&mut self`.
            let made = unsafe { &*ctx };
            place(|| made.clone())
        };
        Self {
            ctx: AtomicPtr::new(ctx),
            token: self.token,
        }
    }
}

impl Drop for LazyVgKey {
    fn drop(&mut self) {
        self.wipe();
    }
}

/// A block of its own holding `make()`'s context, or `FAILED` if the block
/// could not be allocated, in which case `make` is not called. This is the
/// one allocation of a context, for a cell's first fill and for a clone's
/// copy: `Box::try_new` is still unstable (`allocator_api`), and `Box::new`
/// aborts when allocation fails.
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

/// Wipes and frees `ctx`.
///
/// # Safety
///
/// `ctx` came from `place`, is not `FAILED`, and nothing else refers to it.
unsafe fn free(ctx: *mut VgKey) {
    // SAFETY: `place` allocated `ctx` from the global allocator with
    // `VgKey`'s layout and wrote a `VgKey` to it, which is what `Box` owns,
    // and the caller promises nothing else refers to it.
    let mut ctx = unsafe { Box::from_raw(ctx) };
    low::zeroise_value(&mut *ctx);
}

/// VG's prepared key context for one AES key: its key schedule, H, and 48
/// powers of H (`VG.Spec.Gcm.PreparedRepr`). Aligned to a cache line, as
/// VG's own key is, so no read of the powers splits one.
#[derive(Clone)]
#[repr(C, align(64))]
pub(crate) struct VgKey {
    ctx: [u64; 129],
    rounds: usize,
    _token: HaveAvx512ForVgAesGcm,
}

// All-zero is the context of no key, which nothing reads, and the token is
// zero-sized.
impl low::Zeroable for VgKey {}

impl VgKey {
    /// The context for `key`.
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

    /// Encrypts `inout` in place under `nonce`, and returns its tag over
    /// `aad` and the ciphertext.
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

    /// Decrypts `inout` in place under `nonce` if `tag` is its tag over
    /// `aad` and the ciphertext, and returns whether it is, a secret. If not,
    /// `inout` keeps the ciphertext.
    ///
    /// VG's routine decrypts only once the tag matches, so it branches on the
    /// result: its contract (`VG.Spec.Gcm`'s `openLeak`) lets it reveal
    /// whether the open authenticated, as its ChaCha20-Poly1305's does, and
    /// `mid::aes_gcm` declassifies and branches on that result anyway.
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::x86_64::aes::AesKey;

    // A thread that loses the race to make the context frees its own and
    // returns the winner's, which every later call returns too.
    #[test]
    fn loser_returns_the_winners_context() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            crate::test::skipped("needs HaveAvx512ForAesGcm");
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let cell = LazyVgKey::with(token.vg_anywhere());
        let won: *const VgKey = cell.get(key).unwrap();
        assert_eq!(cell.init(key).unwrap() as *const VgKey, won);
        assert_eq!(cell.get(key).unwrap() as *const VgKey, won);
    }

    // A clone of an empty cell is empty, and of a made one holds a copy of
    // the context in a block of its own, which each cell frees.
    #[test]
    fn clone_copies_the_context() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            crate::test::skipped("needs HaveAvx512ForAesGcm");
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let cell = LazyVgKey::with(token.vg_anywhere());
        assert!(cell.clone().ctx.load(Ordering::Acquire).is_null());
        let made = cell.get(key).unwrap();
        let clone = cell.clone();
        let copy = clone.ctx.load(Ordering::Acquire);
        assert_ne!(copy.cast_const(), made as *const VgKey);
        // SAFETY: a non-null pointer is a block from `place` the clone owns.
        assert_eq!(unsafe { &*copy }.ctx, made.ctx);
        assert_eq!(clone.get(key).unwrap().rounds, made.rounds);
    }

    // Wiping frees the context and leaves the cell empty, as a whole-value
    // wipe would.
    #[test]
    fn wipe_empties_the_cell() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            crate::test::skipped("needs HaveAvx512ForAesGcm");
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let mut cell = LazyVgKey::with(token.vg_anywhere());
        let _ = cell.get(key);
        cell.wipe();
        assert!(cell.ctx.get_mut().is_null());
    }
}
