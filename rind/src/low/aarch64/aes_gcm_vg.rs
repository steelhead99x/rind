// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-192-GCM on cores with the crypto extension but without the SHA-3
//! instructions, with pyca/verified-garbage's
//! `vg_aes_gcm_{seal,open}_with_powers_aes`, imported by `admin/import-vg`,
//! for the messages the one-pass short path does not take: they are faster
//! there than the unstitched AES-CTR and PMULL GHASH `aes_gcm` composes,
//! which is all a core without `EOR3` can run of AES-192.

use alloc::boxed::Box;
use core::arch::aarch64::uint8x16_t;
use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

use super::aes::AesKey192;
use super::cpu::HaveCryptoExt;
use super::vg::vg_aes_gcm_open_with_powers_aes::vg_aes_gcm_open_with_powers_aes;
use super::vg::vg_aes_gcm_seal_with_powers_aes::vg_aes_gcm_seal_with_powers_aes;
use super::vg::vg_aes_gcm_store_powers_aes::vg_aes_gcm_store_powers_aes;
use crate::low;

/// VG's key context for one AES-192 key, made on the first message long
/// enough to run VG's code: making it costs more than the rest of the key's
/// setup, which QUIC runs for every connection, and most keys never see such
/// a message.
///
/// All-zero bytes are the empty cell, so the key's whole-value wipe, after
/// [`Self::wipe`] has wiped and freed the context, leaves one. A wipe that
/// skips this cell's drop must call [`Self::wipe`] first, or it leaks the
/// context unwiped: see `GhashTable::release`. The context lives on the heap,
/// not in the key, so a key that never sees such a message, which is nearly
/// every key, moves and wipes no more than before.
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveCryptoExt,
}

impl LazyVgKey {
    /// An empty cell.
    pub(crate) fn new(token: HaveCryptoExt) -> Self {
        Self {
            ctx: AtomicPtr::new(ptr::null_mut()),
            token,
        }
    }

    /// The context for `key`, the key this cell was made for, making it if
    /// no call has.
    pub(crate) fn get(&self, key: &AesKey192) -> &VgKey {
        let ctx = self.ctx.load(Ordering::Acquire);
        if !ctx.is_null() {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // freed only by `wipe`, which takes `&mut self`.
            return unsafe { &*ctx };
        }
        self.init(key)
    }

    #[cold]
    #[inline(never)]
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

    /// Wipes and frees the context, if any, leaving the cell empty.
    pub(crate) fn wipe(&mut self) {
        let ctx = core::mem::replace(self.ctx.get_mut(), ptr::null_mut());
        if !ctx.is_null() {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // and `&mut self` means no reference to it is live.
            unsafe { free(ctx) };
        }
    }
}

/// A copy of the context, if one was made, in a block of the clone's own:
/// a bitwise copy would share the block, which each cell's drop frees.
impl Clone for LazyVgKey {
    fn clone(&self) -> Self {
        let ctx = self.ctx.load(Ordering::Acquire);
        let ctx = if ctx.is_null() {
            ptr::null_mut()
        } else {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // freed only by `wipe`, which takes `&mut self`.
            Box::into_raw(Box::new(unsafe { &*ctx }.clone()))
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

/// Wipes and frees `ctx`.
///
/// # Safety
///
/// `ctx` came from `Box::into_raw`, and nothing else refers to it.
unsafe fn free(ctx: *mut VgKey) {
    // SAFETY: as the caller promises.
    let mut ctx = unsafe { Box::from_raw(ctx) };
    low::zeroise_value(&mut *ctx);
}

/// VG's key context for one AES-192 key, `vg_aes_gcm_init`'s
/// (`VG.Spec.Gcm.KeyRepr`) with the eight powers of H `vg_aes_gcm_store_powers`
/// writes after it (`VG.Spec.Gcm.Powers8Repr`), as `vg_aes_gcm_*_with_powers`
/// read them. Aligned to a cache line, as VG's own key is, so no read of the
/// powers splits one.
#[derive(Clone)]
#[repr(C, align(64))]
pub(crate) struct VgKey {
    ctx: [u64; 32],
    powers: [u64; 16],
    token: HaveCryptoExt,
}

// All-zero is the context of no key, which nothing reads, and the token is
// zero-sized.
impl low::Zeroable for VgKey {}

/// AES-192's rounds, which VG's routines take as their `rounds`.
const ROUNDS: usize = 12;

impl VgKey {
    /// The context for `key`.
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

    /// Encrypts `inout` in place under `nonce`, and returns its tag over
    /// `aad` and the ciphertext.
    #[inline(never)]
    pub(crate) fn seal(&self, nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
        let mut tag = [0u8; 16];
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: `self.ctx` is a key context for `ROUNDS` rounds and
        // `self.powers` its powers (`new`). Each pointer is to a distinct
        // Rust object of the length the routine reads or writes, none of
        // which overlaps the stack below the stack pointer or wraps the
        // address space, as no object does. `self.token` proves the CPU has
        // AES.
        unsafe {
            asm_call!(unsafe extern "C" vg_aes_gcm_seal_with_powers_aes(
                &self.ctx,
                ROUNDS,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
                data,
                len,
                &mut tag,
                &self.powers,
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
    #[inline(never)]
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
            asm_call!(unsafe extern "C" vg_aes_gcm_open_with_powers_aes(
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
                &self.powers,
            ))
        };
        valid == 1
    }
}

/// The two little-endian words of a round key's bytes.
fn words_of(round_key: uint8x16_t) -> [u64; 2] {
    // SAFETY: every bit pattern of a `uint8x16_t` is two valid words, and
    // both are little endian.
    unsafe { core::mem::transmute(round_key) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::aarch64::aes::{AesKey, HwKey};

    /// An empty cell, if the CPU has the crypto extension.
    fn cell() -> Option<LazyVgKey> {
        HaveCryptoExt::check().map(LazyVgKey::new)
    }

    /// An AES-192 key, which has the AES instructions where the CPU has the
    /// crypto extension.
    fn key() -> AesKey {
        AesKey::new(&[7; 24])
    }

    // A thread that loses the race to make the context frees its own and
    // returns the winner's, which every later call returns too.
    #[test]
    fn loser_returns_the_winners_context() {
        let (Some(cell), AesKey::Hw(HwKey::Aes192(key))) = (cell(), &key()) else {
            crate::test::skipped("needs HaveCryptoExt");
            return;
        };
        let won: *const VgKey = cell.get(key);
        assert_eq!(cell.init(key) as *const VgKey, won);
        assert_eq!(cell.get(key) as *const VgKey, won);
    }

    // A clone of an empty cell is empty, and of a made one holds a copy of
    // the context in a block of its own, which each cell frees.
    #[test]
    fn clone_copies_the_context() {
        let (Some(cell), AesKey::Hw(HwKey::Aes192(key))) = (cell(), &key()) else {
            crate::test::skipped("needs HaveCryptoExt");
            return;
        };
        assert!(cell.clone().ctx.load(Ordering::Acquire).is_null());
        let made = cell.get(key);
        let clone = cell.clone();
        let copy = clone.ctx.load(Ordering::Acquire);
        assert_ne!(copy.cast_const(), made as *const VgKey);
        // SAFETY: a non-null pointer is a leaked `Box` the clone owns.
        let copy = unsafe { &*copy };
        assert_eq!((copy.ctx, copy.powers), (made.ctx, made.powers));
    }

    // Wiping frees the context and leaves the cell empty, as a whole-value
    // wipe would.
    #[test]
    fn wipe_empties_the_cell() {
        let (Some(mut cell), AesKey::Hw(HwKey::Aes192(key))) = (cell(), &key()) else {
            crate::test::skipped("needs HaveCryptoExt");
            return;
        };
        let _ = cell.get(key);
        cell.wipe();
        assert!(cell.ctx.get_mut().is_null());
    }
}
