// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH with the AArch32 crypto extension's PMULL, using aws-lc's
//! `ghashv8-armx` routines.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`.
//! `proofs/hol-light/armv7/gcm_init_v8.ml` and `gcm_ghash_v8.ml` prove, on
//! s2n-bignum's AArch32 model, that `gcm_init_v8` writes the powers of the
//! key that `gcm_ghash_v8` reads, and that `gcm_ghash_v8` folds whole blocks
//! into the hash as SP 800-38D's GHASH does. `GCM_INIT_V8_SAFE` and
//! `GCM_GHASH_V8_SAFE` prove that their branches and memory accesses are a
//! function of the addresses and block count, and stay inside the key, table,
//! state, input, and stack frame. rind also tests them against the portable
//! code, Wycheproof, and aws-lc-rs.

use super::cpu::HaveCryptoExt;
use crate::low;

unsafe extern "C" {
    #[link_name = aws_lc_symbol!("gcm_init_v8")]
    fn gcm_init_v8(htable: *mut GhashTable, h: *const [u64; 2]);

    #[link_name = aws_lc_symbol!("gcm_ghash_v8")]
    fn gcm_ghash_v8(xi: *mut [u8; 16], htable: *const GhashTable, input: *const u8, len: usize);
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/ghashv8-armx.s"),
    ".fpu vfpv3",
    gcm_init_v8 = sym gcm_init_v8,
    gcm_ghash_v8 = sym gcm_ghash_v8,
);

/// Powers of a GHASH key: aws-lc's `u128 Htable[16]`.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct GhashTable([[u64; 2]; 16]);

impl GhashTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16], _: HaveCryptoExt) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self([[0; 2]; 16]);
        // SAFETY: `r` is an `Htable` and `h` two words. The token proves the
        // CPU has PMULL.
        unsafe { asm_call!(unsafe extern "C" gcm_init_v8(&mut r, &h)) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple
        // of 16. Only a `HaveCryptoExt` token builds `self`.
        unsafe {
            asm_call!(unsafe extern "C" gcm_ghash_v8(xi, self, input.as_ptr().cast(), size_of_val(input)))
        }
    }
}

impl Drop for GhashTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl low::generic::zeroise::Zeroable for GhashTable {}
