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
    fn gcm_init_v8(htable: *mut [[u64; 2]; 16], h: *const [u64; 2]);

    #[link_name = aws_lc_symbol!("gcm_ghash_v8")]
    fn gcm_ghash_v8(xi: *mut [u8; 16], htable: *const [[u64; 2]; 16], input: *const u8, len: usize);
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

/// Powers of a GHASH key: aws-lc's `u128 Htable[16]`, and the token that
/// built it.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct GhashTable {
    htable: [[u64; 2]; 16],
    token: HaveCryptoExt,
}

impl GhashTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16], token: HaveCryptoExt) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self {
            htable: [[0; 2]; 16],
            token,
        };
        // SAFETY: the token proves the CPU has PMULL.
        unsafe { init(token, &mut r, &h) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` holds a block, and only a `HaveCryptoExt` token
        // builds `self`.
        unsafe { ghash_blocks(self.token, xi, self, input) }
    }
}

/// Writes to `table` the powers of the key whose big-endian halves `key` holds.
///
/// # Safety
/// The CPU must have PMULL, as a token proves.
#[inline]
unsafe fn init(_: HaveCryptoExt, table: &mut GhashTable, key: &[u64; 2]) {
    // SAFETY: `table.htable` is an `Htable`, which `repr(align(16))` aligns,
    // and `key` two words.
    unsafe { asm_call!(unsafe extern "C" gcm_init_v8(&mut table.htable, key)) }
}

/// Folds `input` into the GHASH state `xi`.
///
/// # Safety
/// The CPU must have PMULL, as a token proves, and `input` must hold at least
/// one block.
#[inline]
unsafe fn ghash_blocks(
    _: HaveCryptoExt,
    xi: &mut [u8; 16],
    table: &GhashTable,
    input: &[[u8; 16]],
) {
    // SAFETY: `input` is `size_of_val(input)` readable bytes, a nonzero
    // multiple of 16, and `table.htable` an `Htable`.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_v8(xi, &table.htable, input.as_ptr().cast(), size_of_val(input)))
    }
}

impl Drop for GhashTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers and a zero-sized token.
unsafe impl low::generic::zeroise::Zeroable for GhashTable {}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::super::axiom_vectors::{calls, words};
    use super::*;

    #[test]
    fn matches_axiom_vectors() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let empty = || GhashTable {
            htable: [[0; 2]; 16],
            token,
        };
        for [key, want] in calls("gcm_init_v8_spec_generated") {
            let mut table = empty();
            // SAFETY: the token proves the CPU has the routine's instructions.
            unsafe { init(token, &mut table, &words(&key)) };
            assert_eq!(table.htable.as_flattened(), words::<32>(&want));
        }
        for [_, htable, xi, input, want] in calls("gcm_ghash_v8_spec_generated") {
            let mut table = empty();
            table
                .htable
                .as_flattened_mut()
                .copy_from_slice(&words::<32>(&htable));
            let mut xi = xi.try_into().unwrap();
            let (input, rest) = input.as_chunks();
            assert!(!input.is_empty() && rest.is_empty());
            // SAFETY: as above, and `input` holds a block.
            unsafe { ghash_blocks(token, &mut xi, &table, input) };
            assert_eq!(xi, *want, "{} blocks", input.len());
        }
    }
}
