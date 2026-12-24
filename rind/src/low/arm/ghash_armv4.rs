// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on NEON alone, for CPUs without the crypto extension's PMULL, using
//! aws-lc's `ghash-armv4` NEON routines.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`. It builds the
//! 128-bit product from NEON's 8-bit polynomial multiplies, so its timing is
//! independent of the key and data. `proofs/hol-light/armv7/gcm_init_neon.ml`
//! and `gcm_ghash_neon.ml` prove, on s2n-bignum's AArch32 model, that the code
//! rind links computes SP 800-38D's GHASH. `GCM_INIT_NEON_SAFE` and
//! `GCM_GHASH_NEON_SAFE` prove that their branches and memory accesses are a
//! function of the addresses and block count, and stay inside the key, table,
//! state, and input. `proofs/Rind/Armv7/GhashNeon.lean` proves
//! `NeonTable` for AES-GCM from the axioms generated from those theorems.

use super::cpu::HaveNeon;
use crate::low;

unsafe extern "C" {
    #[link_name = aws_lc_symbol!("gcm_init_neon")]
    fn gcm_init_neon(htable: *mut [u64; 2], h: *const [u64; 2]);

    #[link_name = aws_lc_symbol!("gcm_ghash_neon")]
    fn gcm_ghash_neon(xi: *mut [u8; 16], htable: *const [u64; 2], input: *const u8, len: usize);
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/ghash-armv4.s"),
    ".fpu vfpv3",
    gcm_init_neon = sym gcm_init_neon,
    gcm_ghash_neon = sym gcm_ghash_neon,
);

/// A GHASH key, twisted as the routines read it: the first entry of aws-lc's
/// `u128 Htable[16]`, the only one they use, and the token that built it.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable {
    htable: [u64; 2],
    token: HaveNeon,
}

impl NeonTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16], token: HaveNeon) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self {
            htable: [0; 2],
            token,
        };
        // SAFETY: the token proves the CPU has NEON.
        unsafe { init(token, &mut r, &h) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` holds a block, and only a `HaveNeon` token builds
        // `self`.
        unsafe { ghash_blocks(self.token, xi, self, input) }
    }
}

/// Writes to `table` the twist of the key whose big-endian halves `key` holds.
///
/// # Safety
/// The CPU must have NEON, as a token proves.
#[inline]
unsafe fn init(_: HaveNeon, table: &mut NeonTable, key: &[u64; 2]) {
    // SAFETY: `table.htable` is one `u128` of `Htable`, which `repr(align(16))`
    // aligns, and `key` two words.
    unsafe { asm_call!(unsafe extern "C" gcm_init_neon(&mut table.htable, key)) }
}

/// Folds `input` into the GHASH state `xi`.
///
/// # Safety
/// The CPU must have NEON, as a token proves, and `input` must hold at least
/// one block.
#[inline]
unsafe fn ghash_blocks(_: HaveNeon, xi: &mut [u8; 16], table: &NeonTable, input: &[[u8; 16]]) {
    // SAFETY: `input` is `size_of_val(input)` readable bytes, a nonzero
    // multiple of 16, and `table.htable` one `u128` of `Htable`.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_neon(xi, &table.htable, input.as_ptr().cast(), size_of_val(input)))
    }
}

impl Drop for NeonTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers and a zero-sized token.
unsafe impl low::generic::zeroise::Zeroable for NeonTable {}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::super::axiom_vectors::{calls, words};
    use super::*;

    #[test]
    fn matches_axiom_vectors() {
        let Some(token) = HaveNeon::check() else {
            return;
        };
        let empty = || NeonTable {
            htable: [0; 2],
            token,
        };
        for [key, want] in calls("gcm_init_neon_spec_generated") {
            let mut table = empty();
            // SAFETY: the token proves the CPU has the routine's instructions.
            unsafe { init(token, &mut table, &words(&key)) };
            assert_eq!(table.htable, words(&want));
        }
        for [_, htable, xi, input, want] in calls("gcm_ghash_neon_spec_generated") {
            let mut table = empty();
            table.htable = words(&htable);
            let mut xi = xi.try_into().unwrap();
            let (input, rest) = input.as_chunks();
            assert!(!input.is_empty() && rest.is_empty());
            // SAFETY: as above, and `input` holds a block.
            unsafe { ghash_blocks(token, &mut xi, &table, input) };
            assert_eq!(xi, *want, "{} blocks", input.len());
        }
    }
}
