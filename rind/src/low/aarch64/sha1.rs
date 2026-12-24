// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-1 compression with aws-lc's `sha1-armv8` routines: the SHA-1
//! instructions where the CPU has them, and scalar code otherwise.
//!
//! The Lean proofs in `proofs/Rind/Aarch64/Sha1HwRoutine.lean` and
//! `proofs/Rind/Aarch64/Sha1NohwRoutine.lean` run the Linux build's words on
//! Arm's Sail model, including both routines' fetch and address traces.

use crate::low::aarch64::cpu::HaveCryptoExt;
use crate::low::{pad, split_tail};

pub(crate) fn sha1_compress_blocks(state: &mut [u32; 5], blocks: &[u8]) {
    assert!(blocks.len().is_multiple_of(64));
    if blocks.is_empty() {
        return;
    }
    match HaveCryptoExt::check() {
        // SAFETY: `blocks` is a whole number of blocks, and not empty.
        Some(crypto) => unsafe { compress_hw(crypto, state, blocks) },
        // SAFETY: `blocks` is a whole number of blocks, and not empty.
        None => unsafe { compress_nohw(state, blocks) },
    }
}

/// Compresses `blocks`, a whole number of them, into `state` with the SHA-1
/// instructions.
///
/// # Safety
///
/// `blocks` must hold at least one whole block.
unsafe fn compress_hw(_: HaveCryptoExt, state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one, and the
    // token proves the CPU has the SHA-1 instructions.
    unsafe {
        asm_call!(unsafe extern "C" sha1_block_data_order_hw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// As [`compress_hw`], with the scalar routine.
///
/// # Safety
///
/// `blocks` must hold at least one whole block.
unsafe fn compress_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 64` readable blocks, at least one.
    unsafe {
        asm_call!(unsafe extern "C" sha1_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

#[inline(never)]
pub(crate) fn sha1_compress_padded(state: &mut [u32; 5], message: &[u8], length: [u8; 8]) {
    let (blocks, rest) = split_tail::<64, 8>(message);
    if !blocks.is_empty() {
        sha1_compress_blocks(state, blocks);
    }
    let mut last = [[0u8; 64]; 2];
    sha1_compress_blocks(state, pad(rest, length, &mut last));
}

#[unsafe(naked)]
unsafe extern "C" fn sha1_block_data_order_nohw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_nohw.linux.s"));
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_nohw.apple.s"));
}

#[repr(C, align(64))]
struct Table([u32; 16]);
static CONST: Table = Table(include!("aws_lc/sha1-armv8.const.rs"));

#[unsafe(naked)]
unsafe extern "C" fn sha1_block_data_order_hw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_hw.linux.s"), const = sym CONST);
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_hw.apple.s"), const = sym CONST);
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic;
    #[test]
    fn assembly_matches_generic() {
        let blocks: Vec<u8> = (0..5 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        for n in 0..=5 {
            let mut want = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
            generic::sha1::sha1_compress_blocks(&mut want, &blocks[..n * 64]);
            let mut got = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
            sha1_compress_blocks(&mut got, &blocks[..n * 64]);
            assert_eq!(got, want, "{n} blocks");
        }
    }
}
