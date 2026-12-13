// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function on x86_64: AVX-512F where the CPU has it
//! (`argon2_avx512`), then AVX2, here, then SSSE3 (`argon2_ssse3`), then the
//! portable G.
//!
//! The AVX2 fill is a port of the Argon2 reference implementation's `blamka-round-opt.h`,
//! whose layout holds a block's 128 words in 32 vectors
//! of four: one row's step of P is one call on four vectors, and so is two
//! columns', after their words are moved into place. It runs adds,
//! 32-by-32-bit multiplies, xors, shuffles, and blends, none of which take
//! time that depends on their values.

use core::arch::x86_64::*;

use super::super::generic::argon2::{Argon2Block, Argon2Out, argon2_compress as portable};
use super::cpu::{HaveAvx2, HaveAvx512ForArgon2, HaveSsse3};

/// Argon2's compression function, as `low::generic::argon2` defines it, on
/// the fastest code this CPU runs.
#[derive(Clone, Copy)]
pub(crate) enum Argon2Kernel {
    Avx512(HaveAvx512ForArgon2),
    Avx2(HaveAvx2),
    Ssse3(HaveSsse3),
    Portable,
}

impl Argon2Kernel {
    /// The fastest G this CPU runs, picked once so no block checks again.
    ///
    /// AVX-512F measured 1.56x and 1.14x AVX2 on a Ryzen 9 9950X (Zen 5) at
    /// 16 MiB and 64 MiB, and 1.29x and 1.22x on a Xeon 6975P-C (Granite
    /// Rapids). SSSE3 measured 1.12x to 1.22x the portable G with AVX2
    /// denied.
    pub(crate) fn new() -> Self {
        if let Some(token) = HaveAvx512ForArgon2::check() {
            Self::Avx512(token)
        } else if let Some(token) = HaveAvx2::check() {
            Self::Avx2(token)
        } else if let Some(token) = HaveSsse3::check() {
            Self::Ssse3(token)
        } else {
            Self::Portable
        }
    }

    /// Writes G(`x`, `y`) to `out`.
    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        match self {
            // SAFETY: the token proves AVX-512F
            Self::Avx512(_) => unsafe { super::argon2_avx512::compress(x, y, out) },
            // SAFETY: the token proves AVX2
            Self::Avx2(_) => unsafe { compress_avx2(x, y, out) },
            // SAFETY: the token proves SSSE3
            Self::Ssse3(_) => unsafe { super::argon2_ssse3::compress(x, y, out) },
            Self::Portable => portable(x, y, out),
        }
    }

    /// Fetches `block`'s 16 cache lines toward L1, whatever its kernel.
    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        for offset in (0..size_of::<Argon2Block>()).step_by(64) {
            #[allow(
                unused_unsafe,
                reason = "`_mm_prefetch` is safe on newer Rust but `unsafe` on the 1.90 MSRV"
            )]
            // SAFETY: a prefetch never faults and is not architecturally
            // visible, whatever the address.
            unsafe {
                _mm_prefetch(block.cast::<i8>().wrapping_add(offset), _MM_HINT_T0)
            };
        }
    }
}

#[target_feature(enable = "avx2")]
fn compress_avx2(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 32, so the 32 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm256_load_si256(block.cast::<__m256i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    // Built without zeroing first: every vector is written before it is read.
    let mut state: [__m256i; 32] =
        core::array::from_fn(|i| _mm256_xor_si256(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    #[expect(clippy::indexing_slicing, reason = "from_fn's i < 32 = state.len()")]
    let r: [__m256i; 32] = core::array::from_fn(|i| match xor {
        true => _mm256_xor_si256(state[i], load(out, i)),
        false => state[i],
    });

    // Each eight vectors hold two rows.
    for rows in state.as_chunks_mut::<8>().0 {
        let [a0, b0, c0, d0, a1, b1, c1, d1] = rows.each_mut();
        round_rows([a0, a1, b0, b1, c0, c1, d0, d1]);
    }
    for i in 0..4 {
        let [a0, a1, b0, b1, c0, c1, d0, d1] = columns(&mut state, i);
        round_columns([a0, a1, b0, b1, c0, c1, d0, d1]);
    }

    for (i, (state, r)) in state.iter().zip(r).enumerate() {
        let word = _mm256_xor_si256(*state, r);
        // SAFETY: as `load`, writing.
        unsafe { _mm256_store_si256(out.cast::<__m256i>().add(i), word) };
    }
}

// Columns `2 * i` and `2 * i + 1`: the vector at `i` of each row, in place.
fn columns(state: &mut [__m256i; 32], i: usize) -> [&mut __m256i; 8] {
    let mut picked = state.iter_mut().skip(i).step_by(4);
    core::array::from_fn(|_| {
        picked
            .next()
            .expect("every fourth of 32 vectors from i < 4 is eight")
    })
}

type Vectors<'a> = [&'a mut __m256i; 8];

// P over two rows: GB down their columns, then their diagonals, which
// rotating each row's B, C, and D by one, two, and three words lines up.
#[target_feature(enable = "avx2")]
#[inline]
fn round_rows(v: Vectors<'_>) {
    let [a0, a1, b0, b1, c0, c1, d0, d1] = v;
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    for (b, c, d) in [
        (&mut *b0, &mut *c0, &mut *d0),
        (&mut *b1, &mut *c1, &mut *d1),
    ] {
        *b = _mm256_permute4x64_epi64(*b, 0b00_11_10_01);
        *c = _mm256_permute4x64_epi64(*c, 0b01_00_11_10);
        *d = _mm256_permute4x64_epi64(*d, 0b10_01_00_11);
    }
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    for (b, c, d) in [
        (&mut *b0, &mut *c0, &mut *d0),
        (&mut *b1, &mut *c1, &mut *d1),
    ] {
        *b = _mm256_permute4x64_epi64(*b, 0b10_01_00_11);
        *c = _mm256_permute4x64_epi64(*c, 0b01_00_11_10);
        *d = _mm256_permute4x64_epi64(*d, 0b00_11_10_01);
    }
}

// P over two columns, each of whose pair of words in a row is half a vector.
// The diagonals need words from both vectors of each of B and D, which blends
// gather and a swap of each 128-bit half's words puts in place.
#[target_feature(enable = "avx2")]
#[inline]
fn round_columns(v: Vectors<'_>) {
    let [a0, a1, b0, b1, c0, c1, d0, d1] = v;
    let swap = |x: __m256i| _mm256_permute4x64_epi64(x, 0b10_11_00_01);
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    (*b0, *b1) = (
        swap(_mm256_blend_epi32(*b0, *b1, 0x33)),
        swap(_mm256_blend_epi32(*b0, *b1, 0xcc)),
    );
    core::mem::swap(c0, c1);
    (*d0, *d1) = (
        swap(_mm256_blend_epi32(*d0, *d1, 0xcc)),
        swap(_mm256_blend_epi32(*d0, *d1, 0x33)),
    );
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    (*b0, *b1) = (
        swap(_mm256_blend_epi32(*b0, *b1, 0xcc)),
        swap(_mm256_blend_epi32(*b0, *b1, 0x33)),
    );
    core::mem::swap(c0, c1);
    (*d0, *d1) = (
        swap(_mm256_blend_epi32(*d0, *d1, 0x33)),
        swap(_mm256_blend_epi32(*d0, *d1, 0xcc)),
    );
}

// RFC 9106's GB on each of four lanes.
#[target_feature(enable = "avx2")]
#[inline]
fn gb(a: &mut __m256i, b: &mut __m256i, c: &mut __m256i, d: &mut __m256i) {
    let rotr24 = _mm256_setr_epi8(
        3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10, 3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13,
        14, 15, 8, 9, 10,
    );
    let rotr16 = _mm256_setr_epi8(
        2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9, 2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12,
        13, 14, 15, 8, 9,
    );
    *a = fbla(*a, *b);
    *d = _mm256_shuffle_epi32(_mm256_xor_si256(*d, *a), 0b10_11_00_01);
    *c = fbla(*c, *d);
    *b = _mm256_shuffle_epi8(_mm256_xor_si256(*b, *c), rotr24);
    *a = fbla(*a, *b);
    *d = _mm256_shuffle_epi8(_mm256_xor_si256(*d, *a), rotr16);
    *c = fbla(*c, *d);
    let x = _mm256_xor_si256(*b, *c);
    *b = _mm256_xor_si256(_mm256_srli_epi64(x, 63), _mm256_add_epi64(x, x));
}

#[target_feature(enable = "avx2")]
#[inline]
fn fbla(x: __m256i, y: __m256i) -> __m256i {
    let product = _mm256_mul_epu32(x, y);
    _mm256_add_epi64(_mm256_add_epi64(x, y), _mm256_add_epi64(product, product))
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::assert_matches_portable;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveAvx2::check() else {
            crate::test::skipped("needs HaveAvx2");
            return;
        };
        // SAFETY: AVX2 checked above.
        assert_matches_portable(|x, y, out| unsafe { compress_avx2(x, y, out) });
    }
}
