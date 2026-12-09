// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function on SSSE3.
//!
//! A port of the reference implementation's 128-bit `BLAKE2_ROUND`
//! (`blamka-round-opt.h`), for CPUs with SSSE3 and without AVX2. It runs
//! adds, 32-by-32-bit multiplies, xors, and fixed shuffles, none of which
//! take time that depends on their values.

use core::arch::x86_64::*;

use crate::low::generic::argon2::{Argon2Block, Argon2Out};

/// Writes G(`x`, `y`) to `out`.
///
/// # Safety
/// The CPU must have SSSE3.
#[target_feature(enable = "ssse3")]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 8 and i < 64 index the 64 vectors of state and r, and 8 * i + 7 and 56 + i are below 64"
)]
pub(crate) unsafe fn compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 64, so the 16 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm_load_si128(block.cast::<__m128i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    let mut state: [__m128i; 64] = core::array::from_fn(|i| _mm_xor_si128(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    let r: [__m128i; 64] = core::array::from_fn(|i| match xor {
        true => _mm_xor_si128(state[i], load(out, i)),
        false => state[i],
    });

    for i in 0..8 {
        let b = 8 * i;
        ssse3_round(
            &mut state,
            [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7],
        );
    }
    for i in 0..8 {
        ssse3_round(
            &mut state,
            [i, 8 + i, 16 + i, 24 + i, 32 + i, 40 + i, 48 + i, 56 + i],
        );
    }

    for i in 0..64 {
        let word = _mm_xor_si128(state[i], r[i]);
        // SAFETY: as `load`, writing.
        unsafe { _mm_store_si128(out.cast::<__m128i>().add(i), word) };
    }
}

// `_MM_SHUFFLE` as the C headers spell it.
// `_MM_SHUFFLE` as the C headers spell it. Const-evaluated only.
#[cfg_attr(coverage_nightly, coverage(off))]
const fn shuffle(z: i32, y: i32, x: i32, w: i32) -> i32 {
    (z << 6) | (y << 4) | (x << 2) | w
}

#[target_feature(enable = "ssse3")]
fn ssse3_blamka(x: __m128i, y: __m128i) -> __m128i {
    let z = _mm_mul_epu32(x, y);
    _mm_add_epi64(_mm_add_epi64(x, y), _mm_add_epi64(z, z))
}

#[target_feature(enable = "ssse3")]
fn ssse3_rotr32(x: __m128i) -> __m128i {
    _mm_shuffle_epi32::<{ shuffle(2, 3, 0, 1) }>(x)
}

#[target_feature(enable = "ssse3")]
fn ssse3_rotr24(x: __m128i) -> __m128i {
    let control = _mm_setr_epi8(3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10);
    _mm_shuffle_epi8(x, control)
}

#[target_feature(enable = "ssse3")]
fn ssse3_rotr16(x: __m128i) -> __m128i {
    let control = _mm_setr_epi8(2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9);
    _mm_shuffle_epi8(x, control)
}

#[target_feature(enable = "ssse3")]
fn ssse3_rotr63(x: __m128i) -> __m128i {
    _mm_xor_si128(_mm_srli_epi64::<63>(x), _mm_add_epi64(x, x))
}

#[target_feature(enable = "ssse3")]
fn ssse3_g1(
    a0: &mut __m128i,
    b0: &mut __m128i,
    c0: &mut __m128i,
    d0: &mut __m128i,
    a1: &mut __m128i,
    b1: &mut __m128i,
    c1: &mut __m128i,
    d1: &mut __m128i,
) {
    *a0 = ssse3_blamka(*a0, *b0);
    *a1 = ssse3_blamka(*a1, *b1);
    *d0 = ssse3_rotr32(_mm_xor_si128(*d0, *a0));
    *d1 = ssse3_rotr32(_mm_xor_si128(*d1, *a1));
    *c0 = ssse3_blamka(*c0, *d0);
    *c1 = ssse3_blamka(*c1, *d1);
    *b0 = ssse3_rotr24(_mm_xor_si128(*b0, *c0));
    *b1 = ssse3_rotr24(_mm_xor_si128(*b1, *c1));
}

#[target_feature(enable = "ssse3")]
fn ssse3_g2(
    a0: &mut __m128i,
    b0: &mut __m128i,
    c0: &mut __m128i,
    d0: &mut __m128i,
    a1: &mut __m128i,
    b1: &mut __m128i,
    c1: &mut __m128i,
    d1: &mut __m128i,
) {
    *a0 = ssse3_blamka(*a0, *b0);
    *a1 = ssse3_blamka(*a1, *b1);
    *d0 = ssse3_rotr16(_mm_xor_si128(*d0, *a0));
    *d1 = ssse3_rotr16(_mm_xor_si128(*d1, *a1));
    *c0 = ssse3_blamka(*c0, *d0);
    *c1 = ssse3_blamka(*c1, *d1);
    *b0 = ssse3_rotr63(_mm_xor_si128(*b0, *c0));
    *b1 = ssse3_rotr63(_mm_xor_si128(*b1, *c1));
}

/// The reference's SSSE3 `DIAGONALIZE`, `alignr` by 8 bytes.
#[target_feature(enable = "ssse3")]
fn ssse3_diagonalize(
    b0: &mut __m128i,
    b1: &mut __m128i,
    c0: &mut __m128i,
    c1: &mut __m128i,
    d0: &mut __m128i,
    d1: &mut __m128i,
) {
    let t0 = _mm_alignr_epi8::<8>(*b1, *b0);
    let t1 = _mm_alignr_epi8::<8>(*b0, *b1);
    *b0 = t0;
    *b1 = t1;
    core::mem::swap(c0, c1);
    let t0 = _mm_alignr_epi8::<8>(*d1, *d0);
    let t1 = _mm_alignr_epi8::<8>(*d0, *d1);
    *d0 = t1;
    *d1 = t0;
}

/// The reference's SSSE3 `UNDIAGONALIZE`.
#[target_feature(enable = "ssse3")]
fn ssse3_undiagonalize(
    b0: &mut __m128i,
    b1: &mut __m128i,
    c0: &mut __m128i,
    c1: &mut __m128i,
    d0: &mut __m128i,
    d1: &mut __m128i,
) {
    let t0 = _mm_alignr_epi8::<8>(*b0, *b1);
    let t1 = _mm_alignr_epi8::<8>(*b1, *b0);
    *b0 = t0;
    *b1 = t1;
    core::mem::swap(c0, c1);
    let t0 = _mm_alignr_epi8::<8>(*d0, *d1);
    let t1 = _mm_alignr_epi8::<8>(*d1, *d0);
    *d0 = t1;
    *d1 = t0;
}

/// One `BLAKE2_ROUND` on the vectors at `(A0, A1, B0, B1, C0, C1, D0, D1)`.
#[target_feature(enable = "ssse3")]
#[expect(
    clippy::indexing_slicing,
    reason = "compress passes indices below 64 = state.len()"
)]
fn ssse3_round(state: &mut [__m128i; 64], at: [usize; 8]) {
    let [a0i, a1i, b0i, b1i, c0i, c1i, d0i, d1i] = at;
    let (mut a0, mut a1, mut b0, mut b1, mut c0, mut c1, mut d0, mut d1) = (
        state[a0i], state[a1i], state[b0i], state[b1i], state[c0i], state[c1i], state[d0i],
        state[d1i],
    );
    ssse3_g1(
        &mut a0, &mut b0, &mut c0, &mut d0, &mut a1, &mut b1, &mut c1, &mut d1,
    );
    ssse3_g2(
        &mut a0, &mut b0, &mut c0, &mut d0, &mut a1, &mut b1, &mut c1, &mut d1,
    );
    ssse3_diagonalize(&mut b0, &mut b1, &mut c0, &mut c1, &mut d0, &mut d1);
    ssse3_g1(
        &mut a0, &mut b0, &mut c0, &mut d0, &mut a1, &mut b1, &mut c1, &mut d1,
    );
    ssse3_g2(
        &mut a0, &mut b0, &mut c0, &mut d0, &mut a1, &mut b1, &mut c1, &mut d1,
    );
    ssse3_undiagonalize(&mut b0, &mut b1, &mut c0, &mut c1, &mut d0, &mut d1);
    state[a0i] = a0;
    state[a1i] = a1;
    state[b0i] = b0;
    state[b1i] = b1;
    state[c0i] = c0;
    state[c1i] = c1;
    state[d0i] = d0;
    state[d1i] = d1;
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::assert_matches_portable;
    use crate::low::x86_64::cpu::HaveSsse3;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveSsse3::check() else {
            crate::test::skipped("needs HaveSsse3");
            return;
        };
        // SAFETY: SSSE3 checked above.
        assert_matches_portable(|x, y, out| unsafe { compress(x, y, out) });
    }
}
