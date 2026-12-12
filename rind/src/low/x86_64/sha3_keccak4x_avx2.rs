// Ported from XKCP's KeccakP-1600-times4-SIMD256.c, by the Keccak team
// (Guido Bertoni, Joan Daemen, Michaël Peeters, Gilles Van Assche, and Ronny
// Van Keer), under CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SLH-DSA's one-block SHAKE256 hashes, four at once with AVX2.
//!
//! A port of XKCP's `KeccakP1600times4_PermuteAll_24rounds`, the permutation
//! the SPHINCS+ team's AVX2 build runs, each of the 25 vectors holding one
//! lane of all four states, which it builds straight from the inputs' words
//! and whose first 32 bytes it writes out by a 4x4 transpose in registers,
//! as the C's SHAKE does. Compiled again
//! for AVX-512 VL, whose `vprolq` rotates in one instruction and whose 32
//! registers hold the state with few spills.
//!
//! It runs xors, and-nots, shifts, rotates, and byte shuffles, none of which
//! take time that depends on their values. `proofs/Rind/X86_64/Shake4xAvx2.lean`
//! proves both copies compute FIPS 202's SHAKE256.

use core::arch::x86_64::*;

use super::cpu::{HaveAvx2, HaveAvx512Vl};

/// SHAKE256 of four one-block inputs, each `inputs[j]`'s parts in turn, its
/// first 32 bytes to `out[j]`. Each part is a whole number of 64-bit words,
/// the four inputs' parts agree in length, and they total under the rate.
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    _: HaveAvx2,
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) {
    match HaveAvx512Vl::check() {
        // SAFETY: the token proves AVX-512 F and VL, with AVX2.
        Some(_) => unsafe { shake256_vl(inputs, rc, out) },
        // SAFETY: the token proves AVX2.
        None => unsafe { shake256(inputs, rc, out) },
    }
}

/// The 24 rounds on the 25 vectors in `$a`, in place: two a step, from `$a`
/// into `e` and back, all twelve written out as XKCP's C is. A macro, since a
/// function taking the vectors by reference keeps them in memory, and
/// `#[inline(always)]` is refused with `#[target_feature]`.
macro_rules! rounds {
    ($round:ident, $a:ident, $rc:ident) => {{
        // Unrolled, as the translation `proofs/` reads takes no loop in a
        // function holding borrowed slices.
        let mut c = [
            x5($a[0], $a[5], $a[10], $a[15], $a[20]),
            x5($a[1], $a[6], $a[11], $a[16], $a[21]),
            x5($a[2], $a[7], $a[12], $a[17], $a[22]),
            x5($a[3], $a[8], $a[13], $a[18], $a[23]),
            x5($a[4], $a[9], $a[14], $a[19], $a[24]),
        ];
        let mut e = [_mm256_setzero_si256(); 25];
        $round(&$a, &mut e, &mut c, $rc[0]);
        $round(&e, &mut $a, &mut c, $rc[1]);
        $round(&$a, &mut e, &mut c, $rc[2]);
        $round(&e, &mut $a, &mut c, $rc[3]);
        $round(&$a, &mut e, &mut c, $rc[4]);
        $round(&e, &mut $a, &mut c, $rc[5]);
        $round(&$a, &mut e, &mut c, $rc[6]);
        $round(&e, &mut $a, &mut c, $rc[7]);
        $round(&$a, &mut e, &mut c, $rc[8]);
        $round(&e, &mut $a, &mut c, $rc[9]);
        $round(&$a, &mut e, &mut c, $rc[10]);
        $round(&e, &mut $a, &mut c, $rc[11]);
        $round(&$a, &mut e, &mut c, $rc[12]);
        $round(&e, &mut $a, &mut c, $rc[13]);
        $round(&$a, &mut e, &mut c, $rc[14]);
        $round(&e, &mut $a, &mut c, $rc[15]);
        $round(&$a, &mut e, &mut c, $rc[16]);
        $round(&e, &mut $a, &mut c, $rc[17]);
        $round(&$a, &mut e, &mut c, $rc[18]);
        $round(&e, &mut $a, &mut c, $rc[19]);
        $round(&$a, &mut e, &mut c, $rc[20]);
        $round(&e, &mut $a, &mut c, $rc[21]);
        $round(&$a, &mut e, &mut c, $rc[22]);
        $round(&e, &mut $a, &mut c, $rc[23]);
    }};
}

/// Defines `$hash`, the four-way hash, and the round it runs,
/// for the target features `$features`, rotating with `$rol`. Each gets its
/// own copy, compiled for its features, since a routine compiled for fewer
/// cannot inline the AVX-512 VL rotation.
macro_rules! keccak4x {
    ($hash:ident, $round:ident, $rol:ident, $features:literal) => {
        /// `sha3_keccak4x_shake256`, building the vectors from the inputs'
        /// words as XKCP's four-way SHAKE builds its states, as `absorb`
        /// says. The digests leave by a transpose too.
        #[target_feature(enable = $features)]
        #[expect(
            clippy::indexing_slicing,
            reason = "the four inputs' parts total under the rate, so w < RATE_WORDS"
        )]
        fn $hash<const P: usize>(inputs: &[[&[u8]; P]; 4], rc: &[u64; 24], out: &mut [[u8; 32]; 4]) {
            // The rate's words, which `absorb` indexes at run time: `a`, which
            // the rounds index by constants only, then stays in registers.
            let mut b = [_mm256_setzero_si256(); RATE_WORDS];
            let w = absorb(inputs, 0, &mut b, 0);
            // SHAKE's padding: its domain bits and first 1 after the input,
            // and the last bit of the rate.
            b[w] = _mm256_set1_epi64x(0x1F);
            b[RATE_WORDS - 1] = _mm256_xor_si256(b[RATE_WORDS - 1], _mm256_set1_epi64x(i64::MIN));
            let z = _mm256_setzero_si256();
            #[rustfmt::skip]
            let mut a = [
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12],
                b[13], b[14], b[15], b[16], z, z, z, z, z, z, z, z,
            ];
            rounds!($round, a, rc);
            let t = transpose([a[0], a[1], a[2], a[3]]);
            store(&mut out[0], t[0]);
            store(&mut out[1], t[1]);
            store(&mut out[2], t[2]);
            store(&mut out[3], t[3]);
        }

        /// One round from `a` into `e`, lane `x + 5y` at index `x + 5y`, given
        /// θ's column parities `c` of `a`, which it replaces with those of `e`.
        /// Written out one row of `e` at a time, as XKCP's
        /// `thetaRhoPiChiIotaPrepareTheta`, so few vectors are live at once: θ's
        /// mix `d`; then for each row, the five lanes π moves there, each rotated
        /// by ρ's offset from FIPS 202, and χ across them, with ι on the first.
        /// Closures and loops would hide the AVX2 target feature or the constant
        /// rotations from the compiler, so nothing here is either.
        #[target_feature(enable = $features)]
        #[inline]
        #[rustfmt::skip]
        fn $round(a: &[__m256i; 25], e: &mut [__m256i; 25], c: &mut [__m256i; 5], rc: u64) {
        let (rho8, rho56) = (rho8(), rho56());
        let d0 = _mm256_xor_si256(c[4], $rol::<1, 63>(c[1]));
        let d1 = _mm256_xor_si256(c[0], $rol::<1, 63>(c[2]));
        let d2 = _mm256_xor_si256(c[1], $rol::<1, 63>(c[3]));
        let d3 = _mm256_xor_si256(c[2], $rol::<1, 63>(c[4]));
        let d4 = _mm256_xor_si256(c[3], $rol::<1, 63>(c[0]));
        *c = [_mm256_setzero_si256(); 5];
        let b0 = _mm256_xor_si256(a[0], d0);
        let b1 = $rol::<44, 20>(_mm256_xor_si256(a[6], d1));
        let b2 = $rol::<43, 21>(_mm256_xor_si256(a[12], d2));
        let b3 = $rol::<21, 43>(_mm256_xor_si256(a[18], d3));
        let b4 = $rol::<14, 50>(_mm256_xor_si256(a[24], d4));
        e[0] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        e[0] = _mm256_xor_si256(e[0], _mm256_set1_epi64x(rc as i64));
        c[0] = _mm256_xor_si256(c[0], e[0]);
        e[1] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[1]);
        e[2] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[2]);
        e[3] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[3]);
        e[4] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[4]);
        let b0 = $rol::<28, 36>(_mm256_xor_si256(a[3], d3));
        let b1 = $rol::<20, 44>(_mm256_xor_si256(a[9], d4));
        let b2 = $rol::<3, 61>(_mm256_xor_si256(a[10], d0));
        let b3 = $rol::<45, 19>(_mm256_xor_si256(a[16], d1));
        let b4 = $rol::<61, 3>(_mm256_xor_si256(a[22], d2));
        e[5] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[5]);
        e[6] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[6]);
        e[7] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[7]);
        e[8] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[8]);
        e[9] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[9]);
        let b0 = $rol::<1, 63>(_mm256_xor_si256(a[1], d1));
        let b1 = $rol::<6, 58>(_mm256_xor_si256(a[7], d2));
        let b2 = $rol::<25, 39>(_mm256_xor_si256(a[13], d3));
        let b3 = _mm256_shuffle_epi8(_mm256_xor_si256(a[19], d4), rho8);
        let b4 = $rol::<18, 46>(_mm256_xor_si256(a[20], d0));
        e[10] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[10]);
        e[11] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[11]);
        e[12] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[12]);
        e[13] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[13]);
        e[14] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[14]);
        let b0 = $rol::<27, 37>(_mm256_xor_si256(a[4], d4));
        let b1 = $rol::<36, 28>(_mm256_xor_si256(a[5], d0));
        let b2 = $rol::<10, 54>(_mm256_xor_si256(a[11], d1));
        let b3 = $rol::<15, 49>(_mm256_xor_si256(a[17], d2));
        let b4 = _mm256_shuffle_epi8(_mm256_xor_si256(a[23], d3), rho56);
        e[15] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[15]);
        e[16] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[16]);
        e[17] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[17]);
        e[18] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[18]);
        e[19] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[19]);
        let b0 = $rol::<62, 2>(_mm256_xor_si256(a[2], d2));
        let b1 = $rol::<55, 9>(_mm256_xor_si256(a[8], d3));
        let b2 = $rol::<39, 25>(_mm256_xor_si256(a[14], d4));
        let b3 = $rol::<41, 23>(_mm256_xor_si256(a[15], d0));
        let b4 = $rol::<2, 62>(_mm256_xor_si256(a[21], d1));
        e[20] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[20]);
        e[21] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[21]);
        e[22] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[22]);
        e[23] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[23]);
        e[24] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[24]);
        }
    };
}

keccak4x!(shake256, round, rol, "avx2");
keccak4x!(shake256_vl, round_vl, rol_vl, "avx2,avx512f,avx512vl");

/// SHAKE256's rate in 64-bit words.
const RATE_WORDS: usize = 17;

/// Absorbs parts `p` onward of the four inputs into `b` from word `w`, and
/// returns the word after them.
//
// Recursive rather than a loop, which the translation `proofs/` reads takes
// in no function holding the inputs' borrowed slices; LLVM makes it a loop.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "p < P, and p + 1 <= P"
)]
fn absorb<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    p: usize,
    b: &mut [__m256i; RATE_WORDS],
    w: usize,
) -> usize {
    if p < P {
        let w = part(b, w, inputs[0][p], inputs[1][p], inputs[2][p], inputs[3][p]);
        absorb(inputs, p + 1, b, w)
    } else {
        w
    }
}

/// Writes one part of each of the four inputs to `b` from word `w`, as
/// XKCP's four-way SHAKE builds its states: a part all four share, as
/// SLH-DSA's `PK.seed`, broadcast, four words of four lanes by a 4x4
/// transpose, and the rest by 64-bit loads; and returns the word after it.
//
// No closures or `copy_from_slice` here: they would not inline into the
// hash's target features, or would call `memcpy`.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the four parts agree in length, and with those before them total under the rate, so w + k < RATE_WORDS"
)]
fn part(
    b: &mut [__m256i; RATE_WORDS],
    w: usize,
    p0: &[u8],
    p1: &[u8],
    p2: &[u8],
    p3: &[u8],
) -> usize {
    let n = p0.len() / 8;
    let l0 = &p0.as_chunks::<8>().0[..n];
    let l1 = &p1.as_chunks::<8>().0[..n];
    let l2 = &p2.as_chunks::<8>().0[..n];
    let l3 = &p3.as_chunks::<8>().0[..n];
    let mut k = 0;
    if shared(l0, l1, l2, l3) {
        while k < n {
            b[w + k] = _mm256_set1_epi64x(i64::from_le_bytes(l0[k]));
            k += 1;
        }
    }
    while k + 4 <= n {
        let t = transpose([row(l0, k), row(l1, k), row(l2, k), row(l3, k)]);
        b[w + k] = t[0];
        b[w + k + 1] = t[1];
        b[w + k + 2] = t[2];
        b[w + k + 3] = t[3];
        k += 4;
    }
    while k < n {
        b[w + k] = _mm256_set_epi64x(
            i64::from_le_bytes(l3[k]),
            i64::from_le_bytes(l2[k]),
            i64::from_le_bytes(l1[k]),
            i64::from_le_bytes(l0[k]),
        );
        k += 1;
    }
    w + n
}

/// Whether the four lanes are one slice, as `PK.seed` is, so its words can
/// be broadcast.
//
// A pointer comparison, which `proofs/` models by hand.
fn shared(l0: &[[u8; 8]], l1: &[[u8; 8]], l2: &[[u8; 8]], l3: &[[u8; 8]]) -> bool {
    core::ptr::eq(l1, l0) && core::ptr::eq(l2, l0) && core::ptr::eq(l3, l0)
}

/// Words `k` to `k + 3` of `words`, word `k` in element 0.
//
// A load through a pointer, which `proofs/` models by hand: LLVM splits a
// vector built from the four words into 128-bit loads and blends.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "callers check k + 4 <= words.len()"
)]
#[target_feature(enable = "avx2")]
#[inline]
fn row(words: &[[u8; 8]], k: usize) -> __m256i {
    // SAFETY: the four words are 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_loadu_si256(words[k..k + 4].as_ptr().cast()) }
}

/// Writes `v`'s four 64-bit elements to `out`, element 0 first.
//
// The one store through a pointer, which `proofs/` models by hand; the
// eight-way `sha3_keccak8_f1600::shake256` stores its digests through it too.
#[target_feature(enable = "avx2")]
#[inline]
pub(super) fn store(out: &mut [u8; 32], v: __m256i) {
    // SAFETY: `out` is 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
}

/// The 4x4 transpose of 64-bit words: result `j` holds word `j` of each of
/// `v`, in order.
#[target_feature(enable = "avx2")]
#[inline]
fn transpose(v: [__m256i; 4]) -> [__m256i; 4] {
    let lo01 = _mm256_unpacklo_epi64(v[0], v[1]);
    let hi01 = _mm256_unpackhi_epi64(v[0], v[1]);
    let lo23 = _mm256_unpacklo_epi64(v[2], v[3]);
    let hi23 = _mm256_unpackhi_epi64(v[2], v[3]);
    [
        _mm256_permute2x128_si256::<0x20>(lo01, lo23),
        _mm256_permute2x128_si256::<0x20>(hi01, hi23),
        _mm256_permute2x128_si256::<0x31>(lo01, lo23),
        _mm256_permute2x128_si256::<0x31>(hi01, hi23),
    ]
}

/// The xor of five vectors.
#[target_feature(enable = "avx2")]
#[inline]
fn x5(a: __m256i, b: __m256i, c: __m256i, d: __m256i, e: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(_mm256_xor_si256(a, b), _mm256_xor_si256(c, d)),
        e,
    )
}

/// Each 64-bit lane of `v` rotated left by `L`, as shifts left by `L` and
/// right by `R`, its complement: Rust cannot compute `R` from `L` here.
#[target_feature(enable = "avx2")]
#[inline]
fn rol<const L: i32, const R: i32>(v: __m256i) -> __m256i {
    const { assert!(L + R == 64) };
    _mm256_or_si256(_mm256_slli_epi64::<L>(v), _mm256_srli_epi64::<R>(v))
}

/// `rol` as AVX-512 VL's one `vprolq`, where AVX2 takes three instructions.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
#[inline]
fn rol_vl<const L: i32, const R: i32>(v: __m256i) -> __m256i {
    _mm256_rol_epi64::<L>(v)
}

/// The byte shuffle rotating each lane left by 8, which XKCP uses in place
/// of two shifts.
#[target_feature(enable = "avx2")]
#[inline]
fn rho8() -> __m256i {
    _mm256_set_epi64x(
        0x1E1D1C1B1A19181F,
        0x1615141312111017,
        0x0E0D0C0B0A09080F,
        0x0605040302010007,
    )
}

/// The byte shuffle rotating each lane left by 56.
#[target_feature(enable = "avx2")]
#[inline]
fn rho56() -> __m256i {
    _mm256_set_epi64x(
        0x181F1E1D1C1B1A19,
        0x1017161514131211,
        0x080F0E0D0C0B0A09,
        0x0007060504030201,
    )
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    /// Four inputs of `parts` (byte lengths) from `bytes`, each lane its own.
    fn inputs(bytes: &[u8], parts: [usize; 3]) -> [[&[u8]; 3]; 4] {
        core::array::from_fn(|j| {
            let mut at = j * 200;
            parts.map(|len| {
                at += len;
                &bytes[at - len..at]
            })
        })
    }

    /// `inputs` with lane 0's first and last parts in every lane, as PRF
    /// passes the same `PK.seed` and `SK.seed` to each.
    fn shared(mut inputs: [[&[u8]; 3]; 4]) -> [[&[u8]; 3]; 4] {
        let [first, _, last] = inputs[0];
        for lane in &mut inputs {
            lane[0] = first;
            lane[2] = last;
        }
        inputs
    }

    /// SHAKE256's first 32 bytes of `input`, one state at a time.
    fn want(input: &[&[u8]; 3]) -> [u8; 32] {
        let mut block = [0u8; 136];
        let mut at = 0;
        for part in input {
            block[at..at + part.len()].copy_from_slice(part);
            at += part.len();
        }
        block[at] = 0x1F;
        block[135] |= 0x80;
        let mut state = [0u64; 25];
        for (word, bytes) in state.iter_mut().zip(block.as_chunks::<8>().0) {
            *word = u64::from_le_bytes(*bytes);
        }
        super::super::sha3_keccak_f1600::sha3_keccak_f1600(&mut state, &crate::mid::sha3::RC);
        core::array::from_fn(|i| state[i / 8].to_le_bytes()[i % 8])
    }

    // Each copy against four one-state permutations, directly, since a CPU
    // with AVX-512 VL runs only its own, at SLH-DSA's part sizes and the
    // edges of a block.
    #[test]
    fn matches_one_state_at_a_time() {
        if HaveAvx2::check().is_none() {
            crate::test::skipped("needs HaveAvx2");
            return;
        }
        let vl = HaveAvx512Vl::check().is_some();
        let bytes: [u8; 800] = core::array::from_fn(|i| {
            (i as u64).wrapping_mul(0x9e3779b97f4a7c15) as u8 ^ (i >> 8) as u8
        });
        for parts in [
            [16, 32, 16],
            [24, 32, 48],
            [32, 32, 64],
            [0, 0, 0],
            [8, 0, 0],
            [0, 0, 128],
            [64, 32, 32],
        ] {
            for inputs in [inputs(&bytes, parts), shared(inputs(&bytes, parts))] {
                let want = inputs.each_ref().map(want);
                let mut got = [[0u8; 32]; 4];
                // SAFETY: AVX2 was checked above.
                unsafe { shake256(&inputs, &crate::mid::sha3::RC, &mut got) };
                assert_eq!(got, want, "{parts:?}");
                if vl {
                    // Starts as the complement of each digest, so a lane the
                    // VL copy leaves unwritten fails.
                    let mut got = want.map(|d| d.map(|b| !b));
                    // SAFETY: AVX-512 F and VL were checked above.
                    unsafe { shake256_vl(&inputs, &crate::mid::sha3::RC, &mut got) };
                    assert_eq!(got, want, "{parts:?} VL");
                }
            }
        }
    }

    // What valgrind hides: the AVX-512 VL copy runs on secret blocks
    // (`shake256_xn` hashes SK.seed), so `admin/ct-sde` compares its traces
    // for two seeds. The AVX2 copy runs under ctgrind.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_keccak4x_vl() {
        use super::super::ct_sde;
        assert!(HaveAvx512Vl::check().is_some(), "AVX-512 VL");
        let mut x = ct_sde::seed();
        let bytes: [u8; 800] = core::array::from_fn(|_| {
            x = x.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(1);
            (x >> 56) as u8
        });
        // F's and H's own lanes, and PRF's shared seeds, which it broadcasts.
        let inputs = [
            inputs(&bytes, [16, 32, 16]),
            shared(inputs(&bytes, [16, 32, 16])),
        ];
        // Returned, so `traced`'s `black_box` keeps every digest's stores
        // and the permutations feeding them between its marks.
        ct_sde::traced(|| {
            inputs.each_ref().map(|inputs| {
                let mut out = [[0u8; 32]; 4];
                // SAFETY: AVX-512 F and VL were checked above.
                unsafe { shake256_vl(inputs, &crate::mid::sha3::RC, &mut out) };
                out
            })
        });
    }
}
