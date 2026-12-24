// Written for Graviola by Joe Birr-Pixton, 2026.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Keccak-f1600 and SLH-DSA's one-block SHAKE256 on eight states at once, one
//! in each 64-bit element of an AVX-512 vector.

use super::cpu::HaveAvx512Vl;
use super::sha3_keccak_lanes::{CONSTANTS, deinterleave, interleave, permute8};
#[cfg(feature = "slh-dsa")]
use super::sha3_keccak_lanes::{absorb8, digests8};

/// Computes Keccak-f1600 on the first `n` of the eight states in `a`, from
/// one to eight. With AVX-512, two or more run all eight at once, which on
/// Zen 5 costs less than one four-way AVX2 permutation; one runs alone, and
/// without AVX-512 they run as `generic::keccak8` runs them. The states past
/// `n` are left unspecified.
#[inline]
pub(crate) fn sha3_keccak_nof8_f1600(a: &mut [[u64; 25]; 8], n: usize, rc: &[u64; 24]) {
    match HaveAvx512Vl::check() {
        // SAFETY: `HaveAvx512Vl` proves AVX-512 F.
        Some(_) if n > 1 => unsafe { permute(a) },
        _ => crate::low::generic::keccak8::sha3_keccak_nof8_f1600(a, n, rc),
    }
}

/// All eight states at once.
#[target_feature(enable = "avx512f")]
fn permute(a: &mut [[u64; 25]; 8]) {
    let mut v = Lanes([[0; 8]; 25]);
    interleave(&mut v.0, a);
    permute8(&mut v.0, &CONSTANTS);
    deinterleave(a, &v.0);
}

/// The first `R` lanes of eight interleaved states, aligned so that no vector
/// crosses a cache line.
#[repr(C, align(64))]
pub(super) struct Lanes<const R: usize>(pub(super) [[u64; 8]; R]);

/// SHAKE256 of eight one-block inputs, each `inputs[j]`'s parts in turn, its
/// first 32 bytes to `out[j]`: SLH-DSA's F, H, and PRF. Each part is a
/// whole number of 64-bit words, the eight inputs' parts agree in length, and
/// they total under the rate.
#[cfg(feature = "slh-dsa")]
pub(crate) fn sha3_keccak8x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    out: &mut [[u8; 32]; 8],
    _: HaveAvx512Vl,
) {
    // SAFETY: `HaveAvx512Vl` proves AVX-512 F, with AVX2.
    unsafe { shake256(inputs, out) }
}

/// `sha3_keccak8x_shake256`, building the interleaved states from the inputs'
/// words, so only the digests are transposed.
//
// Holds no loop, which the translation `proofs/` reads takes in no function
// holding the inputs' borrowed slices.
#[cfg(feature = "slh-dsa")]
#[target_feature(enable = "avx2,avx512f")]
#[expect(
    clippy::indexing_slicing,
    reason = "the eight inputs' parts total under the rate's 17 words, so w < 17"
)]
fn shake256<const P: usize>(inputs: &[[&[u8]; P]; 8], out: &mut [[u8; 32]; 8]) {
    let mut a = Lanes([[0; 8]; 17]);
    let w = absorb(inputs, 0, &mut a.0, 0);
    // SHAKE's padding: its domain bits and first 1 after the input, and the
    // last bit of the rate.
    a.0[w] = [0x1F; 8];
    let [l0, l1, l2, l3, l4, l5, l6, l7] = a.0[16];
    a.0[16] = [
        l0 ^ LAST,
        l1 ^ LAST,
        l2 ^ LAST,
        l3 ^ LAST,
        l4 ^ LAST,
        l5 ^ LAST,
        l6 ^ LAST,
        l7 ^ LAST,
    ];
    absorb8(&mut a.0, &CONSTANTS);
    digests8(out, &a.0);
}

/// The last bit of the rate, in its last word.
#[cfg(feature = "slh-dsa")]
const LAST: u64 = 1 << 63;

/// Absorbs parts `p` onward of the eight inputs into `a` from word `w`, and
/// returns the word after them.
//
// Recursive rather than a loop, as `shake256` says; LLVM makes it a loop.
#[cfg(feature = "slh-dsa")]
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "p < P, and p + 1 <= P"
)]
fn absorb<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    p: usize,
    a: &mut [[u64; 8]; 17],
    w: usize,
) -> usize {
    if p < P {
        let w = part(
            a,
            w,
            inputs[0][p],
            inputs[1][p],
            inputs[2][p],
            inputs[3][p],
            inputs[4][p],
            inputs[5][p],
            inputs[6][p],
            inputs[7][p],
        );
        absorb(inputs, p + 1, a, w)
    } else {
        w
    }
}

/// Writes one part of each of the eight inputs to `a` from word `w`, and
/// returns the word after it.
//
// Eight slices rather than an array of them, which the translation `proofs/`
// reads takes in no function with a loop.
#[cfg(feature = "slh-dsa")]
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the eight parts agree in length, and with those before them total under the rate's 17 words, so w + k < 17"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "one part of each of the eight inputs"
)]
fn part(
    a: &mut [[u64; 8]; 17],
    w: usize,
    p0: &[u8],
    p1: &[u8],
    p2: &[u8],
    p3: &[u8],
    p4: &[u8],
    p5: &[u8],
    p6: &[u8],
    p7: &[u8],
) -> usize {
    let n = p0.len() / 8;
    let l0 = &p0.as_chunks::<8>().0[..n];
    let l1 = &p1.as_chunks::<8>().0[..n];
    let l2 = &p2.as_chunks::<8>().0[..n];
    let l3 = &p3.as_chunks::<8>().0[..n];
    let l4 = &p4.as_chunks::<8>().0[..n];
    let l5 = &p5.as_chunks::<8>().0[..n];
    let l6 = &p6.as_chunks::<8>().0[..n];
    let l7 = &p7.as_chunks::<8>().0[..n];
    for k in 0..n {
        a[w + k] = [
            u64::from_le_bytes(l0[k]),
            u64::from_le_bytes(l1[k]),
            u64::from_le_bytes(l2[k]),
            u64::from_le_bytes(l3[k]),
            u64::from_le_bytes(l4[k]),
            u64::from_le_bytes(l5[k]),
            u64::from_le_bytes(l6[k]),
            u64::from_le_bytes(l7[k]),
        ];
    }
    w + n
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
