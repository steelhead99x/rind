// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM's polynomial arithmetic in natural coefficient order, for armv7 and
//! x86_64 CPUs without AVX2: a Rust port of mlkem-native's portable C
//! (`poly.c`, `poly_k.c`, `compress.c`, and `sampling.c`, as aws-lc
//! 5ed12cce0fd4453f2f63300d44325ed14f845d6f vendors it), whose contracts
//! s2n-bignum's routines share. mlkem-native's CBMC proofs of its C do not
//! cover this port; `proofs/Rind/X86_64/MlKemPortable*.lean` prove it against
//! FIPS 203 over Aeneas's translation, and rind's tests check it against
//! s2n-bignum's AVX2 routines.
//!
//! Coefficient arithmetic wraps: the bounds rule out overflow, and a debug
//! build's overflow check would branch on secret values. Loops are counted,
//! not zipped or chunked: the proof is about Aeneas's translation, which takes
//! no iterator adapter. The NTT's layers group their counted loops so that
//! LLVM vectorizes them as well as it did the zipped ones (see `ntt_layer`).

use super::mlkem::{MlkemMulCache, MlkemPoly};

const Q: i16 = 3329;

/// mlkem-native's `mlk_zetas`: powers of 17, bit-reversed, in Montgomery form.
const ZETAS: [i16; 128] = [
    -1044, -758, -359, -1517, 1493, 1422, 287, 202, -171, 622, 1577, 182, 962, -1202, -1474, 1468,
    573, -1325, 264, 383, -829, 1458, -1602, -130, -681, 1017, 732, 608, -1542, 411, -205, -1571,
    1223, 652, -552, 1015, -1293, 1491, -282, -1544, 516, -8, -320, -666, -1618, -1162, 126, 1469,
    -853, -90, -271, 830, 107, -1421, -247, -951, -398, 961, -1508, -725, 448, -1065, 677, -1275,
    -1103, 430, 555, 843, -1251, 871, 1550, 105, 422, 587, 177, -235, -291, -460, 1574, 1653, -246,
    778, 1159, -147, -777, 1483, -602, 1119, -1590, 644, -872, 349, 418, 329, -156, -75, 817, 1097,
    603, 610, 1322, -1285, -1465, 384, -1215, -136, 1218, -1335, -874, 220, -1187, -1659, -1185,
    -1530, -1278, 794, -1510, -854, -870, 478, -108, -308, 996, 991, 958, -1460, 1522, 1628,
];

/// `a * 2^-16 mod q`, with `|result| < q` for `|a| < 2^15 * q`.
#[inline(always)]
fn montgomery_reduce(a: i32) -> i16 {
    const QINV: u16 = 62209; // q^-1 mod 2^16
    let t = (a as u16).wrapping_mul(QINV) as i16;
    (a.wrapping_sub((t as i32).wrapping_mul(Q as i32)) >> 16) as i16
}

/// `a * b * 2^-16 mod q`, with `|result| < q` for `|b| <= q / 2`.
#[inline(always)]
fn fqmul(a: i16, b: i16) -> i16 {
    montgomery_reduce((a as i32).wrapping_mul(b as i32))
}

/// `a mod q`, with `|result| <= q / 2`.
#[inline(always)]
fn barrett_reduce(a: i16) -> i16 {
    const MAGIC: i32 = 20159; // round(2^26 / q)
    let t = MAGIC.wrapping_mul(a as i32).wrapping_add(1 << 25) >> 26;
    a.wrapping_sub((t as i16).wrapping_mul(Q))
}

/// One forward layer of the NTT: the butterflies of each block of `2 * len`
/// coefficients, from root index `k`, `chunk` coefficients at a time and
/// within a block `tile` butterflies at a time.
///
/// The NTT calls it with constants, which LLVM unrolls into straight-line code
/// it then vectorizes. `chunk` keeps the outer loop below the 16 iterations
/// at which LLVM's loop vectorizer would vectorize across blocks, which
/// gathers and scatters each coefficient, and `tile` keeps a long block's
/// butterflies in runs it vectorizes well.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "len and tile are powers of two with tile <= len <= 128, and chunk a multiple of 2 * len dividing 256, so every block lies in [0, 256), j + len < start + 2 * len <= 256, and k counts the 128 / len blocks from k, ending at most at 128 = ZETAS.len()"
)]
fn ntt_layer(r: &mut MlkemPoly, k: usize, len: usize, chunk: usize, tile: usize) {
    let mut k = k;
    let mut c = 0;
    while c < 256 {
        let mut start = c;
        while start < c + chunk {
            let zeta = ZETAS[k];
            k += 1;
            let mut j0 = start;
            while j0 < start + len {
                for j in j0..j0 + tile {
                    let t = fqmul(r.0[j + len], zeta);
                    r.0[j + len] = r.0[j].wrapping_sub(t);
                    r.0[j] = r.0[j].wrapping_add(t);
                }
                j0 += tile;
            }
            start += 2 * len;
        }
        c += chunk;
    }
}

/// Forward number-theoretic transform from ML-KEM, in natural order: seven
/// layers, each `chunk` and `tile` measured fastest on x86_64 without AVX2.
pub(crate) fn mlkem_ntt(r: &mut MlkemPoly) {
    ntt_layer(r, 1, 128, 256, 16);
    ntt_layer(r, 2, 64, 128, 16);
    ntt_layer(r, 4, 32, 64, 16);
    ntt_layer(r, 8, 16, 32, 16);
    ntt_layer(r, 16, 8, 32, 8);
    ntt_layer(r, 32, 4, 32, 4);
    ntt_layer(r, 64, 2, 32, 2);
}

/// One inverse layer of the NTT, as `ntt_layer`, from root index `k` down.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "blocks and tiles as ntt_layer; k starts with 128 / len <= k < 128 = ZETAS.len() and counts the 128 / len blocks down, so every lookup is in bounds and k ends at least at 0"
)]
fn intt_layer(r: &mut MlkemPoly, k: usize, len: usize, chunk: usize, tile: usize) {
    let mut k = k;
    let mut c = 0;
    while c < 256 {
        let mut start = c;
        while start < c + chunk {
            let zeta = ZETAS[k];
            k -= 1;
            let mut j0 = start;
            while j0 < start + len {
                for j in j0..j0 + tile {
                    let t = r.0[j];
                    r.0[j] = barrett_reduce(t.wrapping_add(r.0[j + len]));
                    r.0[j + len] = fqmul(r.0[j + len].wrapping_sub(t), zeta);
                }
                j0 += tile;
            }
            start += 2 * len;
        }
        c += chunk;
    }
}

/// Inverse number-theoretic transform from ML-KEM, in natural order, mapping
/// the result into the Montgomery domain: seven layers, as `mlkem_ntt`.
pub(crate) fn mlkem_intt(r: &mut MlkemPoly) {
    const F: i16 = 1441; // 2^32 / 128 mod q
    for x in r.0.iter_mut() {
        *x = fqmul(*x, F);
    }
    intt_layer(r, 127, 2, 32, 2);
    intt_layer(r, 63, 4, 32, 4);
    intt_layer(r, 31, 8, 32, 8);
    intt_layer(r, 15, 16, 32, 16);
    intt_layer(r, 7, 32, 64, 16);
    intt_layer(r, 3, 64, 128, 16);
    intt_layer(r, 1, 128, 256, 16);
}

/// Precompute the mulcache data for a polynomial in the NTT domain.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 64, so 64 + i < 128 = ZETAS.len(), 2 * i + 1 < 128, and 4 * i + 3 < 256"
)]
pub(crate) fn mlkem_mulcache_compute(x: &mut MlkemMulCache, a: &MlkemPoly) {
    for i in 0..64 {
        let zeta = ZETAS[64 + i];
        x.0[2 * i] = fqmul(a.0[4 * i + 1], zeta);
        x.0[2 * i + 1] = fqmul(a.0[4 * i + 3], zeta.wrapping_neg());
    }
}

/// Scalar product of 2-element polynomial vectors in the NTT domain, with
/// the mulcache `bt` of `b`.
pub(crate) fn mlkem_basemul_k2(
    r: &mut MlkemPoly,
    a: &[MlkemPoly; 2],
    b: &[MlkemPoly; 2],
    bt: &[MlkemMulCache; 2],
) {
    basemul(r, a, b, bt);
}

/// Scalar product of 3-element polynomial vectors in the NTT domain, with
/// the mulcache `bt` of `b`.
pub(crate) fn mlkem_basemul_k3(
    r: &mut MlkemPoly,
    a: &[MlkemPoly; 3],
    b: &[MlkemPoly; 3],
    bt: &[MlkemMulCache; 3],
) {
    basemul(r, a, b, bt);
}

/// Scalar product of 4-element polynomial vectors in the NTT domain, with
/// the mulcache `bt` of `b`.
pub(crate) fn mlkem_basemul_k4(
    r: &mut MlkemPoly,
    a: &[MlkemPoly; 4],
    b: &[MlkemPoly; 4],
    bt: &[MlkemMulCache; 4],
) {
    basemul(r, a, b, bt);
}

/// Scalar product of `K`-element polynomial vectors: mlkem-native's
/// `polyvec_basemul_acc_montgomery_cached`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 128, so 2 * i + 1 < 256, a polynomial's length, and i < 128, a mulcache's, and k < K"
)]
fn basemul<const K: usize>(
    r: &mut MlkemPoly,
    a: &[MlkemPoly; K],
    b: &[MlkemPoly; K],
    bt: &[MlkemMulCache; K],
) {
    for i in 0..128 {
        let mut t0 = 0i32;
        let mut t1 = 0i32;
        for k in 0..K {
            let (a0, a1) = (a[k].0[2 * i] as i32, a[k].0[2 * i + 1] as i32);
            let (b0, b1) = (b[k].0[2 * i] as i32, b[k].0[2 * i + 1] as i32);
            t0 = t0
                .wrapping_add(a1.wrapping_mul(bt[k].0[i] as i32))
                .wrapping_add(a0.wrapping_mul(b0));
            t1 = t1
                .wrapping_add(a0.wrapping_mul(b1))
                .wrapping_add(a1.wrapping_mul(b0));
        }
        r.0[2 * i] = montgomery_reduce(t0);
        r.0[2 * i + 1] = montgomery_reduce(t1);
    }
}

/// Canonical reduction of polynomial coefficients for ML-KEM, to `0..q`.
pub(crate) fn mlkem_reduce(r: &mut MlkemPoly) {
    for x in r.0.iter_mut() {
        let t = barrett_reduce(*x);
        // The mask is hidden so the conditional add cannot become a branch on
        // the coefficient, as in `mldsa_poly::negative_mask`.
        *x = t.wrapping_add(crate::low::ct::opaque(t >> 15) & Q);
    }
}

/// Conversion of ML-KEM polynomial coefficients to Montgomery form.
pub(crate) fn mlkem_tomont(r: &mut MlkemPoly) {
    const F: i16 = 1353; // 2^32 mod q
    for x in r.0.iter_mut() {
        *x = fqmul(*x, F);
    }
}

/// Pack ML-KEM polynomial coefficients as 12-bit numbers.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 128, so 3 * i + 2 < 384 and 2 * i + 1 < 256"
)]
pub(crate) fn mlkem_tobytes(r: &mut [u8; 384], a: &MlkemPoly) {
    for i in 0..128 {
        let (t0, t1) = (a.0[2 * i] as u16, a.0[2 * i + 1] as u16);
        r[3 * i] = t0 as u8;
        r[3 * i + 1] = ((t0 >> 8) | (t1 << 4)) as u8;
        r[3 * i + 2] = (t1 >> 4) as u8;
    }
}

/// Rejection sampling of SHAKE128 bytes `input` into coefficients below q,
/// returning how many of `r` were written. Its time depends on which
/// candidates are rejected, which is public: the bytes expand the public
/// seed `rho`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "the loop runs while ctr < 256 = r.len() and pos + 3 <= input.len(), and the second write checks ctr first, so each index is in bounds"
)]
pub(crate) fn mlkem_rej_uniform_vartime(r: &mut MlkemPoly, input: &[u8]) -> u64 {
    let mut ctr = 0;
    let mut pos = 0;
    while ctr < 256 && pos + 3 <= input.len() {
        let (b0, b1, b2) = (input[pos], input[pos + 1], input[pos + 2]);
        let v0 = (b0 as i16 | ((b1 as i16) << 8)) & 0xfff;
        let v1 = ((b1 >> 4) as i16 | ((b2 as i16) << 4)) & 0xfff;
        if v0 < Q {
            r.0[ctr] = v0;
            ctr += 1;
        }
        if ctr < 256 && v1 < Q {
            r.0[ctr] = v1;
            ctr += 1;
        }
        pos += 3;
    }
    ctr as u64
}
