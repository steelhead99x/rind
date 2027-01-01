// Copyright (c) The mldsa-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-DSA's polynomial arithmetic in natural coefficient order, for the
//! portable backend and x86_64 CPUs without AVX2: a Rust port of mldsa-native v2.0.0's portable C
//! (`poly.c`, `poly_kl.c`, `reduce.h`, and `rounding.h`), whose contracts
//! s2n-bignum's routines share. mldsa-native's CBMC proofs of its C do not
//! cover this port: rind's tests check it against s2n-bignum's AVX2 and Neon
//! routines. Lean proves the counted loops against the AVX2 contracts in
//! `proofs/Rind/X86_64/MlDsaPortable{,Ntt}.lean`.
//!
//! Coefficient arithmetic wraps: the bounds rule out overflow, and a debug
//! build's overflow check would branch on secret values.

use crate::low;

/// A polynomial's coefficients, aligned for the vector routines.
#[derive(Clone, Copy, Debug)]
#[repr(C, align(32))]
pub(crate) struct MldsaPoly(pub(crate) [i32; 256]);

impl MldsaPoly {
    pub(crate) const ZERO: Self = Self([0; 256]);
}

// SAFETY: integers only.
unsafe impl low::Zeroable for MldsaPoly {}

/// `polys` as the `L` polynomials s2n-bignum's multiply-accumulate routines
/// read back to back.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[expect(
    clippy::expect_used,
    reason = "callers dispatch on polys.len(), passing it as L"
)]
pub(crate) fn rows<const L: usize>(polys: &[MldsaPoly]) -> &[MldsaPoly; L] {
    polys
        .try_into()
        .expect("callers dispatch on polys.len(), passing it as L")
}

pub(crate) const Q: i32 = 8380417;
const GAMMA2_88: i32 = (Q - 1) / 88;
const GAMMA2_32: i32 = (Q - 1) / 32;

/// mldsa-native's `mld_zetas`: powers of 1753, bit-reversed, in Montgomery
/// form.
const ZETAS: [i32; 256] = [
    0, 25847, -2608894, -518909, 237124, -777960, -876248, 466468, 1826347, 2353451, -359251,
    -2091905, 3119733, -2884855, 3111497, 2680103, 2725464, 1024112, -1079900, 3585928, -549488,
    -1119584, 2619752, -2108549, -2118186, -3859737, -1399561, -3277672, 1757237, -19422, 4010497,
    280005, 2706023, 95776, 3077325, 3530437, -1661693, -3592148, -2537516, 3915439, -3861115,
    -3043716, 3574422, -2867647, 3539968, -300467, 2348700, -539299, -1699267, -1643818, 3505694,
    -3821735, 3507263, -2140649, -1600420, 3699596, 811944, 531354, 954230, 3881043, 3900724,
    -2556880, 2071892, -2797779, -3930395, -1528703, -3677745, -3041255, -1452451, 3475950,
    2176455, -1585221, -1257611, 1939314, -4083598, -1000202, -3190144, -3157330, -3632928, 126922,
    3412210, -983419, 2147896, 2715295, -2967645, -3693493, -411027, -2477047, -671102, -1228525,
    -22981, -1308169, -381987, 1349076, 1852771, -1430430, -3343383, 264944, 508951, 3097992,
    44288, -1100098, 904516, 3958618, -3724342, -8578, 1653064, -3249728, 2389356, -210977, 759969,
    -1316856, 189548, -3553272, 3159746, -1851402, -2409325, -177440, 1315589, 1341330, 1285669,
    -1584928, -812732, -1439742, -3019102, -3881060, -3628969, 3839961, 2091667, 3407706, 2316500,
    3817976, -3342478, 2244091, -2446433, -3562462, 266997, 2434439, -1235728, 3513181, -3520352,
    -3759364, -1197226, -3193378, 900702, 1859098, 909542, 819034, 495491, -1613174, -43260,
    -522500, -655327, -3122442, 2031748, 3207046, -3556995, -525098, -768622, -3595838, 342297,
    286988, -2437823, 4108315, 3437287, -3342277, 1735879, 203044, 2842341, 2691481, -2590150,
    1265009, 4055324, 1247620, 2486353, 1595974, -3767016, 1250494, 2635921, -3548272, -2994039,
    1869119, 1903435, -1050970, -1333058, 1237275, -3318210, -1430225, -451100, 1312455, 3306115,
    -1962642, -1279661, 1917081, -2546312, -1374803, 1500165, 777191, 2235880, 3406031, -542412,
    -2831860, -1671176, -1846953, -2584293, -3724270, 594136, -3776993, -2013608, 2432395, 2454455,
    -164721, 1957272, 3369112, 185531, -1207385, -3183426, 162844, 1616392, 3014001, 810149,
    1652634, -3694233, -1799107, -3038916, 3523897, 3866901, 269760, 2213111, -975884, 1717735,
    472078, -426683, 1723600, -1803090, 1910376, -1667432, -1104333, -260646, -3833893, -2939036,
    -2235985, -420899, -2286327, 183443, -976891, 1612842, -3545687, -554416, 3919660, -48306,
    -1362209, 3937738, 1400424, -846154, 1976782,
];

/// `a * 2^-32 mod q`, with `|result| < q` for `|a| < 2^31 * q`.
#[inline(always)]
fn montgomery_reduce(a: i64) -> i32 {
    const QINV: u32 = 58728449; // q^-1 mod 2^32
    let t = (a as u32).wrapping_mul(QINV) as i32;
    (a.wrapping_sub((t as i64).wrapping_mul(Q as i64)) >> 32) as i32
}

/// `a * b * 2^-32 mod q`.
#[inline(always)]
fn fqmul(a: i32, b: i32) -> i32 {
    montgomery_reduce((a as i64).wrapping_mul(b as i64))
}

/// All ones when `a` is negative, else zero, hidden so the compiler cannot
/// turn the select it feeds into a branch on the coefficient.
#[inline(always)]
fn negative_mask(a: i32) -> i32 {
    low::ct::opaque(a >> 31)
}

/// FIPS 204 Algorithms 41 and 42. The inverse subtracts in reverse order
/// to absorb the minus sign on its root.
#[inline(always)]
fn butterfly(lo: i32, hi: i32, zeta: i32, inverse: bool) -> (i32, i32) {
    if inverse {
        (lo.wrapping_add(hi), fqmul(hi.wrapping_sub(lo), zeta))
    } else {
        let t = fqmul(hi, zeta);
        (lo.wrapping_add(t), lo.wrapping_sub(t))
    }
}

/// Each layer uses roots in [blocks, 2 * blocks), backwards for the
/// inverse. Constant lengths let LLVM vectorize the counted loops.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "blocks * 2 * len = 256, so j + len < start + 2 * len <= 256 and 1 <= k < 2 * blocks <= 256"
)]
fn ntt_layer(a: &mut MldsaPoly, blocks: usize, len: usize, inverse: bool) {
    let mut b = 0;
    while b < blocks {
        let k = if inverse {
            2 * blocks - 1 - b
        } else {
            blocks + b
        };
        let zeta = ZETAS[k];
        let start = b * (2 * len);
        let mut j = start;
        while j < start + len {
            let (lo, hi) = butterfly(a.0[j], a.0[j + len], zeta, inverse);
            a.0[j] = lo;
            a.0[j + len] = hi;
            j += 1;
        }
        b += 1;
    }
}

/// Forward NTT: coefficients bounded by `q` map to ones bounded by `9q`, in
/// bit-reversed order.
pub(crate) fn mldsa_ntt(a: &mut MldsaPoly) {
    ntt_layer(a, 1, 128, false);
    ntt_layer(a, 2, 64, false);
    ntt_layer(a, 4, 32, false);
    ntt_layer(a, 8, 16, false);
    ntt_layer(a, 16, 8, false);
    ntt_layer(a, 32, 4, false);
    ntt_layer(a, 64, 2, false);
    ntt_layer(a, 128, 1, false);
}

/// Inverse NTT, multiplying by the Montgomery factor `2^32`: coefficients
/// bounded by `q` map to ones bounded by `q`.
#[expect(
    clippy::indexing_slicing,
    reason = "j < 256, the length of the polynomial"
)]
pub(crate) fn mldsa_intt(a: &mut MldsaPoly) {
    // mont^2 / 256
    const F: i32 = 41978;
    ntt_layer(a, 128, 1, true);
    ntt_layer(a, 64, 2, true);
    ntt_layer(a, 32, 4, true);
    ntt_layer(a, 16, 8, true);
    ntt_layer(a, 8, 16, true);
    ntt_layer(a, 4, 32, true);
    ntt_layer(a, 2, 64, true);
    ntt_layer(a, 1, 128, true);
    for j in 0..256 {
        a.0[j] = fqmul(a.0[j], F);
    }
}

/// Permutes NTT-domain coefficients into the order the forward transform
/// produces. Natural order needs nothing.
pub(crate) fn mldsa_nttunpack(_a: &mut MldsaPoly) {}

/// `c = a * b * 2^-32` coefficient-wise, for `|a|, |b| < 9q`, giving `|c| < q`.
#[expect(
    clippy::indexing_slicing,
    reason = "j < 256, the length of each polynomial"
)]
pub(crate) fn mldsa_pointwise(c: &mut MldsaPoly, a: &MldsaPoly, b: &MldsaPoly) {
    for j in 0..256 {
        c.0[j] = fqmul(a.0[j], b.0[j]);
    }
}

/// `c = sum(a[i] * b[i]) * 2^-32` coefficient-wise, for `|a| < q` and
/// `|b| < 9q`, giving `|c| < q`.
#[expect(
    clippy::indexing_slicing,
    reason = "j < 256, the length of c and of each polynomial, and k < a.len() = b.len()"
)]
pub(crate) fn mldsa_pointwise_acc(c: &mut MldsaPoly, a: &[MldsaPoly], b: &[MldsaPoly]) {
    assert_eq!(a.len(), b.len());
    for j in 0..256 {
        let mut t = 0i64;
        for k in 0..a.len() {
            t = t.wrapping_add((a[k].0[j] as i64).wrapping_mul(b[k].0[j] as i64));
        }
        c.0[j] = montgomery_reduce(t);
    }
}

/// Reduces each coefficient to `[-6283009, 6283008]`, for coefficients at most
/// `2^31 - 2^22 - 1`.
// By index, as aarch64's proof of it, about Aeneas's translation, needs.
#[expect(clippy::indexing_slicing, reason = "j < 256, the length of a")]
pub(crate) fn mldsa_reduce(a: &mut MldsaPoly) {
    for j in 0..a.0.len() {
        let t = a.0[j].wrapping_add(1 << 22) >> 23;
        a.0[j] = a.0[j].wrapping_sub(t.wrapping_mul(Q));
    }
}

/// Adds `q` to each negative coefficient, mapping `(-q, q)` to `[0, q)`.
#[expect(clippy::indexing_slicing, reason = "j < 256, the length of a")]
pub(crate) fn mldsa_caddq(a: &mut MldsaPoly) {
    for j in 0..256 {
        a.0[j] = a.0[j].wrapping_add(negative_mask(a.0[j]) & Q);
    }
}

/// 1 if any coefficient's magnitude is at least `bound`, else 0. Its time
/// does not depend on the coefficients.
#[expect(clippy::indexing_slicing, reason = "j < 256, the length of a")]
pub(crate) fn mldsa_chknorm(a: &MldsaPoly, bound: u64) -> u64 {
    let bound = bound as i32;
    let mut t = 0;
    for j in 0..256 {
        let c = a.0[j];
        let m = negative_mask(c);
        let abs = (c ^ m).wrapping_sub(m);
        t |= negative_mask(bound.wrapping_sub(1).wrapping_sub(abs));
    }
    (t & 1) as u64
}

/// Splits each coefficient `a` of `a0`, in `[0, q)`, into `a1 * 2 * gamma2 + a0`
/// with `-gamma2 < a0 <= gamma2`, except that `a1 = (q - 1) / (2 * gamma2)`
/// becomes `a1 = 0` with `a0` lowered by `q`.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "j < 256, the length of a1 and a0; GAMMA2 is (q - 1) / 32 or (q - 1) / 88, so 2 * GAMMA2 < q fits in i32"
)]
fn decompose<const GAMMA2: i32>(a1: &mut [i32; 256], a0: &mut [i32; 256]) {
    for j in 0..256 {
        let a = a0[j];
        let mut r1 = a.wrapping_add(127) >> 7;
        if GAMMA2 == GAMMA2_32 {
            r1 = r1.wrapping_mul(1025).wrapping_add(1 << 21) >> 22;
            r1 &= 15;
        } else {
            r1 = r1.wrapping_mul(11275).wrapping_add(1 << 23) >> 24;
            // `r1` is known to be small here, so the compiler would read the
            // sign of `43 - r1` as the compare `r1 > 43`, a branch where no
            // conditional move exists; hiding `r1` keeps it a subtraction.
            r1 &= !negative_mask(43i32.wrapping_sub(low::ct::opaque(r1)));
        }
        let mut r0 = a.wrapping_sub(r1.wrapping_mul(2 * GAMMA2));
        r0 = r0.wrapping_sub(negative_mask(((Q - 1) / 2).wrapping_sub(r0)) & Q);
        a1[j] = r1;
        a0[j] = r0;
    }
}

/// [`decompose`] for `gamma2 = (q - 1) / 32`.
pub(crate) fn mldsa_decompose_32(a1: &mut MldsaPoly, a0: &mut MldsaPoly) {
    decompose::<GAMMA2_32>(&mut a1.0, &mut a0.0);
}

/// [`decompose`] for `gamma2 = (q - 1) / 88`.
pub(crate) fn mldsa_decompose_88(a1: &mut MldsaPoly, a0: &mut MldsaPoly) {
    decompose::<GAMMA2_88>(&mut a1.0, &mut a0.0);
}

/// Replaces each coefficient of `a`, in `[0, q)`, with its high part
/// corrected by the hint bit in `h`. Verification calls this on public
/// values alone.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "j < 256, the length of a, a1, and h; decompose leaves a1 in [0, 15] or [0, 43], so a1 + 1 and a1 - 1 fit in i32"
)]
fn use_hint<const GAMMA2: i32>(a: &mut [i32; 256], h: &[i32; 256]) {
    let mut a1 = [0; 256];
    decompose::<GAMMA2>(&mut a1, a);
    for j in 0..256 {
        let (a0, a1) = (a[j], a1[j]);
        a[j] = match (h[j] != 0, a0 > 0) {
            (false, _) => a1,
            (true, up) if GAMMA2 == GAMMA2_32 => (a1 + if up { 1 } else { -1 }) & 15,
            (true, true) => {
                if a1 == 43 {
                    0
                } else {
                    a1 + 1
                }
            }
            (true, false) => {
                if a1 == 0 {
                    43
                } else {
                    a1 - 1
                }
            }
        };
    }
}

/// [`use_hint`] for `gamma2 = (q - 1) / 32`.
pub(crate) fn mldsa_poly_use_hint_32(a: &mut MldsaPoly, h: &MldsaPoly) {
    use_hint::<GAMMA2_32>(&mut a.0, &h.0);
}

/// [`use_hint`] for `gamma2 = (q - 1) / 88`.
pub(crate) fn mldsa_poly_use_hint_88(a: &mut MldsaPoly, h: &MldsaPoly) {
    use_hint::<GAMMA2_88>(&mut a.0, &h.0);
}

/// Unpacks 18-bit fields `t` into `2^17 - t`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 64, so 4 * i + 3 < 256 = r.len() and 9 * i + 8 < 576 = b.len()"
)]
pub(crate) fn mldsa_polyz_unpack_17(r: &mut MldsaPoly, b: &[u8; 576]) {
    const GAMMA1: i32 = 1 << 17;
    for i in 0..64 {
        let b0 = b[9 * i] as i32;
        let b1 = b[9 * i + 1] as i32;
        let b2 = b[9 * i + 2] as i32;
        let b3 = b[9 * i + 3] as i32;
        let b4 = b[9 * i + 4] as i32;
        let b5 = b[9 * i + 5] as i32;
        let b6 = b[9 * i + 6] as i32;
        let b7 = b[9 * i + 7] as i32;
        let b8 = b[9 * i + 8] as i32;
        r.0[4 * i] = GAMMA1.wrapping_sub((b0 | (b1 << 8) | (b2 << 16)) & 0x3ffff);
        r.0[4 * i + 1] = GAMMA1.wrapping_sub(((b2 >> 2) | (b3 << 6) | (b4 << 14)) & 0x3ffff);
        r.0[4 * i + 2] = GAMMA1.wrapping_sub(((b4 >> 4) | (b5 << 4) | (b6 << 12)) & 0x3ffff);
        r.0[4 * i + 3] = GAMMA1.wrapping_sub(((b6 >> 6) | (b7 << 2) | (b8 << 10)) & 0x3ffff);
    }
}

/// Unpacks 20-bit fields `t` into `2^19 - t`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 128, so 2 * i + 1 < 256 = r.len() and 5 * i + 4 < 640 = b.len()"
)]
pub(crate) fn mldsa_polyz_unpack_19(r: &mut MldsaPoly, b: &[u8; 640]) {
    const GAMMA1: i32 = 1 << 19;
    for i in 0..128 {
        let b0 = b[5 * i] as i32;
        let b1 = b[5 * i + 1] as i32;
        let b2 = b[5 * i + 2] as i32;
        let b3 = b[5 * i + 3] as i32;
        let b4 = b[5 * i + 4] as i32;
        r.0[2 * i] = GAMMA1.wrapping_sub((b0 | (b1 << 8) | (b2 << 16)) & 0xfffff);
        r.0[2 * i + 1] = GAMMA1.wrapping_sub((b2 >> 4) | (b3 << 4) | (b4 << 12));
    }
}

// The rejection samplers loop by index, with no break, as their proofs,
// about Aeneas's translation, need.

/// Fills `r[offset..]` with the 23-bit candidates in `buf` that are below
/// `q`, returning how many of `r` are now written. Its time depends on which
/// candidates are rejected, which is public: the bytes expand the public
/// seed `rho`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i + 2 < buf.len() and ctr < 256 = r.len() at each read and write, and i and ctr stay below them"
)]
pub(crate) fn mldsa_rej_uniform_vartime(r: &mut MldsaPoly, offset: usize, buf: &[u8]) -> usize {
    let mut ctr = offset;
    let mut i = 0;
    while ctr < r.0.len() && i + 3 <= buf.len() {
        let t = (i32::from(buf[i]) | (i32::from(buf[i + 1]) << 8) | (i32::from(buf[i + 2]) << 16))
            & 0x7fffff;
        if t < Q {
            r.0[ctr] = t;
            ctr += 1;
        }
        i += 3;
    }
    ctr
}

/// Fills `r[offset..]` from the nibbles of `buf`, accepting those below
/// `2 * ETA + 1`, or 15 for `ETA = 2`, mapped by [`eta_map`], returning how
/// many of `r` are now written.
///
/// Which nibbles are rejected is public, as FIPS 204 allows: the accepted
/// values are independent of it.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < buf.len() at each read, and each write is guarded by ctr < r.len() = 256, so ctr stays at most 256"
)]
fn rej_eta<const ETA: u32>(r: &mut [i32; 256], offset: usize, buf: &[u8]) -> usize {
    let bound = if ETA == 2 { 15 } else { 9 };
    let mut ctr = offset;
    let mut i = 0;
    while ctr < r.len() && i < buf.len() {
        let (lo, hi) = (u32::from(buf[i] & 0x0f), u32::from(buf[i] >> 4));
        if low::ct::into_public(below(lo, bound)) == 1 {
            r[ctr] = eta_map::<ETA>(lo);
            ctr += 1;
        }
        if ctr < r.len() && low::ct::into_public(below(hi, bound)) == 1 {
            r[ctr] = eta_map::<ETA>(hi);
            ctr += 1;
        }
        i += 1;
    }
    ctr
}

/// 1 if `t < bound`, else 0, for `t` and `bound` below 2^31, as the sign of a
/// hidden difference: a comparison would be a branch on `t` before it is
/// revealed, where the CPU has no conditional move.
#[inline(always)]
fn below(t: u32, bound: u32) -> u32 {
    low::ct::opaque(t.wrapping_sub(bound)) >> 31
}

/// `ETA - t`, or for `ETA = 2`, `2 - (t mod 5)`, for an accepted nibble `t`.
#[inline(always)]
fn eta_map<const ETA: u32>(t: u32) -> i32 {
    if ETA == 2 {
        // t mod 5, for t < 15
        let t = t.wrapping_sub((205u32.wrapping_mul(t) >> 10).wrapping_mul(5));
        2i32.wrapping_sub(t as i32)
    } else {
        4i32.wrapping_sub(t as i32)
    }
}

/// [`rej_eta`] for `eta = 2`.
pub(crate) fn mldsa_rej_uniform_eta2_vartime(
    r: &mut MldsaPoly,
    offset: usize,
    buf: &[u8],
) -> usize {
    rej_eta::<2>(&mut r.0, offset, buf)
}

/// [`rej_eta`] for `eta = 4`.
pub(crate) fn mldsa_rej_uniform_eta4_vartime(
    r: &mut MldsaPoly,
    offset: usize,
    buf: &[u8],
) -> usize {
    rej_eta::<4>(&mut r.0, offset, buf)
}

// The tests call each routine through `low::`, so every backend checks the one
// it runs; where that is this port's own, as aarch64's `mldsa_nttunpack` and
// `mldsa_reduce` are, the path is redundant.
#[cfg(test)]
#[allow(
    clippy::allow_attributes,
    unused_qualifications,
    reason = "calls each routine through `low::`, even where that is this module's own"
)]
mod tests {
    //! Checks the backend's routines, which are s2n-bignum's where it has
    //! them, against this port.

    use MldsaPoly as Poly;

    use super::*;

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            // xorshift64*
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545f4914f6cdd1d)
        }

        /// Uniform in `(-bound, bound)`.
        fn signed(&mut self, bound: i32) -> i32 {
            (self.next() % (2 * bound as u64 - 1)) as i32 - (bound - 1)
        }

        fn poly(&mut self, bound: i32) -> Poly {
            Poly(core::array::from_fn(|_| self.signed(bound)))
        }

        fn bytes<const N: usize>(&mut self) -> [u8; N] {
            core::array::from_fn(|_| self.next() as u8)
        }
    }

    fn canonical(a: &[i32; 256]) -> [i32; 256] {
        a.map(|c| c.rem_euclid(Q))
    }

    /// The backend's order for natural-order NTT-domain `a`.
    fn unpacked(a: &Poly) -> Poly {
        let mut a = *a;
        low::mldsa_nttunpack(&mut a);
        a
    }

    fn bounded(a: &[i32; 256], bound: i32) -> bool {
        a.iter().all(|c| c.abs() < bound)
    }

    /// The port's own contracts, which `backend_matches_port` cannot check
    /// where the backend runs the port.
    #[test]
    fn port_meets_contracts() {
        let mut rng = Rng(0x0fed_cba9_8765_4321);
        let mut a = Poly(core::array::from_fn(|_| (rng.next() as i32) >> 1));
        a.0[0] = i32::MAX - (1 << 22);
        a.0[1] = i32::MIN;
        let want = canonical(&a.0);
        mldsa_reduce(&mut a);
        assert_eq!(canonical(&a.0), want);
        assert!(a.0.iter().all(|c| (-6283009..=6283008).contains(c)));

        for check in [mldsa_chknorm, low::mldsa_chknorm] {
            for bound in [1, 1 << 17, (Q - 1) / 2] {
                for c in [bound - 1, bound, -(bound - 1), -bound] {
                    let mut a = Poly::ZERO;
                    a.0[255] = c;
                    assert_eq!(
                        check(&a, bound as u64),
                        u64::from(c.abs() >= bound),
                        "chknorm {c} against {bound}"
                    );
                }
            }
        }
    }

    #[test]
    fn backend_matches_port() {
        let mut rng = Rng(0x0123_4567_89ab_cdef);
        for round in 0..64 {
            let x = rng.poly(Q);

            let mut want = x;
            mldsa_ntt(&mut want);
            let mut got = x;
            low::mldsa_ntt(&mut got);
            assert_eq!(
                canonical(&got.0),
                canonical(&unpacked(&want).0),
                "ntt, round {round}"
            );
            assert!(bounded(&got.0, 9 * Q), "ntt bound, round {round}");

            let mut want = x;
            mldsa_intt(&mut want);
            let mut got = unpacked(&x);
            low::mldsa_intt(&mut got);
            assert_eq!(canonical(&got.0), canonical(&want.0), "intt, round {round}");
            assert!(bounded(&got.0, Q), "intt bound, round {round}");

            let a = rng.poly(9 * Q);
            let b = rng.poly(9 * Q);
            let mut want = Poly([0; 256]);
            mldsa_pointwise(&mut want, &a, &b);
            let mut got = Poly([0; 256]);
            low::mldsa_pointwise(&mut got, &a, &b);
            assert_eq!(
                canonical(&got.0),
                canonical(&want.0),
                "pointwise, round {round}"
            );
            assert!(bounded(&got.0, Q), "pointwise bound, round {round}");

            fn acc<const L: usize>(rng: &mut Rng, round: usize) {
                let a: [Poly; L] = core::array::from_fn(|_| rng.poly(Q));
                let b: [Poly; L] = core::array::from_fn(|_| rng.poly(9 * Q));
                let mut want = Poly([0; 256]);
                mldsa_pointwise_acc(&mut want, &a, &b);
                let mut got = Poly([0; 256]);
                low::mldsa_pointwise_acc(&mut got, &a, &b);
                assert_eq!(
                    canonical(&got.0),
                    canonical(&want.0),
                    "acc l{L}, round {round}"
                );
                assert!(bounded(&got.0, Q), "acc l{L} bound, round {round}");
            }
            acc::<4>(&mut rng, round);
            acc::<5>(&mut rng, round);
            acc::<7>(&mut rng, round);

            // Inputs within reduce's bound, and caddq's.
            let r = Poly(core::array::from_fn(|_| (rng.next() as i32) >> 1));
            let mut want = r;
            mldsa_reduce(&mut want);
            let mut got = r;
            low::mldsa_reduce(&mut got);
            assert_eq!(got.0, want.0, "reduce, round {round}");

            let mut want = x;
            mldsa_caddq(&mut want);
            let mut got = x;
            low::mldsa_caddq(&mut got);
            assert_eq!(got.0, want.0, "caddq, round {round}");

            let small = rng.poly(1 << 20);
            for bound in [1, 2, 1 << 17, (1 << 19) - 1, 1 << 20, (Q - 1) / 2] {
                assert_eq!(
                    low::mldsa_chknorm(&small, bound as u64),
                    mldsa_chknorm(&small, bound as u64),
                    "chknorm {bound}, round {round}"
                );
            }

            let canon = Poly(canonical(&x.0));
            let hints = Poly(core::array::from_fn(|_| (rng.next() & 1) as i32));
            type Decompose = fn(&mut Poly, &mut Poly);
            type UseHint = fn(&mut Poly, &Poly);
            let ops: [(&str, Decompose, Decompose, UseHint, UseHint); 2] = [
                (
                    "32",
                    low::mldsa_decompose_32,
                    mldsa_decompose_32,
                    low::mldsa_poly_use_hint_32,
                    mldsa_poly_use_hint_32,
                ),
                (
                    "88",
                    low::mldsa_decompose_88,
                    mldsa_decompose_88,
                    low::mldsa_poly_use_hint_88,
                    mldsa_poly_use_hint_88,
                ),
            ];
            for (name, decompose, decompose_port, use_hint, use_hint_port) in ops {
                let (mut want1, mut want0) = (Poly([0; 256]), canon);
                decompose_port(&mut want1, &mut want0);
                let (mut got1, mut got0) = (Poly([0; 256]), canon);
                decompose(&mut got1, &mut got0);
                assert_eq!(
                    (got1.0, got0.0),
                    (want1.0, want0.0),
                    "decompose {name}, round {round}"
                );

                let mut want = canon;
                use_hint_port(&mut want, &hints);
                let mut got = canon;
                use_hint(&mut got, &hints);
                assert_eq!(got.0, want.0, "use_hint {name}, round {round}");
            }

            let b = rng.bytes::<576>();
            let (mut want, mut got) = (Poly([0; 256]), Poly([0; 256]));
            mldsa_polyz_unpack_17(&mut want, &b);
            low::mldsa_polyz_unpack_17(&mut got, &b);
            assert_eq!(got.0, want.0, "polyz_unpack_17, round {round}");

            let b = rng.bytes::<640>();
            let (mut want, mut got) = (Poly([0; 256]), Poly([0; 256]));
            mldsa_polyz_unpack_19(&mut want, &b);
            low::mldsa_polyz_unpack_19(&mut got, &b);
            assert_eq!(got.0, want.0, "polyz_unpack_19, round {round}");

            type Sample = fn(&mut Poly, usize, &[u8]) -> usize;
            let ops: [(&str, Sample, Sample, usize); 4] = [
                (
                    "uniform",
                    low::mldsa_rej_uniform_vartime,
                    mldsa_rej_uniform_vartime,
                    840,
                ),
                (
                    "uniform block",
                    low::mldsa_rej_uniform_vartime,
                    mldsa_rej_uniform_vartime,
                    168,
                ),
                (
                    "eta2",
                    low::mldsa_rej_uniform_eta2_vartime,
                    mldsa_rej_uniform_eta2_vartime,
                    136,
                ),
                (
                    "eta4",
                    low::mldsa_rej_uniform_eta4_vartime,
                    mldsa_rej_uniform_eta4_vartime,
                    272,
                ),
            ];
            let buf = rng.bytes::<840>();
            for (name, sample, sample_port, len) in ops {
                let (mut want, mut got) = (Poly([0; 256]), Poly([0; 256]));
                let n_want = sample_port(&mut want, 0, &buf[..len]);
                let n_got = sample(&mut got, 0, &buf[..len]);
                // The eta samplers return secret coefficients.
                low::ct::public_slice(&mut got.0);
                assert_eq!(
                    (n_got, &got.0[..n_got]),
                    (n_want, &want.0[..n_want]),
                    "rej {name}, round {round}"
                );

                // Continuing from an offset, as when the first squeeze falls
                // short.
                let n_want = sample_port(&mut want, n_want, &buf[..len]);
                let n_got = sample(&mut got, n_got, &buf[..len]);
                low::ct::public_slice(&mut got.0);
                assert_eq!(
                    (n_got, got.0),
                    (n_want, want.0),
                    "rej {name} continued, round {round}"
                );
            }
        }
    }

    /// Random bytes are rejected one time in a thousand, so this drives each
    /// accept and reject pattern through each group of four candidates, with
    /// the groups around it all kept or all rejected.
    #[test]
    fn rej_uniform_masks_match_port() {
        const KEPT: [u32; 4] = [0, 1, 0x1234, Q as u32 - 1];
        const REJECTED: [u32; 4] = [Q as u32, Q as u32 + 1, 0x7ff0ff, 0x7fffff];

        let mut buf = [0; 840];
        for case in 0..128 {
            let (mask, group, rest) = (case & 15, (case >> 4) & 3, case >> 6);
            for (i, bytes) in buf.as_chunks_mut::<3>().0.iter_mut().enumerate() {
                let kept = if i / 4 % 4 == group {
                    (mask >> (i % 4)) & 1 == 1
                } else {
                    rest == 1
                };
                let from = if kept { KEPT } else { REJECTED };
                // The samplers ignore the top bit, so it must not decide.
                let candidate = from[(i / 16 + i) % 4] | (((i as u32 / 5) & 1) << 23);
                bytes.copy_from_slice(&candidate.to_le_bytes()[..3]);
            }
            for len in (0..=buf.len()).step_by(24) {
                let (mut want, mut got) = (Poly([0; 256]), Poly([0; 256]));
                let n_want = mldsa_rej_uniform_vartime(&mut want, 0, &buf[..len]);
                let n_got = low::mldsa_rej_uniform_vartime(&mut got, 0, &buf[..len]);
                assert_eq!(
                    (n_got, &got.0[..n_got]),
                    (n_want, &want.0[..n_want]),
                    "mask {mask:#06b} in group {group}, rest {rest}, {len} bytes"
                );
            }
        }
    }
}
