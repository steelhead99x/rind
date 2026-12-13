// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The s2n-bignum routines `low::PosInt` uses that multiply, with their
//! contracts, in portable Rust over limbs of the width the parent module
//! picks, and the portable backend's Montgomery multiplication and squaring,
//! which armv7 runs aws-lc's assembly for.
//!
//! A limb is half of `Wide`, so its products are one multiply instruction,
//! or two for a 64-bit limb's low and high halves: 32-bit limbs where a 64
//! by 64-bit product's high half would be a library call, and 64-bit ones
//! where the CPU has that instruction, for a quarter of the products.
//!
//! Each runs in time that depends only on its lengths, and its modulus's
//! width in `bignum_montifier`, never on its values: loops run a count fixed
//! by those, and selects are masks. Arithmetic on values wraps, though the
//! bounds rule out overflow, since a debug build's overflow check would
//! branch on them.
//!
//! The algorithms are the textbook ones, each stated with its bound where
//! it is defined: Montgomery multiplication by Koç, Acar, and Kaliski's CIOS
//! method, and Montgomery reduction (HAC 14.32) of a square formed with
//! each cross product once (HAC 14.16). From `SEPARATE` limbs,
//! multiplication forms the whole product and reduces it as squaring does,
//! and from `KARATSUBA_MUL` and `KARATSUBA_SQR` limbs, products and
//! squares split by Karatsuba's method (Knuth, TAOCP 4.3.3), as aws-lc's C
//! does. Their loops add two rows a pass, in two carry chains, where one
//! chain's latency would bound them, forming a block of each pass's products
//! before the chains that add them.
//!
//! The crossovers are where each measured faster on x86_64 at both limb
//! widths, and are the same in limbs for both.

// Loops index rather than iterate or zip, which Aeneas cannot translate, so
// `proofs/` can prove them.
#![allow(
    clippy::needless_range_loop,
    reason = "Aeneas cannot translate iterators or zips, and proofs/ proves these loops"
)]

use super::super::bignum::{MAX_WORDS, nonzero, select, word};
use super::{Limb, Wide, join, limbs};
use crate::low::ct;

/// Limbs in a 64-bit word.
const PER_WORD: usize = (u64::BITS / Limb::BITS) as usize;

/// The limbs of `mul_add2`'s block, which forms its products before the chains
/// that add them: eight at 32 bits, four at 64.
const BLOCK: usize = if Limb::BITS == 32 { 8 } else { 4 };

/// `MAX_WORDS` in limbs.
const MAX_LIMBS: usize = MAX_WORDS * PER_WORD;

/// The fewest limbs Montgomery multiplication forms the product of before
/// reducing it, below which CIOS's interleaving runs faster.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
const SEPARATE: usize = 16;

/// The fewest limbs a product splits by Karatsuba's method.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
const KARATSUBA_MUL: usize = 32;

/// The fewest limbs a square splits by Karatsuba's method, above a
/// product's, as the schoolbook square forms half the products.
const KARATSUBA_SQR: usize = 64;

/// Karatsuba's scratch for `MAX_LIMBS`: each split of `n` limbs into a low
/// half of `h = ceil(n / 2)` takes at most `4h` and its halves' scratch,
/// which sums to below `4n` and four limbs a level.
const SCRATCH: usize = 4 * MAX_LIMBS + 64;

/// Compute "montification" constant z := 2^{128k} mod m
///
/// Input m[k]; output z[k]; temporary buffer t[>=k]
///
/// For an odd m above one, as Montgomery multiplication needs. `_t` is
/// s2n-bignum's scratch space, which this does not need. Its time also
/// depends on, and so reveals, m's width in limbs, as aws-lc's reveals its
/// width in bits: an RSA key's encoding gives its primes' widths.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "m is odd, above one, and at most MAX_WORDS words, so 1 <= n <= MAX_LIMBS, top < n, 2 * n fits square, and Limb::BITS * n <= 8192"
)]
pub(crate) fn bignum_montifier(z: &mut [u64], m: &[u64], _t: &mut [u64]) {
    let mut m_limbs = [0; MAX_LIMBS];
    let m = limbs(m, &mut m_limbs);
    let n = m.len();
    let n0 = neg_inverse(m[0]);

    // 2^(bt) for m's top nonzero limb t, with b bits a limb, is below m, as
    // m is odd and above one. Doubling it (b(n - t) + 1) times gives
    // 2^(bn + 1) mod m, which is 2 in Montgomery form. Squaring 2^e there
    // gives 2^2e, and doubling 2^(e + 1), so squaring and doubling by the
    // bits of bn below its top one raise it to 2^bn, whose Montgomery form
    // 2^2bn is the montifier.
    let mut top = 0;
    for (i, limb) in m.iter().enumerate() {
        top = select(nonzero(u64::from(*limb)), i as u64, top);
    }
    let top = ct::into_public(top) as usize;
    let mut r = [0; MAX_LIMBS];
    let r = &mut r[..n];
    r[top] = 1;
    for _ in 0..=Limb::BITS as usize * (n - top) {
        mod_double(r, m);
    }
    let e = Limb::BITS as usize * n;
    let mut square = [0; MAX_LIMBS * 2];
    for bit in (0..e.ilog2()).rev() {
        mont_sqr_limbs(&mut square[..2 * n], r, m, n0);
        r.copy_from_slice(&square[n..2 * n]);
        if e >> bit & 1 == 1 {
            mod_double(r, m);
        }
    }
    join(r, z);
}

/// Montgomery reduce, z := (x' / 2^{64p}) MOD m
///
/// Inputs x[n], m[k], p; output z[k]
///
/// Does a := (x' / 2^{64p}) mod m where x' = x if n <= p + k and in general
/// is the lowest (p+k) digits of x, assuming x' <= 2^{64p} * m. That is,
/// p-fold Montgomery reduction w.r.t. a k-digit modulus m giving a k-digit
/// answer.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "PosInt passes p as m's length, at most MAX_WORDS words, so p + m.len() <= 2 * MAX_LIMBS; PER_WORD is 1 or 2; m is odd, so not empty"
)]
pub(crate) fn bignum_montredc(z: &mut [u64], x: &[u64], m: &[u64], p: u64) {
    let mut m_limbs = [0; MAX_LIMBS];
    let m = limbs(m, &mut m_limbs);
    let p = p as usize * PER_WORD;
    let mut t = [0; MAX_LIMBS * 2];
    let t = &mut t[..p + m.len()];
    for (i, t) in t.iter_mut().enumerate() {
        *t = (word(x, i / PER_WORD) >> (Limb::BITS as usize * (i % PER_WORD))) as Limb;
    }
    redc(t, m, neg_inverse(m[0]));
    join(&t[p..], z);
}

/// Multiply z := x * y
///
/// Inputs x[m], y[n]; output z[k]
///
/// Truncates the result in general unless k >= m + n
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "x and y are at most MAX_WORDS words each, so i + n < x.len() + y.len() <= 2 * MAX_LIMBS = product.len()"
)]
pub(crate) fn bignum_mul(z: &mut [u64], x: &[u64], y: &[u64]) {
    let (mut x_limbs, mut y_limbs) = ([0; MAX_LIMBS], [0; MAX_LIMBS]);
    let (x, y) = (limbs(x, &mut x_limbs), limbs(y, &mut y_limbs));
    let n = y.len();
    let mut product = [0; MAX_LIMBS * 2];
    for (i, x) in x.iter().enumerate() {
        product[i + n] = mul_add(&mut product[i..i + n], y, *x) as Limb;
    }
    z.fill(0);
    join(&product, z);
}

/// `z = x * y / 2^(64k) mod m`, for `x` and `y` below the odd `m`, where `k`
/// is the length of each and `n0` is `-m^-1 mod 2^64`.
///
/// HACL*'s verified `Hacl_Bignum` has this, but its Rust allocates scratch
/// for each call and frees it unwiped, though RSA's private operations put
/// their secrets there.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "m is at most MAX_WORDS words, so n <= MAX_LIMBS and n + 2 and 2 * n fit t"
)]
pub(crate) fn mont_mul(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64) {
    let k = m.len();
    assert!(k >= 1 && z.len() == k && x.len() == k && y.len() == k);
    let (mut x_limbs, mut y_limbs, mut m_limbs) = ([0; MAX_LIMBS], [0; MAX_LIMBS], [0; MAX_LIMBS]);
    let (x, y, m) = (
        limbs(x, &mut x_limbs),
        limbs(y, &mut y_limbs),
        limbs(m, &mut m_limbs),
    );
    let n = m.len();
    // The low limb of `-m^-1 mod 2^64` is `-m^-1` mod a limb.
    let n0 = n0 as Limb;
    if n < SEPARATE {
        let mut t = [0; MAX_LIMBS + 2];
        mont_mul_limbs(&mut t[..n + 2], x, y, m, n0);
        join(&t, z);
    } else {
        // x * y is below m^2, so below 2^bn * m.
        let mut t = [0; MAX_LIMBS * 2];
        let t = &mut t[..2 * n];
        // The limb count is public, so this branch leaks nothing.
        if n < KARATSUBA_MUL {
            let mut none = [0; 0];
            mul_limbs(t, x, y, &mut none);
        } else {
            mul_limbs(t, x, y, &mut [0; SCRATCH]);
        }
        redc(t, m, n0);
        join(&t[n..], z);
    }
}

/// `z = x^2 / 2^(64k) mod m`, as [`mont_mul`] takes them.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "m is at most MAX_WORDS words, so n <= MAX_LIMBS and 2 * n fits t"
)]
pub(crate) fn mont_sqr(z: &mut [u64], x: &[u64], m: &[u64], n0: u64) {
    let k = m.len();
    assert!(k >= 1 && z.len() == k && x.len() == k);
    let (mut x_limbs, mut m_limbs) = ([0; MAX_LIMBS], [0; MAX_LIMBS]);
    let (x, m) = (limbs(x, &mut x_limbs), limbs(m, &mut m_limbs));
    let n = m.len();
    let mut t = [0; MAX_LIMBS * 2];
    mont_sqr_limbs(&mut t[..2 * n], x, m, n0 as Limb);
    join(&t[n..2 * n], z);
}

/// `t[..n] := x * y / 2^bn mod m`, for `x` and `y` below the odd `m`, each
/// `n` limbs of `b` bits, where `t` is `n + 2` zero limbs and `n0` is
/// `-m^-1 mod 2^b`.
///
/// Koç, Acar, and Kaliski's CIOS method: each step adds `x[i] * y` to `t`,
/// then the multiple of `m` that clears its lowest limb, shifting `t` down a
/// limb as it adds, which keeps `t` below 2m.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "t is n + 2 limbs and x is n, for n = m.len() >= 1, so i < n, and n - 1 and n + 1 index t"
)]
fn mont_mul_limbs(t: &mut [Limb], x: &[Limb], y: &[Limb], m: &[Limb], n0: Limb) {
    let n = m.len();
    for i in 0..n {
        let sum = Wide::from(t[n]).wrapping_add(mul_add(&mut t[..n], y, x[i]));
        t[n] = sum as Limb;
        t[n + 1] = (sum >> Limb::BITS) as Limb;

        let u = t[0].wrapping_mul(n0);
        let carry = add_shift(t, m, u);
        let sum = Wide::from(t[n]).wrapping_add(carry);
        t[n - 1] = sum as Limb;
        t[n] = t[n + 1].wrapping_add((sum >> Limb::BITS) as Limb);
    }
    let below = cmp_lt_limbs(&t[..n], m);
    let keep = Limb::wrapping_sub(0, t[n] | (below ^ 1));
    sub_limbs_masked(&mut t[..n], m, keep);
}

/// `t[..n] := (t[..n] + u m) / 2^b`, for the `u` that makes the sum's low
/// limb zero, returning the carry out of the top limb.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "t is at least m.len() >= 1 limbs, so 1 <= j < m.len() indexes both, and j - 1 indexes t"
)]
fn add_shift(t: &mut [Limb], m: &[Limb], u: Limb) -> Wide {
    let s = mul_add_limb(u, m[0], t[0], 0);
    // Zero by the choice of `u`, and written over below.
    t[0] = s as Limb;
    let mut carry = (s >> Limb::BITS) as Limb;
    for j in 1..m.len() {
        let s = mul_add_limb(u, m[j], t[j], Wide::from(carry));
        t[j - 1] = s as Limb;
        carry = (s >> Limb::BITS) as Limb;
    }
    Wide::from(carry)
}

/// `t[n..] := x^2 / 2^bn mod m`, for `x` below the odd `m`, each `n` limbs
/// of `b` bits, where `t` is `2n` limbs and `n0` is `-m^-1 mod 2^b`.
fn mont_sqr_limbs(t: &mut [Limb], x: &[Limb], m: &[Limb], n0: Limb) {
    if x.len() < KARATSUBA_SQR {
        let mut none = [0; 0];
        sqr_limbs(t, x, &mut none);
    } else {
        sqr_limbs(t, x, &mut [0; SCRATCH]);
    }
    // x^2 is below m^2, so below 2^bn * m.
    redc(t, m, n0);
}

/// `z := x * y`, for `x` and `y` of `n` limbs and `z` of `2n`.
///
/// From `KARATSUBA_MUL` limbs, it splits each at `h = ceil(n / 2)` limbs, as
/// `x1 2^bh + x0`, and forms three products of `h` limbs or fewer in place of
/// four: `x0 y0`, `x1 y1`, and `|x0 - x1| |y1 - y0|`, which `add_middle`
/// adds to or subtracts from the first two by the sign of `(x0 - x1)(y1 -
/// y0)`, giving `x0 y1 + x1 y0`. `scratch` holds the differences and their
/// product, and what the halves need.
#[cfg(any(
    rind_backend = "portable",
    all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "z holds 2n limbs and y n, for n <= MAX_LIMBS; in the pair loop i + 1 < n, so i + n + 1 < 2n"
)]
fn mul_limbs(z: &mut [Limb], x: &[Limb], y: &[Limb], scratch: &mut [Limb]) {
    let n = x.len();
    let z = &mut z[..2 * n];
    if n < KARATSUBA_MUL {
        z.fill(0);
        for j in 0..n / 2 {
            let i = 2 * j;
            let rest = mul_add2(&mut z[i..i + n], y, x[i], x[i + 1], 0);
            z[i + n] = rest as Limb;
            z[i + n + 1] = (rest >> Limb::BITS) as Limb;
        }
        if n % 2 == 1 {
            z[2 * n - 1] = mul_add(&mut z[n - 1..2 * n - 1], y, x[n - 1]) as Limb;
        }
        return;
    }
    let h = n.div_ceil(2);
    let (dx, rest) = scratch.split_at_mut(h);
    let (dy, rest) = rest.split_at_mut(h);
    let (d, rest) = rest.split_at_mut(2 * h);
    let ((x0, x1), (y0, y1)) = (x.split_at(h), y.split_at(h));
    let negative = abs_diff(dx, x0, x1) ^ abs_diff(dy, y1, y0);
    mul_limbs(d, dx, dy, rest);
    let (z0, z2) = z.split_at_mut(2 * h);
    mul_limbs(z0, x0, y0, rest);
    mul_limbs(z2, x1, y1, rest);
    add_middle(z, d, h, negative);
}

/// `z := x^2`, for `x` of `n` limbs and `z` of `2n`.
///
/// Below `KARATSUBA_SQR` limbs, it takes each product of two different limbs
/// once, doubled, plus the square of each limb: n(n + 1) / 2 products where
/// a multiplication takes n^2. From there it splits as `mul_limbs` does,
/// into `x0^2`, `x1^2`, and `(x0 - x1)^2`, which is always subtracted.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "z holds 2n limbs, for n <= MAX_LIMBS; in the pair loop i + 2 <= n, so 2 * i + 2 <= i + n and i + n + 1 < 2n; in the squares loop 2 * i + 1 < 2n"
)]
fn sqr_limbs(z: &mut [Limb], x: &[Limb], scratch: &mut [Limb]) {
    let n = x.len();
    let z = &mut z[..2 * n];
    if n < KARATSUBA_SQR {
        // Each pair of rows, x[i] and x[i + 1] times the limbs above them.
        z.fill(0);
        for j in 0..n / 2 {
            let i = 2 * j;
            let s = mul_add_limb(x[i], x[i + 1], z[2 * i + 1], 0);
            z[2 * i + 1] = s as Limb;
            let rest = mul_add2(
                &mut z[2 * i + 2..i + n],
                &x[i + 2..],
                x[i],
                x[i + 1],
                s >> Limb::BITS,
            );
            z[i + n] = rest as Limb;
            z[i + n + 1] = (rest >> Limb::BITS) as Limb;
        }

        // The products sum to below x^2 / 2, so doubling them cannot
        // overflow.
        let mut out = 0;
        for i in 0..2 * n {
            let next = z[i] >> (Limb::BITS - 1);
            z[i] = z[i] << 1 | out;
            out = next;
        }

        let mut carry = 0;
        for i in 0..n {
            let s = mul_add_limb(x[i], x[i], z[2 * i], carry);
            z[2 * i] = s as Limb;
            let s = Wide::from(z[2 * i + 1]).wrapping_add(s >> Limb::BITS);
            z[2 * i + 1] = s as Limb;
            carry = s >> Limb::BITS;
        }
        return;
    }
    let h = n.div_ceil(2);
    let (dx, rest) = scratch.split_at_mut(h);
    let (d, rest) = rest.split_at_mut(2 * h);
    let (x0, x1) = x.split_at(h);
    abs_diff(dx, x0, x1);
    sqr_limbs(d, dx, rest);
    let (z0, z2) = z.split_at_mut(2 * h);
    sqr_limbs(z0, x0, rest);
    sqr_limbs(z2, x1, rest);
    add_middle(z, d, h, 1);
}

/// `z := |x - y|` over `z`'s length, which `x` and `y` fit, returning one
/// where `x < y` and zero otherwise.
#[expect(clippy::indexing_slicing, reason = "i < z.len() in both loops")]
fn abs_diff(z: &mut [Limb], x: &[Limb], y: &[Limb]) -> Limb {
    let mut borrow = 0;
    for i in 0..z.len() {
        let x = x.get(i).copied().unwrap_or(0);
        let y = y.get(i).copied().unwrap_or(0);
        (z[i], borrow) = sub_borrow(x, y, borrow);
    }
    let borrow = ct::opaque(borrow);
    // x - y wrapped to 2^bk + x - y where x < y; its complement plus one
    // is y - x.
    let flip = Limb::wrapping_sub(0, borrow);
    let mut carry = Wide::from(borrow);
    for i in 0..z.len() {
        let s = Wide::from(z[i] ^ flip).wrapping_add(carry);
        z[i] = s as Limb;
        carry = s >> Limb::BITS;
    }
    borrow
}

/// Completes a Karatsuba product `z` split at `h` limbs, which holds
/// `z0 = x0 y0` in its low `2h` limbs and `z2 = x1 y1` above, by adding
/// `z0 + z2 - d` at limb `h` where `negative` is one, and `z0 + z2 + d`
/// where it is zero, for the `2h` limbs `d`, which it overwrites.
///
/// The sum is `x0 y1 + x1 y0`, below `2^(2bh + 1)`: `2h` limbs and a top
/// limb of zero or one. `d` is subtracted as its complement plus one, which
/// adds `2^2bh` that the top limb takes back.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "d is 2h limbs and z at least 2h, so h + i < z.len() for i < z.len() - h, and d[i] is read only for i < d.len()"
)]
fn add_middle(z: &mut [Limb], d: &mut [Limb], h: usize, negative: Limb) {
    let flip = Limb::wrapping_sub(0, negative);
    let mut carry = Wide::from(negative);
    for i in 0..d.len() {
        let z2 = z.get(2 * h + i).copied().unwrap_or(0);
        let s = Wide::from(z[i])
            .wrapping_add(Wide::from(z2))
            .wrapping_add(Wide::from(d[i] ^ flip))
            .wrapping_add(carry);
        d[i] = s as Limb;
        carry = s >> Limb::BITS;
    }
    let top = carry.wrapping_sub(Wide::from(negative));

    // The whole product fits `z`, so the last carry is zero.
    let mut carry = 0;
    for i in 0..z.len() - h {
        let add = match i.cmp(&d.len()) {
            core::cmp::Ordering::Less => Wide::from(d[i]),
            core::cmp::Ordering::Equal => top,
            core::cmp::Ordering::Greater => 0,
        };
        let s = Wide::from(z[h + i]).wrapping_add(add).wrapping_add(carry);
        z[h + i] = s as Limb;
        carry = s >> Limb::BITS;
    }
}

/// `t[p..] := t / 2^bp mod m`, for `t` below 2^bp * m, where `p` is the
/// limbs of `t` beyond `m`'s, each of `b` bits, and `n0` is `-m^-1 mod
/// 2^b`.
///
/// Each step clears the lowest limb by adding a multiple of m, two steps a
/// pass: the second's multiple comes from the next limb as the first leaves
/// it. The carry out of the top of a pass's sum waits in `top` for the
/// next, as it lands where the next pass's sum ends. The result is below
/// 2m, as the multiples are below 2^bp * m too, so one subtraction reduces
/// it.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "t is p + k limbs: i + 1 < p in the paired loop, so i + k + 1 < t.len(), whose k > 1 gives m[1]; i < p in the single-step loop"
)]
fn redc(t: &mut [Limb], m: &[Limb], n0: Limb) {
    let k = m.len();
    let p = t.len() - k;
    let mut top = 0;
    let mut i = 0;
    // For a one-limb m, `top` lands on the limb the second step's multiple
    // comes from, so each pass takes one step.
    while k > 1 && i + 1 < p {
        let u = t[i].wrapping_mul(n0);
        let carry = mul_add_limb(u, m[0], t[i], 0) >> Limb::BITS;
        let next = mul_add_limb(u, m[1], t[i + 1], carry);
        let v = (next as Limb).wrapping_mul(n0);
        let rest = mul_add2(&mut t[i..i + k], m, u, v, 0);
        let sum = Wide::from(t[i + k])
            .wrapping_add(Wide::from(rest as Limb))
            .wrapping_add(top);
        t[i + k] = sum as Limb;
        let sum = Wide::from(t[i + k + 1])
            .wrapping_add(rest >> Limb::BITS)
            .wrapping_add(sum >> Limb::BITS);
        t[i + k + 1] = sum as Limb;
        top = sum >> Limb::BITS;
        i += 2;
    }
    while i < p {
        let u = t[i].wrapping_mul(n0);
        let carry = mul_add(&mut t[i..i + k], m, u);
        let sum = Wide::from(t[i + k]).wrapping_add(carry).wrapping_add(top);
        t[i + k] = sum as Limb;
        top = sum >> Limb::BITS;
        i += 1;
    }

    let r = &mut t[p..];
    let below = cmp_lt_limbs(r, m);
    sub_limbs_masked(r, m, Limb::wrapping_sub(0, top as Limb | (below ^ 1)));
}

/// `x += y * (u + v 2^b) + c` over `x`'s limbs, as many as `y`'s, for a `c`
/// that fits a limb, returning what lands above them, which fits `Wide`.
///
/// Its two products a limb are summed in two carry chains, which run side
/// by side where one chain's latency would bound `mul_add`. A block of limbs
/// forms its products first, which depend only on `u`, `v`, and `y`, so a core
/// overlaps them with the chains that add them: four limbs at 64 bits and
/// eight at 32, which measured fastest across x86_64 and aarch64, as a
/// longer block of the wider products costs registers x86_64 lacks.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "y holds at least x.len() limbs, so xs and ys, and x_rest and y_rest, have equal lengths; k < BLOCK, and k - 1 is read only for k > 0"
)]
fn mul_add2(x: &mut [Limb], y: &[Limb], u: Limb, v: Limb, c: Wide) -> Wide {
    let (mut c0, mut c1, mut prev) = (c, 0, 0);
    let y = &y[..x.len()];
    let (xs, x_rest) = x.as_chunks_mut::<BLOCK>();
    let (ys, y_rest) = y.as_chunks::<BLOCK>();
    for b in 0..xs.len() {
        let (x, y) = (&mut xs[b], &ys[b]);
        let pu: [Wide; BLOCK] =
            core::array::from_fn(|k| Wide::from(u).wrapping_mul(Wide::from(y[k])));
        let pv: [Wide; BLOCK] = core::array::from_fn(|k| {
            let below = if k == 0 { prev } else { y[k - 1] };
            Wide::from(v).wrapping_mul(Wide::from(below))
        });
        for k in 0..BLOCK {
            // Each sum is at most (2^b - 1)^2 + 2 (2^b - 1) = 2^2b - 1.
            let s0 = pu[k].wrapping_add(Wide::from(x[k])).wrapping_add(c0);
            c0 = s0 >> Limb::BITS;
            let s1 = pv[k].wrapping_add(Wide::from(s0 as Limb)).wrapping_add(c1);
            x[k] = s1 as Limb;
            c1 = s1 >> Limb::BITS;
        }
        prev = y[BLOCK - 1];
    }
    for i in 0..x_rest.len() {
        let s0 = mul_add_limb(u, y_rest[i], x_rest[i], c0);
        c0 = s0 >> Limb::BITS;
        let s1 = mul_add_limb(v, prev, s0 as Limb, c1);
        x_rest[i] = s1 as Limb;
        c1 = s1 >> Limb::BITS;
        prev = y_rest[i];
    }
    // At most (2^b - 1)^2 + 2 (2^b - 1).
    mul_add_limb(v, prev, c0 as Limb, c1)
}

/// `x += y * u`, for equally long slices, returning the carry out of the
/// top limb.
///
/// Four limbs a block: each product depends only on `u` and `y`, so a
/// block's four multiplies issue before the carry chain that adds them. A
/// remainder of one to three limbs takes the one-limb step. Each sum is at
/// most `mul_add_limb`'s bound, so the carry fits a limb.
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "y holds at least x.len() limbs, and i < x.len()"
)]
fn mul_add(x: &mut [Limb], y: &[Limb], u: Limb) -> Wide {
    debug_assert_eq!(x.len(), y.len());
    let y = &y[..x.len()];
    let mut carry: Wide = 0;
    let (xb, xr) = x.as_chunks_mut::<4>();
    let (yb, yr) = y.as_chunks::<4>();
    for b in 0..xb.len() {
        let (x, y) = (&mut xb[b], &yb[b]);
        let p: [Wide; 4] = core::array::from_fn(|k| Wide::from(u).wrapping_mul(Wide::from(y[k])));
        for k in 0..4 {
            let s = p[k].wrapping_add(Wide::from(x[k])).wrapping_add(carry);
            x[k] = s as Limb;
            carry = s >> Limb::BITS;
        }
    }
    for i in 0..xr.len() {
        let s = mul_add_limb(u, yr[i], xr[i], carry);
        xr[i] = s as Limb;
        carry = s >> Limb::BITS;
    }
    carry
}

/// `a * b + c + d`, for a `d` that fits a limb, which fits `Wide`: at most
/// (2^b - 1)^2 + 2 (2^b - 1) = 2^2b - 1.
fn mul_add_limb(a: Limb, b: Limb, c: Limb, d: Wide) -> Wide {
    Wide::from(a)
        .wrapping_mul(Wide::from(b))
        .wrapping_add(Wide::from(c))
        .wrapping_add(d)
}

/// `r := 2r mod m`, for `r` below `m`.
fn mod_double(r: &mut [Limb], m: &[Limb]) {
    let mut out = 0;
    for r in r.iter_mut() {
        let next = *r >> (Limb::BITS - 1);
        *r = *r << 1 | out;
        out = next;
    }
    let below = cmp_lt_limbs(r, m);
    sub_limbs_masked(r, m, Limb::wrapping_sub(0, out | (below ^ 1)));
}

/// `-m^-1` mod a limb, for an odd `m`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "Limb::BITS is 32 or 64, so its log2 is 5 or 6, above 2"
)]
fn neg_inverse(m: Limb) -> Limb {
    // Correct to 5 bits, then Newton's iteration doubles that each time.
    let mut inv = m.wrapping_mul(3) ^ 2;
    for _ in 0..Limb::BITS.ilog2() - 2 {
        inv = inv.wrapping_mul(Limb::wrapping_sub(2, m.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

/// `bignum_cmp_lt` for limbs of one length.
#[expect(
    clippy::indexing_slicing,
    reason = "y holds at least x.len() limbs, and i < x.len()"
)]
fn cmp_lt_limbs(x: &[Limb], y: &[Limb]) -> Limb {
    let y = &y[..x.len()];
    let mut borrow = 0;
    for i in 0..x.len() {
        (_, borrow) = sub_borrow(x[i], y[i], borrow);
    }
    ct::opaque(borrow)
}

/// `x := x - y` where `keep` is all ones.
#[expect(
    clippy::indexing_slicing,
    reason = "y holds at least x.len() limbs, and i < x.len()"
)]
fn sub_limbs_masked(x: &mut [Limb], y: &[Limb], keep: Limb) {
    let y = &y[..x.len()];
    let mut borrow = 0;
    for i in 0..x.len() {
        (x[i], borrow) = sub_borrow(x[i], y[i] & keep, borrow);
    }
}

/// `x - y - borrow`, where `borrow` is 0 or 1, and its borrow out, 0 or 1,
/// hidden.
///
/// On a 64-bit target the borrow comes from `overflowing_sub`'s flags, hidden
/// at each step: where LLVM sees a whole chain of flags, it can rebuild it as
/// a comparison of the limbs and branch on that where the CPU has no
/// conditional move, as it does on powerpc64 and s390x once P-256's `reduce`
/// is inlined into hash-to-curve. The barrier costs no instruction.
#[cfg(target_pointer_width = "64")]
#[inline(always)]
pub(super) fn sub_borrow(x: Limb, y: Limb, borrow: Limb) -> (Limb, Limb) {
    let (diff, b1) = x.overflowing_sub(y);
    let (diff, b2) = diff.overflowing_sub(borrow);
    (diff, ct::opaque(Limb::from(b1 | b2)))
}

/// `x - y - borrow`, where `borrow` is 0 or 1, and its borrow out, from the
/// top bits of the operands and the difference (Hacker's Delight 2-13),
/// hidden. On a 32-bit target, 32-bit PowerPC computes a chain of flags in
/// condition register bits and branches to turn the last into a value.
#[cfg(not(target_pointer_width = "64"))]
#[inline(always)]
pub(super) fn sub_borrow(x: Limb, y: Limb, borrow: Limb) -> (Limb, Limb) {
    let diff = x.wrapping_sub(y).wrapping_sub(borrow);
    (
        diff,
        ct::opaque(((!x & y) | (!(x ^ y) & diff)) >> (Limb::BITS - 1)),
    )
}

/// `mul_add2` against a plain sum of its rows and an all-ones closed form,
/// at every width past its block's remainders, on any backend, since it is
/// the portable code whatever else runs.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod mul_add2_tests {
    use proptest::prelude::*;

    use super::*;

    /// `acc += row * m` from limb `at`, with the carry rippling to the top.
    fn add_row(acc: &mut [Limb], row: &[Limb], m: Limb, at: usize) {
        let mut carry: Wide = 0;
        for (i, a) in acc[at..].iter_mut().enumerate() {
            let y = row.get(i).copied().unwrap_or(0);
            let s = mul_add_limb(m, y, *a, carry);
            *a = s as Limb;
            carry = s >> Limb::BITS;
        }
        assert_eq!(carry, 0);
    }

    proptest! {
        #[test]
        fn rows(
            (x, y) in (0..40usize).prop_flat_map(|n| (
                prop::collection::vec(any::<Limb>(), n),
                prop::collection::vec(any::<Limb>(), n),
            )),
            u in any::<Limb>(),
            v in any::<Limb>(),
            c in any::<Limb>(),
        ) {
            let n = x.len();
            let mut acc = x.clone();
            acc.extend([0; 2]);
            add_row(&mut acc, &[c], 1, 0);
            add_row(&mut acc, &y, u, 0);
            add_row(&mut acc, &y, v, 1);

            let mut ours = x;
            let rest = mul_add2(&mut ours, &y, u, v, Wide::from(c));
            prop_assert_eq!(&ours[..], &acc[..n]);
            prop_assert_eq!(rest, Wide::from(acc[n]) | Wide::from(acc[n + 1]) << Limb::BITS);
        }
    }

    /// Of all-ones `x`, `y`, `u`, and `v`, the sum is
    /// `(2^bn - 1) 2^2b + c`, for any `n` of two or more.
    #[test]
    fn ones() {
        for n in 2..40 {
            for c in [0, 1, Limb::MAX] {
                let mut x = vec![Limb::MAX; n];
                let rest = mul_add2(
                    &mut x,
                    &vec![Limb::MAX; n],
                    Limb::MAX,
                    Limb::MAX,
                    Wide::from(c),
                );
                let mut want = vec![Limb::MAX; n];
                want[..2].fill(0);
                want[0] = c;
                assert_eq!(x, want, "n = {n}, c = {c}");
                assert_eq!(rest, Wide::MAX, "n = {n}, c = {c}");
            }
        }
    }
}

/// Checks each routine against s2n-bignum's, word for word.
///
/// The values are marked secret, so under `admin/ctgrind` these also check
/// each routine is constant time in them.
#[cfg(test)]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use proptest::prelude::*;

    use super::super::super::bignum::tests::{modulus, public, secret};
    use super::*;
    use crate::low;
    use crate::low::ct::{into_public, into_secret, public_slice, secret_slice};
    use crate::test::bignum::words;

    proptest! {
        #[test]
        fn product(x in words(0, 8), y in words(0, 8), extra in 0..3usize) {
            // rind's s2n-bignum wrappers refuse to truncate a product.
            let wide = x.len() + y.len() + extra;
            let (mut ours, mut theirs) = (vec![1; wide], vec![0; wide]);
            bignum_mul(&mut ours, &secret(&x), &secret(&y));
            low::bignum_mul(&mut theirs, &x, &y);
            prop_assert_eq!(public(&ours), theirs);
        }

        /// Karatsuba's products and squares, at every width to the widest,
        /// against s2n-bignum's schoolbook product.
        #[test]
        fn karatsuba((x, y) in (1..=MAX_WORDS).prop_flat_map(|k| (words(k, k), words(k, k)))) {
            let k = x.len();
            let (sx, sy) = (secret(&x), secret(&y));
            let (mut x_limbs, mut y_limbs) = ([0; MAX_LIMBS], [0; MAX_LIMBS]);
            let (xl, yl) = (limbs(&sx, &mut x_limbs), limbs(&sy, &mut y_limbs));
            let mut z = [0; MAX_LIMBS * 2];
            let (mut ours, mut theirs) = (vec![0; 2 * k], vec![0; 2 * k]);

            mul_limbs(&mut z, xl, yl, &mut [0; SCRATCH]);
            join(&z, &mut ours);
            low::bignum_mul(&mut theirs, &x, &y);
            prop_assert_eq!(public(&ours), theirs.clone());

            sqr_limbs(&mut z, xl, &mut [0; SCRATCH]);
            join(&z, &mut ours);
            low::bignum_mul(&mut theirs, &x, &x);
            prop_assert_eq!(public(&ours), theirs);
        }

        /// Moduli to three times `KARATSUBA_MUL`'s width, so Montgomery
        /// multiplication splits twice and squaring once, at odd widths too.
        #[test]
        fn modular((m, x, y) in modulus(3 * KARATSUBA_MUL / PER_WORD), extra in words(0, 4)) {
            let k = m.len();
            let (sm, sx, sy) = (secret(&m), secret(&x), secret(&y));
            let (mut ours, mut theirs) = (vec![0; k], vec![0; k]);

            bignum_montifier(&mut ours, &sm, &mut []);
            low::bignum_montifier(&mut theirs, &m, &mut vec![0; k]);
            prop_assert_eq!(public(&ours), theirs.clone());

            // x * y + extra * 2^64k * m stays within 2^64(k + p) * m for p
            // above the extra words.
            let p = k + extra.len();
            let mut wide = vec![0; 2 * k + extra.len() + 1];
            low::bignum_mul(&mut wide, &x, &y);
            let mut em = vec![0; k + extra.len()];
            low::bignum_mul(&mut em, &extra, &m);
            let mut sum = vec![0; wide.len()];
            low::bignum_add(&mut sum, &wide, &[vec![0; k], em].concat());
            bignum_montredc(&mut ours, &secret(&sum), &sm, p as u64);
            low::bignum_montredc(&mut theirs, &sum, &m, p as u64);
            prop_assert_eq!(public(&ours), theirs.clone());

            let mut n0 = [0];
            low::bignum_negmodinv(&mut n0, &m[..1]);
            mont_mul(&mut ours, &sx, &sy, &sm, into_secret(n0[0]));
            low::mont_mul(&mut theirs, &x, &y, &m, n0[0]);
            prop_assert_eq!(public(&ours), theirs.clone());

            mont_sqr(&mut ours, &sx, &sm, into_secret(n0[0]));
            low::mont_mul(&mut theirs, &x, &x, &m, n0[0]);
            prop_assert_eq!(public(&ours), theirs);
        }
    }

    /// Limbs mixing zeros, all-ones, and splitmix64's outputs, so each lane
    /// of a block gets its own product and carry.
    fn mixed(state: &mut u64, n: usize) -> Vec<Limb> {
        (0..n)
            .map(|_| {
                *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = *state;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^= z >> 31;
                match z % 8 {
                    0 => 0,
                    1 | 2 => Limb::MAX,
                    3 => Limb::MAX - 1,
                    _ => (z >> 3) as Limb,
                }
            })
            .collect()
    }

    /// `acc += y * u`, a limb at a time, carrying through the rest of `acc`.
    fn add_row(acc: &mut [Limb], y: &[Limb], u: Limb) {
        let mut carry = 0;
        for (i, a) in acc.iter_mut().enumerate() {
            let product = Wide::from(u) * Wide::from(y.get(i).copied().unwrap_or(0));
            let s = product + Wide::from(*a) + carry;
            *a = s as Limb;
            carry = s >> Limb::BITS;
        }
        assert_eq!(carry, 0);
    }

    /// `mul_add` and `mul_add2` against `add_row` at every length through
    /// five blocks, so every remainder runs after zero to five blocks, and a
    /// lane swapped within a block fails. The first case is all ones, the
    /// largest sum each step can take.
    #[test]
    fn rows_match_scalar() {
        let mut state = 1;
        for n in 0..=20 {
            for case in 0..32 {
                let (x, y, [u, v, c]) = if case == 0 {
                    (vec![Limb::MAX; n], vec![Limb::MAX; n], [Limb::MAX; 3])
                } else {
                    let (x, y) = (mixed(&mut state, n), mixed(&mut state, n));
                    (x, y, mixed(&mut state, 3).try_into().unwrap())
                };
                let mut ys = y.clone();
                secret_slice(&mut ys);

                let mut want = [&x[..], &[0]].concat();
                add_row(&mut want, &y, u);
                let mut got = x.clone();
                secret_slice(&mut got);
                let carry = into_public(mul_add(&mut got, &ys, into_secret(u)));
                public_slice(&mut got);
                assert_eq!((&got[..], carry), (&want[..n], Wide::from(want[n])));

                let mut want = [&x[..], &[0, 0]].concat();
                add_row(&mut want, &[c], 1);
                add_row(&mut want, &y, u);
                add_row(&mut want[1..], &y, v);
                let mut got = x.clone();
                secret_slice(&mut got);
                let (u, v, c) = (into_secret(u), into_secret(v), into_secret(Wide::from(c)));
                let above = into_public(mul_add2(&mut got, &ys, u, v, c));
                public_slice(&mut got);
                let top = Wide::from(want[n]) | Wide::from(want[n + 1]) << Limb::BITS;
                assert_eq!((&got[..], above), (&want[..n], top));
            }
        }
    }

    /// The widest values, which the fixed buffers must hold.
    #[test]
    fn widest() {
        let m = [u64::MAX; MAX_WORDS];
        let x = [u64::MAX - 1; MAX_WORDS];
        let (mut product, mut theirs) = ([0; MAX_WORDS * 2], [0; MAX_WORDS * 2]);
        bignum_mul(&mut product, &x, &x);
        low::bignum_mul(&mut theirs, &x, &x);
        assert_eq!(product, theirs);

        let (mut ours, mut theirs) = ([0; MAX_WORDS], [0; MAX_WORDS]);
        bignum_montredc(&mut ours, &product, &m, MAX_WORDS as u64);
        low::bignum_montredc(&mut theirs, &product, &m, MAX_WORDS as u64);
        assert_eq!(ours, theirs);
        bignum_montifier(&mut ours, &m, &mut []);
        low::bignum_montifier(&mut theirs, &m, &mut [0; MAX_WORDS]);
        assert_eq!(ours, theirs);
        // -m^-1 is one for an m of all ones.
        mont_mul(&mut ours, &x, &x, &m, 1);
        low::mont_mul(&mut theirs, &x, &x, &m, 1);
        assert_eq!(ours, theirs);
        mont_sqr(&mut ours, &x, &m, 1);
        assert_eq!(ours, theirs);
    }
}
