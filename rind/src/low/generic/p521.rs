// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The s2n-bignum routines `mid::p521` uses, with their contracts, over
//! fiat-crypto's P-521 field arithmetic on the parent module's limbs, and
//! rind's arithmetic mod the group order, plus a public accumulator
//! that keeps the coordinates in field limbs across point operations.
//!
//! fiat-crypto proves each field operation correct, and emits it as
//! straight-line code with no secret-dependent branch or index.  Mod n,
//! rind multiplies by Montgomery's method, limb by limb over 576 bits
//! (CIOS), in loops whose bounds and indices are public: the fiat-crypto
//! crate has no arithmetic mod n, and for 32-bit limbs, the 17-limb output
//! fiat-crypto's generator gives overflows rustc's stack in debug builds,
//! and its 9-word one, in 64-bit words, measured 5x slower on an ARMv7 CPU.  The rest
//! composes those: the point formulas repeat s2n-bignum's,
//! and every coordinate is fully reduced, so results match it word for
//! word; inversion is Fermat's little theorem, raising to a public exponent
//! by a fixed sequence of squarings and multiplications; reduction mod n
//! folds the bits above 2^521 into 2^521 mod n, which is below 2^260, then
//! subtracts n at most once; and scalar multiplication is by Booth-recoded
//! 5-bit windows, after negating a scalar above n / 2 so that no addition
//! doubles.
//!
//! Arithmetic on secrets wraps: the bounds rule out overflow, and a debug
//! build's overflow check would branch on secret values.

use super::fiat_p521::fiat_p521_loose_field_element as Loose;
use super::fiat_p521::fiat_p521_tight_field_element as Fe;
use super::{Limb, Wide, fiat_p521 as fp, mont::sub_borrow};
use crate::low::ct::opaque;

/// fiat-crypto's limbs in a field element, which are not all full.
const FE_LIMBS: usize = if Limb::BITS == 32 { 19 } else { 9 };

/// Limbs in a value mod n, which take 576 bits.
const LIMBS: usize = (576 / Limb::BITS) as usize;

/// z := (x * y) mod p_521, assuming x and y reduced
pub(crate) fn bignum_mul_p521(z: &mut [u64; 9], x: &[u64; 9], y: &[u64; 9]) {
    *z = words(&fe_mul(&fe(x), &fe(y)));
}

/// z := (x^2) mod p_521, assuming x reduced
pub(crate) fn bignum_sqr_p521(z: &mut [u64; 9], x: &[u64; 9]) {
    *z = words(&fe_sqr(&fe(x)));
}

/// z := (x + y) mod p_521, assuming x and y reduced
pub(crate) fn bignum_add_p521(z: &mut [u64; 9], x: &[u64; 9], y: &[u64; 9]) {
    *z = words(&fe_add(&fe(x), &fe(y)));
}

/// z := (-x) mod p_521, assuming x reduced
pub(crate) fn bignum_neg_p521(z: &mut [u64; 9], x: &[u64; 9]) {
    *z = words(&fe_opp(&fe(x)));
}

/// z := x^-1 mod p_521, for any x coprime to p_521, reduced or not
pub(crate) fn bignum_inv_p521(z: &mut [u64; 9], x: &[u64; 9]) {
    // 2^521 is 1 mod p, so x is its low 521 bits plus the rest.
    let mut low = *x;
    low[8] &= 0x1ff;
    let high = [x[8] >> 9, 0, 0, 0, 0, 0, 0, 0, 0];
    *z = words(&fe_invert(&fe_add(&fe(&low), &fe(&high))));
}

/// z := x mod n_521
pub(crate) fn bignum_mod_n521(z: &mut [u64; 9], x: &[u64; 9]) {
    // x is high * 2^521 + low, and 2^521 is n + C, so x is low + high * C
    // mod n, which is below 2^521 + 2^55 * 2^259, so below 2n.
    let high = x[8] >> 9;
    let mut r = *x;
    r[8] &= 0x1ff;
    let mut r: [Limb; LIMBS] = split(&r);
    let c: [Limb; LIMBS] = split(&C);
    // high * C, a limb of high at a time. C is zero-padded to the
    // accumulator's width so both passes use the same product loop.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "shift < 64 / Limb::BITS and shift <= i < LIMBS"
    )]
    for shift in 0..(64 / Limb::BITS) as usize {
        let part = (high >> (Limb::BITS as usize * shift)) as Limb;
        let mut carry = 0;
        for i in shift..LIMBS {
            let t = mul_add(r[i], part, c[i - shift], carry);
            r[i] = t as Limb;
            carry = t >> Limb::BITS;
        }
    }

    *z = join(&subtract_n_if_above(&r));
}

/// Viewing table as rows of 18 words width, copy the 18 words at
/// table[index - 1] into z.  If `index` is zero or past the last row,
/// `z` is set to zero (ie, the affine point at infinity).
pub(crate) fn bignum_aff_point_select_p521(z: &mut [u64; 18], table: &[u64], index: u8) {
    super::p384::row_select(z, table, index);
}

/// p3 := p1 + p2, as Jacobian points over p_521.
///
/// Both z must be nonzero, and p1 and p2 neither the same point nor
/// opposites.
pub(crate) fn p521_jadd(p3: &mut [u64; 27], p1: &[u64; 27], p2: &[u64; 27]) {
    *p3 = point(&jadd(&coords(p1), &coords(p2)));
}

/// p3 := p1 + p2, for a Jacobian p1 and an affine p2 (whose z is
/// implicitly one), over p_521.
///
/// p1's z must be nonzero, and p1 and p2 neither the same point nor
/// opposites.
pub(crate) fn p521_jmixadd(p3: &mut [u64; 27], p1: &[u64; 27], p2: &[u64; 18]) {
    let [x, y] = fes(p2);
    *p3 = point(&jmixadd(&coords(p1), &x, &y));
}

/// p3 := 2 * p1, as a Jacobian point over p_521, whose z must be nonzero.
pub(crate) fn p521_jdouble(p3: &mut [u64; 27], p1: &[u64; 27]) {
    *p3 = point(&jdouble(&coords(p1)));
}

/// res := scalar * point, as Jacobian points over p_521, for a `point` on
/// the curve.  The result is at infinity, with a zero z, if `point` is or
/// `scalar` is a multiple of n.
///
/// This matches s2n-bignum's in the point it represents, not its words.
pub(crate) fn p521_jscalarmul(res: &mut [u64; 27], scalar: &[u64; 9], point_in: &[u64; 27]) {
    let mut k = [0; 9];
    bignum_mod_n521(&mut k, scalar);
    let mut p = coords(point_in);
    let point_at_infinity = 1u8.wrapping_sub(nonzero(&p[2]));

    // Above n / 2, use n - k and -P, so that k is below n / 2.  Before each
    // addition, the accumulator is 32m P and the table point d P for the
    // value m of the windows above and a digit d of at most 16, and 32m + d,
    // the value of the windows so far, is below n / 2.  So they are equal
    // only if 32m + d is 2d, when m is zero and the accumulator is at
    // infinity, which is selected around, and opposite only if 32m + d is
    // zero, which leaves the accumulator at infinity too.
    let (neg_k, _) = sub(&split(&N), &split(&k));
    let (_, above_half) = sub(&split(&HALF_N), &split(&k));
    let above_half = opaque(above_half as u8);
    let k = join(&select_words(above_half, &split(&k), &neg_k));
    p[1] = select(above_half, &p[1], &fe_opp(&p[1]));

    let mut table = [p; 16];
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "1 <= i < 16 = table.len(), so i / 2 and i - 1 index it too"
    )]
    for i in 1..table.len() {
        table[i] = match i % 2 {
            1 => jdouble(&table[i / 2]),
            _ => jadd(&table[i - 1], &table[0]),
        };
    }
    let mut bytes = [0u8; 73];
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "each of the nine words ends at byte 8 * i + 8 <= 72"
    )]
    for (i, word) in k.iter().enumerate() {
        bytes[8 * i..8 * i + 8].copy_from_slice(&word.to_le_bytes());
    }
    let (digit, _) = booth_w5(&bytes, 104);
    let mut acc = lookup(&table, digit, 0);
    for w in (0..104).rev() {
        let (digit, sign) = booth_w5(&bytes, w);
        // Doubling keeps a zero z zero.
        for _ in 0..5 {
            acc = jdouble(&acc);
        }
        let term = lookup(&table, digit, sign);
        let sum = jadd(&acc, &term);
        let at_infinity = 1u8.wrapping_sub(nonzero(&acc[2]));
        let sum = select_point(at_infinity, &sum, &term);
        acc = select_point(nonzero_u8(digit), &acc, &sum);
    }

    let infinity = [Fe([0; FE_LIMBS]); 3];
    *res = point(&select_point(point_at_infinity, &acc, &infinity));
}

/// Select a signed table multiple, or infinity for digit zero.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < 16 entries, so i + 1 fits u8"
)]
fn lookup(table: &[[Fe; 3]; 16], digit: u8, sign: u8) -> [Fe; 3] {
    let mut r = [Fe([0; FE_LIMBS]); 3];
    for (i, entry) in table.iter().enumerate() {
        let hit = 1u8.wrapping_sub(nonzero_u8((i + 1) as u8 ^ digit));
        r = select_point(hit, &r, entry);
    }
    r[1] = select(sign, &r[1], &fe_opp(&r[1]));
    r
}

/// Digit and sign of Booth window `w` of a scalar padded with one zero byte.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "1 <= w <= 104 there, so bit = 5 * w - 1 <= 519 and bit / 8 + 1 <= 65 < 73 bytes"
)]
fn booth_w5(bytes: &[u8; 73], w: usize) -> (u8, u8) {
    let value = match w {
        0 => (bytes[0] << 1) & 0x3f,
        _ => {
            let bit = 5 * w - 1;
            let pair = u16::from(bytes[bit / 8]) | (u16::from(bytes[bit / 8 + 1]) << 8);
            (pair >> (bit % 8)) as u8 & 0x3f
        }
    };
    let sign = opaque(!((value >> 5).wrapping_sub(1)));
    let d = 63u8.wrapping_sub(value);
    let d = (d & sign) | (value & !sign);
    ((d >> 1).wrapping_add(d & 1), sign & 1)
}

/// The point formulas of s2n-bignum's `p521_jadd`.
fn jadd([x1, y1, z1]: &[Fe; 3], [x2, y2, z2]: &[Fe; 3]) -> [Fe; 3] {
    let z1sq = fe_sqr(z1);
    let z2sq = fe_sqr(z2);
    let y1a = fe_mul(&z2sq, &fe_mul(z2, y1));
    let y2a = fe_mul(&z1sq, &fe_mul(z1, y2));
    let x1a = fe_mul(&z2sq, x1);
    let x2a = fe_mul(&z1sq, x2);

    let xd = fe_sub(&x2a, &x1a);
    let yd = fe_sub(&y2a, &y1a);
    let zz = fe_sqr(&xd);
    let ww = fe_sqr(&yd);
    let zzx1 = fe_mul(&zz, &x1a);
    let zzx2 = fe_mul(&zz, &x2a);

    let x3 = fe_sub(&fe_sub(&ww, &zzx1), &zzx2);
    let t1 = fe_mul(&fe_sub(&zzx2, &zzx1), &y1a);
    let y3 = fe_sub(&fe_mul(&yd, &fe_sub(&zzx1, &x3)), &t1);
    let z3 = fe_mul(&fe_mul(&xd, z1), z2);
    [x3, y3, z3]
}

/// The point formulas of s2n-bignum's `p521_jmixadd`.
fn jmixadd(p1: &[Fe; 3], x2: &Fe, y2: &Fe) -> [Fe; 3] {
    jmixadd_finish(p1, &jmixadd_start(p1, x2, y2))
}

/// The first steps of [`jmixadd`]: p2's x scaled to p1's z, and the
/// differences of the points' x's and y's there, both zero when the points
/// are equal and the x's alone when they are opposite.
struct MixAddStart {
    x2a: Fe,
    xd: Fe,
    yd: Fe,
}

fn jmixadd_start([x1, y1, z1]: &[Fe; 3], x2: &Fe, y2: &Fe) -> MixAddStart {
    let z1sq = fe_sqr(z1);
    let y2a = fe_mul(&z1sq, &fe_mul(z1, y2));
    let x2a = fe_mul(&z1sq, x2);
    MixAddStart {
        xd: fe_sub(&x2a, x1),
        yd: fe_sub(&y2a, y1),
        x2a,
    }
}

fn jmixadd_finish([x1, y1, z1]: &[Fe; 3], MixAddStart { x2a, xd, yd }: &MixAddStart) -> [Fe; 3] {
    let zz = fe_sqr(xd);
    let ww = fe_sqr(yd);
    let zzx1 = fe_mul(&zz, x1);
    let zzx2 = fe_mul(&zz, x2a);

    let x3 = fe_sub(&fe_sub(&ww, &zzx1), &zzx2);
    let t1 = fe_mul(&fe_sub(&zzx2, &zzx1), y1);
    let y3 = fe_sub(&fe_mul(yd, &fe_sub(&zzx1, &x3)), &t1);
    let z3 = fe_mul(xd, z1);
    [x3, y3, z3]
}

/// A public sum in fiat-crypto's limbs, with `None` for infinity.
/// Keep it in this form across the entire chain of doublings and additions.
#[derive(Clone, Copy)]
pub(crate) struct PublicSum(Option<[Fe; 3]>);

impl PublicSum {
    pub(crate) fn infinity() -> Self {
        Self(None)
    }

    pub(crate) fn public_is_infinity(&self) -> bool {
        self.0.is_none()
    }

    pub(crate) fn double(&self) -> Self {
        match self.0 {
            Some(acc) => Self(Some(jdouble(&acc))),
            None => Self::infinity(),
        }
    }

    /// A pair of public width-5 NAFs with their eight odd multiples.
    pub(crate) fn from_nafs(
        g_digits: &[i8; 522],
        g: &[[u64; 18]; 8],
        p_digits: &[i8; 522],
        p: &[[u64; 18]; 8],
    ) -> Self {
        let g = Self::affine_table(g);
        let p = Self::affine_table(p);
        let mut sum = Self::infinity();
        #[expect(clippy::indexing_slicing, reason = "both NAFs have 522 digits")]
        for i in (0..522).rev() {
            sum = sum.double();
            sum = sum.add_digit(&p, p_digits[i]);
            sum = sum.add_digit(&g, g_digits[i]);
        }
        sum
    }

    #[expect(clippy::indexing_slicing, reason = "from_fn gives i < 8")]
    fn affine_table(table: &[[u64; 18]; 8]) -> [[Fe; 2]; 8] {
        core::array::from_fn(|i| fes(&table[i]))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a width-5 NAF digit has magnitude at most 15"
    )]
    fn add_digit(&self, table: &[[Fe; 2]; 8], digit: i8) -> Self {
        if digit == 0 {
            return *self;
        }
        let [x, mut y] = table[usize::from(digit.unsigned_abs() / 2)];
        if digit < 0 {
            y = fe_opp(&y);
        }
        self.add_limbs(x, y)
    }

    pub(crate) fn add(&self, p: &[u64; 18]) -> Self {
        let [x, y] = fes(p);
        self.add_limbs(x, y)
    }

    /// Complete mixed addition. Reuse the coordinate differences from
    /// the first half of the formula to recognize equal and opposite points.
    fn add_limbs(&self, x: Fe, y: Fe) -> Self {
        let Some(acc) = self.0 else {
            return Self(Some([x, y, fe(&ONE)]));
        };
        let start = jmixadd_start(&acc, &x, &y);
        if !public_is_zero(&start.xd) {
            Self(Some(jmixadd_finish(&acc, &start)))
        } else if public_is_zero(&start.yd) {
            self.double()
        } else {
            Self::infinity()
        }
    }

    pub(crate) fn into_words(self) -> [u64; 27] {
        match self.0 {
            Some(acc) => point(&acc),
            None => [0; 27],
        }
    }
}

/// Whether `x` is zero mod p, for a public `x`.
fn public_is_zero(x: &Fe) -> bool {
    words(x) == [0; 9]
}

/// The point formulas of s2n-bignum's `p521_jdouble`.
fn jdouble([x, y, z]: &[Fe; 3]) -> [Fe; 3] {
    let z2 = fe_sqr(z);
    let y2 = fe_sqr(y);
    // x^2 - z^4, which is (x + z^2) * (x - z^2)
    let x2p = fe_mul(&fe_add(x, &z2), &fe_sub(x, &z2));
    let x4p = fe_sqr(&x2p);
    let xy2 = fe_mul(x, &y2);
    let y4 = fe_sqr(&y2);

    // 12 * xy2 - 9 * x4p
    let xy2_4 = fe_double(&fe_double(&xy2));
    let x4p_8 = fe_double(&fe_double(&fe_double(&x4p)));
    let d = fe_sub(&fe_add(&xy2_4, &fe_double(&xy2_4)), &fe_add(&x4p_8, &x4p));

    // (y + z)^2 - z^2 - y^2, which is 2 * y * z
    let z3 = fe_sub(&fe_sub(&fe_sqr(&fe_add(y, z)), &z2), &y2);
    let x3 = fe_sub(&xy2_4, &d);
    let dx2 = fe_mul(&d, &x2p);
    let y4_8 = fe_double(&fe_double(&fe_double(&y4)));
    let y3 = fe_sub(&fe_add(&fe_double(&dx2), &dx2), &y4_8);
    [x3, y3, z3]
}

// The routines below take the modulus, as s2n-bignum's are generic over
// it.  `mid::p521` passes only n_521, which `low::generic::order` routes
// here, so any other is refused.

/// z := x * y / 2^576 mod m, for m = n_521, assuming x and y reduced
pub(crate) fn bignum_montmul(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    assert_eq!(m, N);
    z.copy_from_slice(&join(&mont_mul(&split(&scalar(x)), &split(&scalar(y)))));
}

/// z := x / 2^576 mod m, for m = n_521, assuming x reduced
pub(crate) fn bignum_demont(z: &mut [u64], x: &[u64], m: &[u64]) {
    assert_eq!(m, N);
    z.copy_from_slice(&join(&mont_mul(&split(&scalar(x)), &split(&ONE))));
}

/// z := (x + y) mod m, for m = n_521, assuming x and y reduced
pub(crate) fn bignum_modadd(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    assert_eq!(m, N);
    // Below 2n < 2^576, so the sum never carries out.
    let (sum, _) = add(&split(&scalar(x)), &split(&scalar(y)));
    z.copy_from_slice(&join(&subtract_n_if_above(&sum)));
}

/// z := a^-1 mod b, for b = n_521, or zero if a is zero mod n_521
///
/// `_t` is s2n-bignum's scratch space, which this does not need.
pub(crate) fn bignum_modinv(z: &mut [u64], a: &[u64], b: &[u64], _t: &mut [u64]) {
    assert_eq!(b, N);
    let mut a_reduced = [0; 9];
    bignum_mod_n521(&mut a_reduced, &scalar(a));
    let a_mont = mont_mul(&split(&a_reduced), &split(&MM));
    let r = mont_pow(&a_mont, &N_MINUS_2);
    z.copy_from_slice(&join(&mont_mul(&r, &split(&ONE))));
}

/// `x^(p - 2)`, which is `x^-1` for a nonzero `x`, by an addition chain
/// of 520 squarings and 13 multiplications.
fn fe_invert(x: &Fe) -> Fe {
    fn sqr_n(x: &Fe, n: usize) -> Fe {
        let mut r = *x;
        for _ in 0..n {
            r = fe_sqr(&r);
        }
        r
    }

    // x_k is x^(2^k - 1), whose exponent is k one bits.
    let x2 = fe_mul(&fe_sqr(x), x);
    let x3 = fe_mul(&fe_sqr(&x2), x);
    let x4 = fe_mul(&sqr_n(&x2, 2), &x2);
    let x7 = fe_mul(&sqr_n(&x4, 3), &x3);
    let x8 = fe_mul(&sqr_n(&x4, 4), &x4);
    let x16 = fe_mul(&sqr_n(&x8, 8), &x8);
    let x32 = fe_mul(&sqr_n(&x16, 16), &x16);
    let x64 = fe_mul(&sqr_n(&x32, 32), &x32);
    let x128 = fe_mul(&sqr_n(&x64, 64), &x64);
    let x256 = fe_mul(&sqr_n(&x128, 128), &x128);
    let x512 = fe_mul(&sqr_n(&x256, 256), &x256);
    let x519 = fe_mul(&sqr_n(&x512, 7), &x7);

    // p - 2 is 519 ones, a zero, and a one.
    fe_mul(&sqr_n(&x519, 2), x)
}

/// `x^e` mod n_521, in the Montgomery domain, for a public exponent `e`,
/// by a fixed 4-bit window starting at `e`'s top window.
///
/// The exponent picks the table entries, so it must not be secret.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "1 <= i < 16 = table.len(); i < 144 gives i / 16 < 9 and a shift <= 60; a window is below 16"
)]
fn mont_pow(x: &[Limb; LIMBS], e: &[u64; 9]) -> [Limb; LIMBS] {
    let one = mont_mul(&split(&ONE), &split(&MM));
    let mut table = [one; 16];
    for i in 1..table.len() {
        table[i] = mont_mul(&table[i - 1], x);
    }

    let mut acc = one;
    let mut started = false;
    for i in (0..144).rev() {
        let window = ((e[i / 16] >> (4 * (i % 16))) & 0xf) as usize;
        if !started && window == 0 {
            continue;
        }
        started = true;
        for _ in 0..4 {
            acc = mont_mul(&acc, &acc);
        }
        acc = mont_mul(&acc, &table[window]);
    }
    acc
}

/// `x * y / 2^576 mod n`, for `x` and `y` below n, by Montgomery's method
/// with the multiplication and reduction interleaved limb by limb (CIOS).
///
/// Each step adds `x * y[i]`, then the multiple of n that zeroes the low
/// limb, and drops it.  The running value stays below 2n, so the limbs and
/// the two above them hold it, and one subtraction of n reduces it.
#[expect(
    clippy::indexing_slicing,
    reason = "t is LIMBS + 2 limbs, x is LIMBS limbs, and j < LIMBS"
)]
#[expect(clippy::expect_used, reason = "t[..LIMBS] is LIMBS limbs")]
fn mont_mul(x: &[Limb; LIMBS], y: &[Limb; LIMBS]) -> [Limb; LIMBS] {
    let n: [Limb; LIMBS] = split(&N);
    let mut t = [0; LIMBS + 2];
    for yi in y {
        let mut carry = 0;
        for j in 0..LIMBS {
            let s = mul_add(t[j], x[j], *yi, carry);
            t[j] = s as Limb;
            carry = s >> Limb::BITS;
        }
        let s = Wide::from(t[LIMBS]).wrapping_add(carry);
        t[LIMBS] = s as Limb;
        t[LIMBS + 1] = (s >> Limb::BITS) as Limb;

        t = cancel_low(&t, &n);
    }
    // Below 2n < 2^576, so t[LIMBS] is zero.
    subtract_n_if_above(&t[..LIMBS].try_into().expect("t[..LIMBS] is LIMBS limbs"))
}

/// Add the multiple of n that zeroes the low word, then discard it.
/// Keeping the input separate lets Aeneas track the shifted writes.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "t and r are LIMBS + 2 limbs and n LIMBS, and 1 <= j < LIMBS"
)]
fn cancel_low(t: &[Limb; LIMBS + 2], n: &[Limb; LIMBS]) -> [Limb; LIMBS + 2] {
    let mut r = [0; LIMBS + 2];
    let m = t[0].wrapping_mul(N_INV_NEG);
    let mut carry = mul_add(t[0], m, n[0], 0) >> Limb::BITS;
    for j in 1..LIMBS {
        let s = mul_add(t[j], m, n[j], carry);
        r[j - 1] = s as Limb;
        carry = s >> Limb::BITS;
    }
    let s = Wide::from(t[LIMBS]).wrapping_add(carry);
    r[LIMBS - 1] = s as Limb;
    r[LIMBS] = t[LIMBS + 1].wrapping_add((s >> Limb::BITS) as Limb);
    r
}

/// `x - n` if `x` is at least n, else `x`, for `x` below 2n.
fn subtract_n_if_above(x: &[Limb; LIMBS]) -> [Limb; LIMBS] {
    let (diff, borrow) = sub(x, &split(&N));
    select_words(opaque(borrow as u8), &diff, x)
}

/// `a + b * c + carry`, which at most fills two limbs.
fn mul_add(a: Limb, b: Limb, c: Limb, carry: Wide) -> Wide {
    Wide::from(a)
        .wrapping_add(Wide::from(b).wrapping_mul(Wide::from(c)))
        .wrapping_add(carry)
}

/// `x + y`, and the carry out.
#[expect(
    clippy::indexing_slicing,
    reason = "i < LIMBS = x.len() = y.len() = r.len()"
)]
fn add(x: &[Limb; LIMBS], y: &[Limb; LIMBS]) -> ([Limb; LIMBS], Limb) {
    let mut carry = 0;
    let mut r = [0; LIMBS];
    for i in 0..LIMBS {
        let s = Wide::from(x[i])
            .wrapping_add(Wide::from(y[i]))
            .wrapping_add(carry);
        carry = s >> Limb::BITS;
        r[i] = s as Limb;
    }
    (r, carry as Limb)
}

/// `x - y`, and 1 if it borrowed.
#[expect(
    clippy::indexing_slicing,
    reason = "i < LIMBS = x.len() = y.len() = r.len()"
)]
fn sub(x: &[Limb; LIMBS], y: &[Limb; LIMBS]) -> ([Limb; LIMBS], Limb) {
    let mut borrow: Limb = 0;
    let mut r = [0; LIMBS];
    for i in 0..LIMBS {
        // Not a double-width subtraction's top bit, which LLVM lowers with a
        // branch on s390x before z196 and on PowerPC without `isel`.
        (r[i], borrow) = sub_borrow(x[i], y[i], borrow);
    }
    (r, opaque(borrow))
}

/// `if_nonzero` if `flag` is 1, else `if_zero`.
#[expect(
    clippy::indexing_slicing,
    reason = "from_fn gives i < LIMBS = if_zero.len() = if_nonzero.len()"
)]
fn select_words(flag: u8, if_zero: &[Limb; LIMBS], if_nonzero: &[Limb; LIMBS]) -> [Limb; LIMBS] {
    let mask = Limb::wrapping_sub(0, flag.into());
    core::array::from_fn(|i| (if_nonzero[i] & mask) | (if_zero[i] & !mask))
}

#[expect(
    clippy::expect_used,
    reason = "s2n-bignum's contract gives x the modulus's length, asserted to be n_521's 9 words"
)]
fn scalar(x: &[u64]) -> [u64; 9] {
    x.try_into().expect(
        "s2n-bignum's contract gives x the modulus's length, asserted to be n_521's 9 words",
    )
}

/// The limbs of `x`, low first.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < LIMBS, so i * 9 / LIMBS < 9 and the shift is below 64"
)]
fn split(x: &[u64; 9]) -> [Limb; LIMBS] {
    core::array::from_fn(|i| (x[i * 9 / LIMBS] >> (Limb::BITS as usize * i % 64)) as Limb)
}

/// The 64-bit words of a value mod n's limbs, low first.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < LIMBS, so i * 9 / LIMBS < 9 = r.len() and Limb::BITS * i % 64 < 64"
)]
fn join(x: &[Limb; LIMBS]) -> [u64; 9] {
    let mut r = [0u64; 9];
    for (i, limb) in x.iter().enumerate() {
        r[i * 9 / LIMBS] |= u64::from(*limb) << (Limb::BITS as usize * i % 64);
    }
    r
}

/// The bit at which fiat-crypto's limb `i` starts: limbs split 521 bits
/// as evenly as they can, the wider first, as its `eval` lists them.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i <= FE_LIMBS, so 521 * i fits usize, and FE_LIMBS is 9 or 19, not 0"
)]
const fn offset(i: usize) -> usize {
    (521 * i).div_ceil(FE_LIMBS)
}

/// The field element of `x`, a value below 2^521, by cutting its words at
/// the limbs' offsets: every limb is then within its width, so within
/// fiat-crypto's tight bounds.
///
/// This and [`words`] convert by shifts rather than through
/// fiat-crypto's byte encoding, which costs a third of a field
/// multiplication a round trip, and every routine here converts each
/// operand and result.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < FE_LIMBS, so limb i spans bits offset(i) < offset(i + 1) <= 521: its words start / 64 and, where it crosses one, the next are below 9, and 1 <= width < 64, shift < 64"
)]
fn fe(x: &[u64; 9]) -> Fe {
    Fe(core::array::from_fn(|i| {
        let (start, width) = (offset(i), offset(i + 1) - offset(i));
        let (word, shift) = (start / 64, start % 64);
        let mut v = x[word] >> shift;
        if shift + width > 64 {
            v |= x[word + 1] << (64 - shift);
        }
        (v & ((1 << width) - 1)) as Limb
    }))
}

/// The words of `x`, fully reduced.
///
/// A tight limb reaches one past its width, so the value can reach p and
/// above.  As `fiat_p521_to_bytes` does, this subtracts p, limb by limb
/// with the borrow carried, then adds p back if that borrowed out, which
/// leaves each limb within its width; then it packs the limbs into words.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < FE_LIMBS, so limb i spans bits offset(i) < offset(i + 1) <= 521: its words offset(i) / 64 and, where it crosses one, the next are below 9, and 1 <= width < 64, shift < 64"
)]
fn words(x: &Fe) -> [u64; 9] {
    // Each limb of p is all ones across its width.
    let mut borrow: Limb = 0;
    let mut r = [0; FE_LIMBS];
    #[expect(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the mutable iterator"
    )]
    for i in 0..FE_LIMBS {
        let mask = (1 << (offset(i + 1) - offset(i))) - 1;
        let d;
        (d, borrow) = sub_borrow(x.0[i], mask, borrow);
        r[i] = d & mask;
    }
    let add_back = Limb::wrapping_sub(0, opaque(borrow as u8).into());
    let mut carry: Limb = 0;
    #[expect(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the mutable iterator"
    )]
    for i in 0..FE_LIMBS {
        let width = offset(i + 1) - offset(i);
        let mask = (1 << width) - 1;
        let s = r[i].wrapping_add(mask & add_back).wrapping_add(carry);
        carry = s >> width;
        r[i] = s & mask;
    }

    let mut z = [0u64; 9];
    for (i, limb) in r.iter().enumerate() {
        let (word, shift) = (offset(i) / 64, offset(i) % 64);
        let v = u64::from(*limb);
        z[word] |= v << shift;
        if shift + (offset(i + 1) - offset(i)) > 64 {
            z[word + 1] |= v >> (64 - shift);
        }
    }
    z
}

fn relax(x: &Fe) -> Loose {
    let mut r = Loose([0; FE_LIMBS]);
    fp::fiat_p521_relax(&mut r, x);
    r
}

fn carry(x: &Loose) -> Fe {
    let mut r = Fe([0; FE_LIMBS]);
    fp::fiat_p521_carry(&mut r, x);
    r
}

fn fe_mul(x: &Fe, y: &Fe) -> Fe {
    let mut r = Fe([0; FE_LIMBS]);
    fp::fiat_p521_carry_mul(&mut r, &relax(x), &relax(y));
    r
}

fn fe_sqr(x: &Fe) -> Fe {
    let mut r = Fe([0; FE_LIMBS]);
    fp::fiat_p521_carry_square(&mut r, &relax(x));
    r
}

fn fe_add(x: &Fe, y: &Fe) -> Fe {
    let mut r = Loose([0; FE_LIMBS]);
    fp::fiat_p521_add(&mut r, x, y);
    carry(&r)
}

fn fe_double(x: &Fe) -> Fe {
    fe_add(x, x)
}

fn fe_sub(x: &Fe, y: &Fe) -> Fe {
    let mut r = Loose([0; FE_LIMBS]);
    fp::fiat_p521_sub(&mut r, x, y);
    carry(&r)
}

fn fe_opp(x: &Fe) -> Fe {
    let mut r = Loose([0; FE_LIMBS]);
    fp::fiat_p521_opp(&mut r, x);
    carry(&r)
}

/// 1 if `x` is nonzero mod p, else 0.
fn nonzero(x: &Fe) -> u8 {
    let mut any = 0u64;
    for w in &words(x) {
        any |= *w;
    }
    opaque(((any | opaque(0u64.wrapping_sub(any))) >> 63) as u8)
}

/// 1 if `x` is nonzero, else 0.
fn nonzero_u8(x: u8) -> u8 {
    opaque(((u32::from(x) | opaque(0u32.wrapping_sub(x.into()))) >> 31) as u8)
}

/// `if_nonzero` if `flag` is 1, else `if_zero`.
fn select(flag: u8, if_zero: &Fe, if_nonzero: &Fe) -> Fe {
    let mut r = Fe([0; FE_LIMBS]);
    fp::fiat_p521_selectznz(&mut r.0, flag, &if_zero.0, &if_nonzero.0);
    r
}

/// `if_nonzero` if `flag` is 1, else `if_zero`.
fn select_point(flag: u8, if_zero: &[Fe; 3], if_nonzero: &[Fe; 3]) -> [Fe; 3] {
    let [x0, y0, z0] = if_zero;
    let [x1, y1, z1] = if_nonzero;
    [
        select(flag, x0, x1),
        select(flag, y0, y1),
        select(flag, z0, z1),
    ]
}

fn coords(p: &[u64; 27]) -> [Fe; 3] {
    fes(p)
}

/// Split packed affine and Jacobian points into their field elements.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "W = 9 * M, so i < M implies 9 * i + 8 < W"
)]
fn fes<const M: usize, const W: usize>(words: &[u64; W]) -> [Fe; M] {
    const { assert!(W == 9 * M) };
    core::array::from_fn(|i| {
        let j = 9 * i;
        fe(&[
            words[j],
            words[j + 1],
            words[j + 2],
            words[j + 3],
            words[j + 4],
            words[j + 5],
            words[j + 6],
            words[j + 7],
            words[j + 8],
        ])
    })
}

fn point(p: &[Fe; 3]) -> [u64; 27] {
    let mut r = [0u64; 27];
    r[..9].copy_from_slice(&words(&p[0]));
    r[9..18].copy_from_slice(&words(&p[1]));
    r[18..].copy_from_slice(&words(&p[2]));
    r
}

/// n_521, the group order, as little-endian words.
pub(crate) const N: [u64; 9] = [
    0xbb6f_b71e_9138_6409,
    0x3bb5_c9b8_899c_47ae,
    0x7fcc_0148_f709_a5d0,
    0x5186_8783_bf2f_966b,
    0xffff_ffff_ffff_fffa,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0000_01ff,
];

const N_MINUS_2: [u64; 9] = [
    0xbb6f_b71e_9138_6407,
    0x3bb5_c9b8_899c_47ae,
    0x7fcc_0148_f709_a5d0,
    0x5186_8783_bf2f_966b,
    0xffff_ffff_ffff_fffa,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0000_01ff,
];

/// (n_521 - 1) / 2
const HALF_N: [u64; 9] = [
    0x5db7_db8f_489c_3204,
    0x1dda_e4dc_44ce_23d7,
    0xbfe6_00a4_7b84_d2e8,
    0x28c3_43c1_df97_cb35,
    0xffff_ffff_ffff_fffd,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0000_00ff,
];

/// 1, as little-endian words.
const ONE: [u64; 9] = [1, 0, 0, 0, 0, 0, 0, 0, 0];

/// 2^1152 mod n_521, the Montgomery factor squared.
const MM: [u64; 9] = [
    0x137c_d04d_cf15_dd04,
    0xf707_badc_e554_7ea3,
    0x12a7_8d38_7945_73ff,
    0xd372_1ef5_57f7_5e06,
    0xdd6e_23d8_2e49_c7db,
    0xcff3_d142_b775_6e3e,
    0x5bcc_6d61_a8e5_67bc,
    0x2d8e_03d1_492d_0d45,
    0x0000_0000_0000_003d,
];

/// -n_521^-1 mod 2^b, for b bits a limb: correct to 5 bits, then Newton's
/// iteration doubles that each time.
const N_INV_NEG: Limb = {
    let n = N[0] as Limb;
    let mut inv = n.wrapping_mul(3) ^ 2;
    let mut i = 0;
    while i < 4 {
        inv = inv.wrapping_mul(Limb::wrapping_sub(2, n.wrapping_mul(inv)));
        i += 1;
    }
    Limb::wrapping_sub(0, inv)
};

/// 2^521 - n_521, as little-endian words.
const C: [u64; 9] = [
    0x4490_48e1_6ec7_9bf7,
    0xc44a_3647_7663_b851,
    0x8033_feb7_08f6_5a2f,
    0xae79_787c_40d0_6994,
    0x0000_0000_0000_0005,
    0,
    0,
    0,
    0,
];

/// Checks each routine against s2n-bignum's: word for word, except the
/// scalar multiplication, by the point it represents.
///
/// Inputs that are secret in `mid::p521` are marked secret, so under
/// `admin/ctgrind` these also check each routine is constant time in them.
// `test` alone, so Clippy sees a test module and lets it panic.
#[cfg(test)]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[path = "p521/test.rs"]
mod test;
