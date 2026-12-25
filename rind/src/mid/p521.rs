// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::ops::Range;

#[cfg(not(any(rind_backend = "arm", rind_backend = "portable")))]
use JacobianPoint as PublicSum;

use super::util;
use crate::error::{Error, KeyFormatError};
use crate::low;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
use crate::low::P521PublicSum as PublicSum;
use crate::mid::rng::{RandomSource, SystemRandom};

mod precomp;

/// A P-521 public key.
#[derive(Clone, Debug)]
pub(crate) struct PublicKey {
    point: AffinePoint,
}

impl PublicKey {
    pub(crate) const BYTES: usize = 1 + FieldElement::BYTES + FieldElement::BYTES;

    /// Create a P-521 [`PublicKey`] from a byte slice.
    ///
    /// This must be exactly 133 bytes in length, using the X9.62
    /// uncompressed encoding.  An error is returned if a coordinate
    /// is not below the field prime, or the point is not on the curve.
    pub(crate) fn from_x962_uncompressed(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        let point = AffinePoint::from_x962_uncompressed(bytes)?;
        Ok(Self { point })
    }

    /// Decompress an X9.62 compressed point to its uncompressed encoding,
    /// written to the start of `output`, which
    /// [`Self::from_x962_uncompressed`] takes.
    ///
    /// An error is returned unless `bytes` is 67 bytes with tag 2 or 3, its
    /// `x` is below the field prime, and a point on the curve has that `x`.
    pub(crate) fn decompress<'a>(bytes: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = low::Entry::new_public();
        let point = AffinePoint::from_x962_compressed(bytes)?;
        // A `let`-`else` rather than `ok_or` and `?`, which Aeneas cannot
        // translate for a mutable borrow, so `proofs/` can prove it.
        let Some(output) = output.get_mut(..Self::BYTES) else {
            return Err(Error::WrongLength);
        };
        output.copy_from_slice(&point.as_bytes_uncompressed());
        Ok(output)
    }
}

/// A P-521 public key for ECDSA verification.
///
/// The first verification and concurrent readers use a transient width-5
/// table. The second verification builds four slices for all later uses.
#[derive(Clone, Debug)]
pub(crate) struct VerifyingKey {
    point: AffinePoint,
    slices: low::ReuseCache<[AffinePoint; 16]>,
}

impl VerifyingKey {
    /// Create a [`VerifyingKey`] as [`PublicKey::from_x962_uncompressed`] does.
    pub(crate) fn from_x962_uncompressed(bytes: &[u8]) -> Result<Self, Error> {
        low::Entry::assert_held();
        let PublicKey { point } = PublicKey::from_x962_uncompressed(bytes)?;
        Ok(Self {
            point,
            slices: low::ReuseCache::new(),
        })
    }

    pub(crate) fn raw_ecdsa_verify(&self, r: &Scalar, s: &Scalar, e: &Scalar) -> Result<(), Error> {
        // 4. Compute: u1 = e s^-1 mod n and u2 = r s^−1 mod n
        let s_inv = s.inv().as_mont();
        let u1 = s_inv.mont_mul(&e.as_mont()).demont();
        let u2 = s_inv.mont_mul(&r.as_mont()).demont();

        // 5. Compute: R = (xR, yR) = u1 G + u2 QU
        //  If R = O, output "invalid" and stop.
        let slices = self.slices.get_or_build(|| self.point.build_slices());
        let point = self.point.public_mul_base_add(&u1, &u2, slices);

        if point.public_is_infinity() {
            return Err(Error::BadSignature);
        }

        // 6. Convert the field element xR to an integer xR using the conversion routine specified in Section 2.3.9.
        // 7. Set v = xR mod n.
        // 8. Compare v and r — if v = r, output "valid", and if v != r, output "invalid".
        match point.public_x_is(r) {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }
}

/// A P-521 private key.
///
/// `agreement::PrivateKey` holds one for Diffie-Hellman. It is not wiped on
/// drop: the public keys holding one wipe it, and an ECDSA nonce is one too,
/// which lives only for the signing call.
pub(crate) struct PrivateKey {
    scalar: Scalar,
}

impl PrivateKey {
    /// Generate a new random private key using the system RNG.
    pub(crate) fn new_random() -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Self::generate(&mut SystemRandom)
    }

    /// Derive the corresponding public key, and return it in
    /// X9.62 uncompressed encoding.
    pub(crate) fn public_key_uncompressed(&self) -> [u8; PublicKey::BYTES] {
        let _entry = low::Entry::new_secret();
        self.public_point().as_bytes_uncompressed()
    }

    /// Do the Diffie-Hellman operation.
    ///
    /// `peer` is the peer's public key (and this type means it was
    /// already checked to be on the curve.)
    ///
    /// Returns a [`SharedSecret`].  May return an error in fault conditions.
    pub(crate) fn diffie_hellman(&self, peer: &PublicKey) -> Result<SharedSecret, Error> {
        let _entry = low::Entry::new_secret();
        let result = JacobianPoint::multiply(&self.scalar, &peer.point).as_affine();
        match low::ct::into_public(result.on_curve()) {
            true => Ok(SharedSecret(result.x().as_bytes())),
            false => Err(Error::Fault),
        }
    }

    #[expect(
        clippy::panic,
        reason = "only a fault reaches the panic: a multiple of G by a scalar in [1, n) is on the curve"
    )]
    fn public_point(&self) -> AffinePoint {
        let point = JacobianPoint::base_multiply(&self.scalar).as_affine();
        let point = low::ct::into_public(point);
        match point.on_curve() {
            true => point,
            false => panic!("internal fault"),
        }
    }

    /// Draws a scalar as RFC6979's `bits2int` does: the leftmost 521 bits
    /// of 66 random bytes, retried until it is in range.
    ///
    /// Through `Rfc6979`, this is RFC6979's nonce generation; from the
    /// system RNG, it is a uniform key.
    fn generate(rng: &mut impl RandomSource) -> Result<Self, Error> {
        for _ in 0..64 {
            let mut r = [0u8; Scalar::BYTES];
            rng.fill(&mut r)?;
            low::ct::secret_slice(&mut r);
            if let Ok(p) = Self::from_draw(&r) {
                return Ok(p);
            }
        }

        Err(Error::RngFailed)
    }

    /// The key whose scalar is the leftmost 521 bits of `r`, if it is in
    /// range.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::unwrap_used,
        reason = "r is Scalar::BYTES = 66 bytes, within the 72 a u64x9 holds, i + 1 < 9, and EXCESS_BITS is under 64"
    )]
    fn from_draw(r: &[u8; Scalar::BYTES]) -> Result<Self, Error> {
        let words = util::big_endian_slice_any_size_to_u64x9(r).unwrap();
        let mut shifted = [0u64; 9];
        #[allow(
            clippy::needless_range_loop,
            reason = "indexed rather than `iter_mut`, which Aeneas cannot translate"
        )]
        for i in 0..8 {
            shifted[i] =
                (words[i] >> Scalar::EXCESS_BITS) | (words[i + 1] << (64 - Scalar::EXCESS_BITS));
        }
        shifted[8] = words[8] >> Scalar::EXCESS_BITS;
        Scalar(shifted).into_range_check().map(|scalar| Self {
            scalar: low::ct::into_secret(scalar),
        })
    }

    /// Decode a private key as [`StaticPrivateKey::from_bytes`] does.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        Scalar::from_bytes_checked(bytes).map(|scalar| Self {
            scalar: low::ct::into_secret(scalar),
        })
    }

    /// Return a fixed-length encoding of this private key's value, still secret.
    pub(crate) fn secret_bytes(&self) -> [u8; Scalar::BYTES] {
        self.scalar.as_bytes()
    }
}

impl fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrivateKey").finish_non_exhaustive()
    }
}

/// A P-521 static private key.
///
/// This backs ECDSA, so it can be serialized and deserialized.
pub(crate) struct StaticPrivateKey(PrivateKey);

impl StaticPrivateKey {
    /// Generate a new random private key using the system RNG.
    #[cfg(test)]
    pub(crate) fn new_random() -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Self::generate(&mut SystemRandom)
    }

    /// Decode a private key from `bytes`.
    ///
    /// `bytes` may be larger or smaller than the size of `n`: excess bytes
    /// must be zero.  If given a variable-sized input, this is deemed a
    /// non-secret property.  Prefer to use fixed-sized inputs.
    ///
    /// An error is returned if the magnitude of the value is larger than
    /// `n` (ie, the input is never reduced mod n),  or the value is zero.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        // Not `.map(Self)`, whose constructor Aeneas names as P-256's does.
        Ok(Self(PrivateKey::from_bytes(bytes)?))
    }

    /// Return a fixed-length encoding of this private key's value, still secret.
    pub(crate) fn secret_bytes(&self) -> [u8; Scalar::BYTES] {
        self.0.secret_bytes()
    }

    /// Derive the corresponding public key, and return it in
    /// X9.62 uncompressed encoding.
    pub(crate) fn public_key_uncompressed(&self) -> [u8; PublicKey::BYTES] {
        let _entry = low::Entry::new_secret();
        self.0.public_point().as_bytes_uncompressed()
    }

    pub(crate) fn public_key_x_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        self.0.public_point().x_scalar()
    }

    pub(crate) fn generate(rng: &mut impl RandomSource) -> Result<Self, Error> {
        // Not `.map(Self)`, as in `from_bytes`.
        Ok(Self(PrivateKey::generate(rng)?))
    }

    pub(crate) fn raw_ecdsa_sign(&self, k: &Self, e: &Scalar, r: &Scalar) -> Scalar {
        // this is (e + r * d) / k
        let lhs_mont = self
            .0
            .scalar
            .as_mont()
            .mont_mul(&r.as_mont())
            .demont()
            .add(e)
            .as_mont();
        low::ct::into_public(k.0.scalar.inv().mont_mul(&lhs_mont))
    }
}

/// A shared secret output from a P-521 Diffie-Hellman operation.
///
/// It is not wiped on drop: `agreement::SharedSecret` wipes it.
pub(crate) struct SharedSecret(pub(crate) [u8; FieldElement::BYTES]);

#[derive(Clone, Copy, Debug, Default)]
struct AffinePoint {
    xy: [u64; 18],
}

impl AffinePoint {
    const X: Range<usize> = 0..9;
    const Y: Range<usize> = 9..18;

    #[expect(
        clippy::unwrap_used,
        reason = "x and y are FieldElement::BYTES = 66 bytes each, within the 72 a u64x9 holds"
    )]
    fn from_x962_uncompressed(bytes: &[u8]) -> Result<Self, Error> {
        match bytes.first() {
            Some(0x04) => (),
            Some(_) => return Err(KeyFormatError::Compressed.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        }

        if bytes.len() != PublicKey::BYTES {
            return Err(KeyFormatError::WrongLength.into());
        }

        let (_, xy) = bytes.split_at(1);
        let (x, y) = xy.split_at(FieldElement::BYTES);

        let x = util::big_endian_slice_any_size_to_u64x9(x).unwrap();
        let y = util::big_endian_slice_any_size_to_u64x9(y).unwrap();

        // A coordinate at or above p would be reduced, giving the point a
        // second encoding.  Public, so this need not be constant time.
        if !public_below_p(&x) || !public_below_p(&y) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        let point = Self::from_xy(FieldElement(x), FieldElement(y));

        if !point.on_curve() {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        Ok(point)
    }

    /// Decodes an X9.62 compressed point: `x`, and the parity of `y`.
    ///
    /// p is `2^521 - 1`, 3 mod 4, so a square's root is its
    /// `(p + 1) / 4 = 2^519`th power (Euler's criterion). The root is squared
    /// back, so an `x` with no point is refused rather than given one. No
    /// point of a curve of prime order has `y = 0`, so `y` and `p - y` differ
    /// in parity.
    #[expect(
        clippy::unwrap_used,
        reason = "x was checked to be FieldElement::BYTES = 66 bytes, within the 72 a u64x9 holds"
    )]
    fn from_x962_compressed(bytes: &[u8]) -> Result<Self, Error> {
        let (tag, x) = match bytes.split_first() {
            Some((&tag @ (0x02 | 0x03), x)) => (tag, x),
            Some(_) => return Err(KeyFormatError::PointEncoding.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        };
        if x.len() != FieldElement::BYTES {
            return Err(KeyFormatError::WrongLength.into());
        }
        let x = util::big_endian_slice_any_size_to_u64x9(x).unwrap();
        if !public_below_p(&x) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        let x = FieldElement(x);
        let rhs = x.sqr().add(&CURVE_A).mul(&x).add(&CURVE_B);
        let y = rhs.sqrt_candidate();
        if !y.sqr().public_eq(&rhs) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        // Negate and select, as P-256 does, rather than branch on the parity.
        let negated = y.negate();
        let flip = (y.0[0] ^ u64::from(tag)) & 1;
        let y = FieldElement::select(&y, &negated, flip as u8);
        Ok(Self::from_xy(x, y))
    }

    fn x_scalar(&self) -> Scalar {
        Scalar(self.x().0).reduce_mod_n()
    }

    fn from_xy(x: FieldElement, y: FieldElement) -> Self {
        let mut r = Self::default();
        r.xy[Self::X].copy_from_slice(&x.0[..]);
        r.xy[Self::Y].copy_from_slice(&y.0[..]);
        r
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..9, so the slice is 9 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xy[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 9..18, so the slice is 9 limbs"
    )]
    fn y(&self) -> FieldElement {
        FieldElement(self.xy[Self::Y].try_into().unwrap())
    }

    fn on_curve(&self) -> bool {
        // Compute the curve equation:
        //
        // y ^ 2 === x ^ 3 + ax + b
        //
        // all in GF(p)
        //

        let x = self.x();
        let rhs = x.sqr(); // x ^ 2
        let rhs = rhs.add(&CURVE_A); // x ^ 2 + a
        let rhs = rhs.mul(&x); // (x ^ 2 + a) * x   equiv  x ^ 3 + ax
        let rhs = rhs.add(&CURVE_B);

        let lhs = self.y().sqr();

        // Constant time, since `diffie_hellman` checks a secret point.
        low::bignum_eq(&lhs.0, &rhs.0)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "split_at_mut(1) leaves `indicator` one byte long"
    )]
    fn as_bytes_uncompressed(&self) -> [u8; PublicKey::BYTES] {
        let mut r = [0u8; PublicKey::BYTES];

        let (indicator, xy) = r.split_at_mut(1);
        let (x, y) = xy.split_at_mut(FieldElement::BYTES);
        indicator[0] = 0x04;
        x.copy_from_slice(&self.x().as_bytes());
        y.copy_from_slice(&self.y().as_bytes());
        r
    }

    #[cfg(test)]
    fn slow_multiply(&self, scalar: &Scalar) -> Self {
        let mut result = JacobianPoint::infinity();
        let mut j = *self;

        for bit in scalar.bits() {
            if bit == 1 {
                result = result.public_add_affine(&j);
            }
            j = JacobianPoint::from_affine(&j).double().as_affine();
        }

        result.as_affine()
    }

    /// Returns table[i - 1] if index > 0, or else the affine point at infinity
    fn lookup_comb(table: &[u64; 288], index: u8) -> Self {
        let mut r = Self::default();
        low::bignum_aff_point_select_p521(&mut r.xy, table, index);
        r
    }

    /// Returns table[i - 1] for a public index > 0
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "a nonzero width-5 NAF or Booth digit has magnitude 1 to 16, so offs + 18 <= 288"
    )]
    fn public_lookup_comb(table: &[u64; 288], index: u8) -> Self {
        let offs = (index - 1) as usize * 18;
        let mut r = Self::default();
        r.xy.copy_from_slice(&table[offs..offs + 18]);
        r
    }

    fn negate_y(&mut self) {
        let neg_y = self.y().negate();
        self.xy[Self::Y].copy_from_slice(&neg_y.0);
    }

    fn maybe_negate_y(&mut self, sign: u8) {
        let y = self.y();
        let neg_y = y.negate();
        let result = FieldElement::select(&y, &neg_y, sign);
        self.xy[Self::Y].copy_from_slice(&result.0);
    }

    fn public_mul_base_add(
        &self,
        g: &Scalar,
        p: &Scalar,
        slices: Option<&[Self; 16]>,
    ) -> JacobianPoint {
        match slices {
            Some(table) => JacobianPoint::public_sliced_multiply(g, p, table),
            None => JacobianPoint::public_twin_multiply(g, p, &self.public_odd_multiples()),
        }
    }

    /// P, 3P, ..., 15P: the odd multiples a width-5 NAF digit picks, in
    /// affine form so that each is added by `p521_jmixadd`.
    ///
    /// Each sum adds 2P to an odd multiple below n, never equal, as
    /// `p521_jadd` requires, and none is at infinity.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i is in 1..8, the length of `multiples`"
    )]
    fn public_odd_multiples(&self) -> [Self; 8] {
        let p = JacobianPoint::from_affine(self);
        let p2 = p.double();
        let mut multiples = [p; 8];
        for i in 1..multiples.len() {
            multiples[i] = multiples[i - 1].add(&p2);
        }
        JacobianPoint::public_batch_as_affine(&multiples)
    }

    /// Slice j holds the first four odd multiples of 2^(131j) P. Each base
    /// still has prime order n, so adding twice the base to 1, 3 or 5 times
    /// it never doubles or gives infinity. Batch all four slices together.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "4*j..4*j+4 is within 0..16 for j in 0..4"
    )]
    fn build_slices(&self) -> [Self; 16] {
        let mut base = JacobianPoint::from_affine(self);
        let mut multiples = [base; 16];
        for j in 0..4 {
            if j != 0 {
                base.double_inplace_n(131);
            }
            let twice = base.double();
            let i = 4 * j;
            multiples[i] = base;
            multiples[i + 1] = base.add(&twice);
            multiples[i + 2] = multiples[i + 1].add(&twice);
            multiples[i + 3] = multiples[i + 2].add(&twice);
        }
        JacobianPoint::public_batch_as_affine(&multiples)
    }
}

/// A point in Jacobian coordinates, at infinity when z is zero.
///
/// s2n-bignum's P-521 point routines require a nonzero z, and the two
/// points of an addition to differ and not be opposites, so the callers
/// here keep to those.
#[derive(Clone, Copy, Debug)]
struct JacobianPoint {
    xyz: [u64; 27],
}

impl JacobianPoint {
    const X: Range<usize> = 0..9;
    const Y: Range<usize> = 9..18;
    const XY: Range<usize> = 0..18;
    const Z: Range<usize> = 18..27;

    fn infinity() -> Self {
        Self { xyz: [0; 27] }
    }

    fn public_is_infinity(&self) -> bool {
        self.z().public_eq(&FieldElement::default())
    }

    /// 1 if this point is at infinity, else 0, in constant time.
    fn is_infinity(&self) -> u8 {
        low::bignum_eq(&self.z().0, &[0; 9]) as u8
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..9, so the slice is 9 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xyz[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 9..18, so the slice is 9 limbs"
    )]
    fn y(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Y].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Z is 18..27, so the slice is 9 limbs"
    )]
    fn z(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Z].try_into().unwrap())
    }

    /// `scalar * G`, for a `scalar` below n, by the comb layout of aws-lc's
    /// `ec_nistp_scalar_mul_base`.
    ///
    /// Window `w` of the 105 Booth-recoded 5-bit windows is `4j + t` for
    /// one tooth `t` in 0..4, and table `j` holds its multiples of
    /// `2^(20j) G`.  So each tooth's windows are added straight from the
    /// tables, and the 5 doublings between teeth supply the `2^(5t)`: 15
    /// doublings in all, rather than 520.
    ///
    /// No addition doubles or cancels, which `p521_jmixadd` cannot.  Scaled
    /// by `2^(-5t)`, the accumulator and the table point are sums of signed
    /// digits of distinct windows, so their sum and difference are nonzero
    /// integers unless one is zero, which is handled apart as infinity.
    /// Until window 104, which is added last, the accumulator is below
    /// `16/31 * 2^520` and the table point below `2^505`, so neither sum
    /// nor difference reaches n.  Window 104's digit `d` is at most 2: an
    /// equal accumulator would be `d * 2^520 - n`, out of its range for
    /// `d = 1` and making `scalar` `2^522 - n` for `d = 2`, and an opposite
    /// one would make `scalar` a multiple of n.
    ///
    /// The windows and tables are indexed rather than zipped, which Aeneas
    /// cannot translate.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "j < 27, the number of comb tables, tooth < 4, and w = 4 * j + tooth is read only when under 105, the number of windows"
    )]
    fn base_multiply(scalar: &Scalar) -> Self {
        let windows = scalar.booth_w5();

        let mut result = Self::infinity();
        for tooth in (0..4).rev() {
            if tooth != 3 {
                // `p521_jdouble` requires a nonzero z, so infinity is kept.
                let mut doubled = result;
                doubled.double_inplace_n(5);
                result = Self::select(&doubled, &result, result.is_infinity());
            }

            // Only tooth 0 has a window, 104, in the last table.
            for j in 0..27 {
                let w = 4 * j + tooth;
                if w < 105 {
                    let (digit, sign) = windows[w];
                    let table = &precomp::CURVE_GENERATOR_PRECOMP_COMB[j];
                    let mut tmp = AffinePoint::lookup_comb(table, digit);
                    tmp.maybe_negate_y(sign);
                    result.add_inplace_affine(&tmp, digit);
                }
            }
        }

        result
    }

    /// `scalar * point`, by s2n-bignum's `p521_jscalarmul`.
    fn multiply(scalar: &Scalar, point: &AffinePoint) -> Self {
        let mut r = Self::infinity();
        low::p521_jscalarmul(&mut r.xyz, &scalar.0, &Self::from_affine(point).xyz);
        r
    }

    /// `g * G + p * P` for public scalars, using width-5 NAFs over the
    /// first comb table and P's transient odd multiples.
    fn public_twin_multiply(g: &Scalar, p: &Scalar, odd_multiples: &[AffinePoint; 8]) -> Self {
        let g_digits = g.public_naf::<5, 522>();
        let p_digits = p.public_naf::<5, 522>();
        Self::public_twin_multiply_naf(&g_digits, &p_digits, odd_multiples)
    }

    /// The portable one-shot walk converts the two small tables once,
    /// avoiding repeated conversions and negations in word coordinates.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "i < 8 selects the even rows of the first 16-entry comb table"
    )]
    fn public_twin_multiply_naf(
        g_digits: &[i8; 522],
        p_digits: &[i8; 522],
        odd_multiples: &[AffinePoint; 8],
    ) -> Self {
        let g = core::array::from_fn(|i| {
            AffinePoint::public_lookup_comb(
                &precomp::CURVE_GENERATOR_PRECOMP_COMB[0],
                (2 * i + 1) as u8,
            )
            .xy
        });
        let p = core::array::from_fn(|i| odd_multiples[i].xy);
        Self {
            xyz: PublicSum::from_nafs(g_digits, &g, p_digits, &p).into_words(),
        }
    }

    /// Aeneas translates indexing but not zip.
    #[cfg(not(any(rind_backend = "arm", rind_backend = "portable")))]
    #[expect(
        clippy::indexing_slicing,
        reason = "both NAFs have 522 digits and each magnitude is at most 15, so i < 8"
    )]
    fn public_twin_multiply_naf(
        g_digits: &[i8; 522],
        p_digits: &[i8; 522],
        odd_multiples: &[AffinePoint; 8],
    ) -> Self {
        let g_multiples = &precomp::CURVE_GENERATOR_PRECOMP_COMB[0];

        let mut result = Self::infinity();
        for i in (0..g_digits.len()).rev() {
            let (g_digit, p_digit) = (&g_digits[i], &p_digits[i]);
            // `p521_jdouble` requires a nonzero z.
            if !result.public_is_infinity() {
                result = result.double();
            }
            if *p_digit != 0 {
                let i = usize::from(p_digit.unsigned_abs() / 2);
                let mut term = odd_multiples[i];
                if *p_digit < 0 {
                    term.negate_y();
                }
                result = result.public_add_affine(&term);
            }
            if *g_digit != 0 {
                let mut term = AffinePoint::public_lookup_comb(g_multiples, g_digit.unsigned_abs());
                if *g_digit < 0 {
                    term.negate_y();
                }
                result = result.public_add_affine(&term);
            }
        }
        result
    }

    /// Split one width-4 NAF at bits 131, 262 and 393. Zero-extend the
    /// 522 digits to 4 * 131 + 1 so the top slice includes offset 131.
    /// Horner's rule shares the doublings across all four slices and G.
    fn public_sliced_multiply(g: &Scalar, p: &Scalar, table: &[AffinePoint; 16]) -> Self {
        let windows = g.booth_w5();
        let digits = p.public_naf::<4, 525>();
        #[cfg_attr(
            not(any(rind_backend = "arm", rind_backend = "portable")),
            expect(clippy::use_self, reason = "PublicSum is a different type on portable")
        )]
        let mut result = PublicSum::infinity().public_add_slice_digit(table, 12, digits[524]);
        #[expect(
            clippy::indexing_slicing,
            clippy::arithmetic_side_effects,
            reason = "i < 131 so i + 393 <= 523"
        )]
        for i in (0..131).rev() {
            // p521_jdouble requires a nonzero z, including after cancellation.
            if !result.public_is_infinity() {
                result = result.double();
            }
            result = result.public_add_slice_digit(table, 0, digits[i]);
            result = result.public_add_slice_digit(table, 4, digits[i + 131]);
            result = result.public_add_slice_digit(table, 8, digits[i + 262]);
            result = result.public_add_slice_digit(table, 12, digits[i + 393]);
            result = result.public_add_tooth(&windows, i);
        }
        #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
        let result = Self {
            xyz: result.into_words(),
        };
        result
    }
}

// Keep both public walks in the backend's native coordinates. The
// portable backend converts to words only once, at the end of the sum.
impl PublicSum {
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    fn public_add_affine(&self, p: &AffinePoint) -> Self {
        self.add(&p.xy)
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "start is 0, 4, 8 or 12 and the width-4 digit has magnitude at most 7"
    )]
    fn public_add_slice_digit(&self, table: &[AffinePoint; 16], start: usize, digit: i8) -> Self {
        if digit == 0 {
            return *self;
        }
        let mut point = table[start + usize::from(digit.unsigned_abs() / 2)];
        if digit < 0 {
            point.negate_y();
        }
        self.public_add_affine(&point)
    }

    /// Window 4j + t has weight 2^(20j + 5t). Row j supplies the first
    /// factor and the remaining doublings supply the second. Unlike the
    /// fixed-base comb, the accumulator may equal the selected point.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "j < 27, tooth < 4 and w is checked against the 105 windows"
    )]
    fn public_add_tooth(&self, windows: &[(u8, u8); 105], offset: usize) -> Self {
        if offset > 15 || !offset.is_multiple_of(5) {
            return *self;
        }
        let tooth = offset / 5;
        let mut result = *self;
        for j in 0..27 {
            let w = 4 * j + tooth;
            if w < 105 {
                let (digit, sign) = windows[w];
                if digit != 0 {
                    let table = &precomp::CURVE_GENERATOR_PRECOMP_COMB[j];
                    let mut point = AffinePoint::public_lookup_comb(table, digit);
                    if sign != 0 {
                        point.negate_y();
                    }
                    result = result.public_add_affine(&point);
                }
            }
        }
        result
    }
}

impl JacobianPoint {
    /// `self + p`, for any points, including at infinity, equal, or opposite.
    ///
    /// `p521_jmixadd` is proven only for unequal points, so points with the
    /// same x never reach it.
    #[cfg(any(test, not(any(rind_backend = "arm", rind_backend = "portable"))))]
    fn public_add_affine(&self, p: &AffinePoint) -> Self {
        if self.public_is_infinity() {
            return Self::from_affine(p);
        }

        // `p` scaled to this point's z.
        let z2 = self.z().sqr();
        if !p.x().mul(&z2).public_eq(&self.x()) {
            return self.add_affine(p);
        }
        match p.y().mul(&z2.mul(&self.z())).public_eq(&self.y()) {
            true => self.double(),
            false => Self::infinity(),
        }
    }

    fn from_affine(p: &AffinePoint) -> Self {
        let mut xyz = [0; 27];
        xyz[Self::XY].copy_from_slice(&p.xy);
        xyz[Self::Z].copy_from_slice(&CURVE_ONE.0);
        Self { xyz }
    }

    fn as_affine(&self) -> AffinePoint {
        self.as_affine_by(&self.z().inv())
    }

    /// `points` in affine form, none at infinity, by one inversion of the
    /// product of their z's (Montgomery's trick).
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "N is 8 or 16, i < N, and i - 1 is used only for i >= 1"
    )]
    fn public_batch_as_affine<const N: usize>(points: &[Self; N]) -> [AffinePoint; N] {
        // `prefix[i]` is the product of the z's before `points[i]`.
        let mut prefix = [CURVE_ONE; N];
        for i in 1..prefix.len() {
            prefix[i] = prefix[i - 1].mul(&points[i - 1].z());
        }
        let mut inv = prefix[N - 1].mul(&points[N - 1].z()).inv();

        let mut r = [AffinePoint::default(); N];
        for i in (0..r.len()).rev() {
            // `inv` is the inverse of the z's up to `points[i]`.
            r[i] = points[i].as_affine_by(&inv.mul(&prefix[i]));
            inv = inv.mul(&points[i].z());
        }
        r
    }

    /// This point in affine form, given the inverse of its z.
    fn as_affine_by(&self, z_inv: &FieldElement) -> AffinePoint {
        // recover (x, y) from (x / z ^ 2, x / z ^ 3, z)
        let z2_inv = z_inv.sqr();
        let z3_inv = z2_inv.mul(z_inv);

        let x = self.x().mul(&z2_inv);
        let y = self.y().mul(&z3_inv);

        AffinePoint::from_xy(x, y)
    }

    /// Whether this point's x, reduced mod n, is `r`, for a point not at
    /// infinity.
    ///
    /// x = X / z², so this checks X = r * z², and (r + n) * z² when that is
    /// below p, the only other x that reduces to `r`. Unlike computing x,
    /// that needs no inversion.
    #[expect(clippy::indexing_slicing, reason = "i < 9, the limb count")]
    fn public_x_is(&self, r: &Scalar) -> bool {
        let z2 = self.z().sqr();
        let is = |x: [u64; 9]| FieldElement(x).mul(&z2).public_eq(&self.x());
        if is(r.0) {
            return true;
        }
        // Both are below 2^521, so the sum cannot carry out of the words.
        let mut r_plus_n = [0; 9];
        let mut carry = false;
        for i in 0..9 {
            let (s, c1) = r.0[i].overflowing_add(CURVE_ORDER[i]);
            let (s, c2) = s.overflowing_add(u64::from(carry));
            r_plus_n[i] = s;
            carry = c1 | c2;
        }
        public_below_p(&r_plus_n) && is(r_plus_n)
    }

    #[must_use]
    fn double(&self) -> Self {
        let mut tmp = Self::infinity();
        low::p521_jdouble(&mut tmp.xyz, &self.xyz);
        tmp
    }

    fn double_inplace_n(&mut self, n: usize) {
        for _ in 0..n {
            let tmp = *self;
            low::p521_jdouble(&mut self.xyz, &tmp.xyz);
        }
    }

    /// Adds `p`, a table entry for `digit`, which is zero when `digit` is zero.
    ///
    /// `p521_jmixadd` requires a nonzero z, so the sum is `p` itself when
    /// this point is at infinity, and this point when `digit` is zero.
    fn add_inplace_affine(&mut self, p: &AffinePoint, digit: u8) {
        let sum = self.add_affine(p);
        let sum = Self::select(&sum, &Self::from_affine(p), self.is_infinity());
        *self = Self::select(self, &sum, digit);
    }

    #[must_use]
    fn add_affine(&self, p: &AffinePoint) -> Self {
        let mut r = Self::infinity();
        low::p521_jmixadd(&mut r.xyz, &self.xyz, &p.xy);
        r
    }

    #[must_use]
    fn add(&self, p: &Self) -> Self {
        let mut r = Self::infinity();
        low::p521_jadd(&mut r.xyz, &self.xyz, &p.xyz);
        r
    }

    /// Return p0 if select == 0, p1 otherwise
    #[must_use]
    fn select(p0: &Self, p1: &Self, select: u8) -> Self {
        let mut r = Self::infinity();
        let select = select as u64;
        low::bignum_mux(select, &mut r.xyz[..], &p1.xyz[..], &p0.xyz[..]);
        r
    }
}

/// Whether `v` is below p, for public `v`.
///
/// A loop from the top limb rather than `Iterator::lt`, which Aeneas cannot
/// translate.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 9, so j = 8 - i is a limb index"
)]
fn public_below_p(v: &[u64; 9]) -> bool {
    for i in 0..9 {
        let j = 8 - i;
        if v[j] != CURVE_PRIME[j] {
            return v[j] < CURVE_PRIME[j];
        }
    }
    false
}

/// An element of GF(p), fully reduced.  P-521's prime is a Mersenne prime,
/// so its arithmetic is direct rather than Montgomery's.
#[derive(Clone, Copy, Debug, Default)]
struct FieldElement([u64; 9]);

impl FieldElement {
    const BYTES: usize = 66;

    /// Big-endian, from the 72 bytes of the words, whose top 7 bits are zero.
    #[expect(
        clippy::unwrap_used,
        reason = "the slice is the last 66 of 72 bytes, Self::BYTES long"
    )]
    fn as_bytes(&self) -> [u8; Self::BYTES] {
        util::u64x9_to_big_endian(&self.0)[72 - Self::BYTES..]
            .try_into()
            .unwrap()
    }

    fn inv(&self) -> Self {
        let mut r = Self::default();
        low::bignum_inv_p521(&mut r.0, &self.0);
        r
    }

    /// Squaring mod p521
    fn sqr(&self) -> Self {
        let mut r = Self::default();
        low::bignum_sqr_p521(&mut r.0, &self.0);
        r
    }

    /// `self^(2^519)`, the square root of `self` when it has one, as p is
    /// 3 mod 4 and `(p + 1) / 4 = 2^519`.
    fn sqrt_candidate(&self) -> Self {
        let mut r = *self;
        for _ in 0..519 {
            r = r.sqr();
        }
        r
    }

    /// Addition mod p521
    fn add(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_add_p521(&mut r.0, &self.0, &other.0);
        r
    }

    /// Multiplication mod p521
    fn mul(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_mul_p521(&mut r.0, &self.0, &other.0);
        r
    }

    fn negate(&self) -> Self {
        let mut r = Self::default();
        low::bignum_neg_p521(&mut r.0, &self.0);
        r
    }

    /// Public equality
    fn public_eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }

    /// Return p0 if select == 0, p1 otherwise
    fn select(p0: &Self, p1: &Self, select: u8) -> Self {
        let mut r = Self::default();
        let select = select as u64;
        low::bignum_mux(select, &mut r.0[..], &p1.0[..], &p0.0[..]);
        r
    }
}

#[derive(Default)]
pub(crate) struct Scalar([u64; 9]);

// SAFETY: plain words, so all zeroes is a value it can hold.
low::zeroable!(unsafe impl Zeroable for Scalar);

impl Scalar {
    pub(crate) const BYTES: usize = 66;

    /// The bits of `BYTES` above n's 521.
    const EXCESS_BITS: u32 = 7;

    /// Create a scalar from the given slice, which can be any size.
    ///
    /// If it is larger than 72 bytes, the leading bytes must be
    /// zero (this is deemed a non-secret property).
    ///
    /// This returns an error if the scalar is zero or larger than
    /// the curve order.
    pub(crate) fn from_bytes_checked(bytes: &[u8]) -> Result<Self, Error> {
        let full = Self(
            util::big_endian_slice_any_size_to_u64x9(bytes)
                .ok_or(KeyFormatError::ScalarOutOfRange)?,
        );

        full.into_range_check()
    }

    pub(crate) fn from_bytes_reduced(bytes: &[u8]) -> Result<Self, Error> {
        Ok(
            Self(util::big_endian_slice_any_size_to_u64x9(bytes).ok_or(Error::WrongLength)?)
                .reduce_mod_n(),
        )
    }

    fn into_range_check(self) -> Result<Self, Error> {
        let reduced = self.reduce_mod_n();

        // Whether a scalar is in range is public: a key or signature is refused
        // on it, and a rejected nonce candidate says nothing of the one accepted.
        // In words, 0 or 1, each hidden as it is widened: two bools merged
        // become a condition register bit on PowerPC, which without `isel`
        // it turns back into a word with a branch.
        let equal = low::ct::opaque(u64::from(reduced.private_eq(&self)));
        let zero = low::ct::opaque(u64::from(self.is_zero()));
        let in_range = equal & (zero ^ 1);
        match low::ct::into_public(in_range) {
            1 => Ok(self),
            _ => Err(KeyFormatError::ScalarOutOfRange.into()),
        }
    }

    #[expect(
        clippy::unwrap_used,
        reason = "the slice is the last 66 of 72 bytes, Self::BYTES long"
    )]
    pub(crate) fn as_bytes(&self) -> [u8; Self::BYTES] {
        util::u64x9_to_big_endian(&self.0)[72 - Self::BYTES..]
            .try_into()
            .unwrap()
    }

    #[cfg(test)]
    fn small_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0, 0, 0, 0])
    }

    /// Private test for zero
    pub(crate) fn is_zero(&self) -> bool {
        self.private_eq(&Self::default())
    }

    /// Private equality
    fn private_eq(&self, other: &Self) -> bool {
        low::bignum_eq(&self.0, &other.0)
    }

    /// Reduce mod n (curve order)
    fn reduce_mod_n(&self) -> Self {
        let mut r = Self::default();
        low::bignum_mod_n521(&mut r.0, &self.0);
        r
    }

    /// Remove one montgomery factor mod n
    fn demont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_demont(&mut r.0, &self.0, &CURVE_ORDER);
        r
    }

    /// Add a montgomery factor mod n
    fn as_mont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_montmul(&mut r.0, &self.0, &CURVE_ORDER_MM, &CURVE_ORDER);
        r
    }

    /// Return 2^1152 mod n, ie MM mod n
    #[cfg(test)]
    fn montifier() -> Self {
        let mut r = Self::default();
        let mut tmp = Self::default();
        low::bignum_montifier(&mut r.0, &CURVE_ORDER, &mut tmp.0);
        r
    }

    /// Montgomery multiplication mod n
    ///
    /// Assumes `self` and `other` are in montgomery domain.
    /// Result is in montgomery domain.
    fn mont_mul(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_montmul(&mut r.0, &self.0, &other.0, &CURVE_ORDER);
        r
    }

    /// Find the multiplicative inverse of `self` mod n, in constant time
    pub(crate) fn inv(&self) -> Self {
        let mut r = Self::default();
        let mut temp = [0u64; 9 * 3];
        low::bignum_modinv(&mut r.0, &self.0, &CURVE_ORDER, &mut temp);
        r
    }

    /// Add `self` + `other` mod n
    fn add(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_modadd(&mut r.0, &self.0, &other.0, &CURVE_ORDER);
        r
    }

    /// Iterator of the bits of the element, lowest first
    #[cfg(test)]
    fn bits(&self) -> impl Iterator<Item = u8> + '_ {
        (0..576).map(|i| ((self.0[i / 64] >> (i % 64)) & 1) as u8)
    }

    /// The 105 Booth-recoded 5-bit windows, lowest first, each a digit and
    /// its sign: window `w` is bits `5w - 1` to `5w + 4`, with a zero below
    /// bit 0.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "w is in 1..105, so bit <= 519, word <= 8, word + 1 is read only when word < 8, and shift > 58 keeps 64 - shift positive"
    )]
    fn booth_w5(&self) -> [(u8, u8); 105] {
        let mut windows = [(0, 0); 105];
        windows[0] = booth_recode_w5(((self.0[0] << 1) & 0x3f) as u8);
        #[allow(
            clippy::needless_range_loop,
            reason = "indexed rather than `iter_mut`, which Aeneas cannot translate"
        )]
        for w in 1..105 {
            let bit = 5 * w - 1;
            let (word, shift) = (bit / 64, bit % 64);
            let mut value = self.0[word] >> shift;
            if shift > 58 && word < 8 {
                value |= self.0[word + 1] << (64 - shift);
            }
            windows[w] = booth_recode_w5((value & 0x3f) as u8);
        }
        windows
    }

    /// The width-`W` non-adjacent form of this scalar, by
    /// [`low::public_naf`].
    fn public_naf<const W: u32, const N: usize>(&self) -> [i8; N] {
        let mut digits = [0; N];
        low::public_naf::<W>(&self.0, &mut digits);
        digits
    }
}

/// The signed digit and sign of a 6-bit Booth window, as the comment above
/// BoringSSL's `ec_GFp_nistp_recode_scalar_bits` describes.
fn booth_recode_w5(v: u8) -> (u8, u8) {
    // Hidden, so the compiler cannot turn the select below into a branch on
    // the window, as it does where the CPU has no conditional move.
    let sign = low::ct::opaque(!((v >> 5).wrapping_sub(1)));

    let d = (1u16 << 6).wrapping_sub(v as u16).wrapping_sub(1) as u8;
    let d = (d & sign) | (v & !sign);
    let d = (d >> 1).wrapping_add(d & 1);

    (d, sign & 1)
}

/// 27 tables of 16 affine points
type AffinePointTableComb = [[u64; 288]; 27];

/// a, which is -3
const CURVE_A: FieldElement = FieldElement([
    0xffff_ffff_ffff_fffc,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0000_01ff,
]);

const CURVE_B: FieldElement = FieldElement([
    0xef45_1fd4_6b50_3f00,
    0x3573_df88_3d2c_34f1,
    0x1652_c0bd_3bb1_bf07,
    0x5619_3951_ec7e_937b,
    0xb8b4_8991_8ef1_09e1,
    0xa2da_725b_99b3_15f3,
    0x929a_21a0_b685_40ee,
    0x953e_b961_8e1c_9a1f,
    0x0000_0000_0000_0051,
]);

const CURVE_ONE: FieldElement = FieldElement([1, 0, 0, 0, 0, 0, 0, 0, 0]);

const CURVE_PRIME: [u64; 9] = [
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_0000_01ff,
];

const CURVE_ORDER: [u64; 9] = [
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

/// 2^1152 mod n: the Montgomery factor, 2^576, squared.
const CURVE_ORDER_MM: [u64; 9] = [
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

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
