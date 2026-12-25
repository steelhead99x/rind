// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::ops::Range;

use super::util;
use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::rng::{RandomSource, SystemRandom};

mod precomp;

/// A P-384 public key.
#[derive(Clone, Debug)]
pub(crate) struct PublicKey {
    point: AffineMontPoint,
}

impl PublicKey {
    pub(crate) const BYTES: usize = 1 + FieldElement::BYTES + FieldElement::BYTES;

    /// Create a P-384 [`PublicKey`] from a byte slice.
    ///
    /// This must be exactly 97 bytes in length, using the X9.62
    /// uncompressed encoding.  An error is returned if a coordinate
    /// is not below the field prime, or the point is not on the curve.
    pub(crate) fn from_x962_uncompressed(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        let point = AffineMontPoint::from_x962_uncompressed(bytes)?;
        Ok(Self { point })
    }

    /// Decompress an X9.62 compressed point to its uncompressed encoding,
    /// written to the start of `output`, which
    /// [`Self::from_x962_uncompressed`] takes.
    ///
    /// An error is returned unless `bytes` is 49 bytes with tag 2 or 3, its
    /// `x` is below the field prime, and a point on the curve has that `x`.
    pub(crate) fn decompress<'a>(bytes: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = low::Entry::new_public();
        let point = AffineMontPoint::from_x962_compressed(bytes)?;
        // A `let`-`else` rather than `ok_or` and `?`, which Aeneas cannot
        // translate for a mutable borrow, so `proofs/` can prove it.
        let Some(output) = output.get_mut(..Self::BYTES) else {
            return Err(Error::WrongLength);
        };
        output.copy_from_slice(&point.as_bytes_uncompressed());
        Ok(output)
    }
}

/// A P-384 public key for ECDSA verification.
///
/// The first verification and concurrent readers use verified-garbage where
/// available, or a transient width-5 table. The second builds four slices.
#[derive(Clone, Debug)]
pub(crate) struct VerifyingKey {
    point: AffineMontPoint,
    slices: low::ReuseCache<[AffineMontPoint; 16]>,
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

    /// FIPS 186-5's ECDSA verification (section 6.4.2) from step 4, for `r`
    /// and `s` in [1, n).
    pub(crate) fn raw_ecdsa_verify(&self, r: &Scalar, s: &Scalar, e: &Scalar) -> Result<(), Error> {
        let slices = self.slices.get_or_build(|| self.point.build_slices());
        if slices.is_none()
            && let Some(vg) = low::p384_vg::Verify::check()
        {
            return self.vg_ecdsa_verify(vg, r, s, e);
        }

        // 4. Compute: u1 = e s^-1 mod n and u2 = r s^−1 mod n
        let s_inv = s.inv().as_mont();
        let u1 = s_inv.mont_mul(&e.as_mont()).demont();
        let u2 = s_inv.mont_mul(&r.as_mont()).demont();

        // 5. Compute: R = (xR, yR) = u1 G + u2 QU
        //  If R = O, output "invalid" and stop.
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

    /// [`Self::raw_ecdsa_verify`] by pyca/verified-garbage's routine, which
    /// takes `e` as the digest whose leftmost 384 bits it reads: `e` itself,
    /// below n.
    fn vg_ecdsa_verify(
        &self,
        vg: low::p384_vg::Verify,
        r: &Scalar,
        s: &Scalar,
        e: &Scalar,
    ) -> Result<(), Error> {
        let mut sig = [0u8; 2 * Scalar::BYTES];
        let (sig_r, sig_s) = sig.split_at_mut(Scalar::BYTES);
        sig_r.copy_from_slice(&r.as_bytes());
        sig_s.copy_from_slice(&s.as_bytes());
        let public = self.point.as_bytes_uncompressed();
        match vg.ecdsa_verify(&public, &e.as_bytes(), &sig) {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }
}

/// A P-384 private key.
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
        if let Some(vg) = low::p384_vg::MulBase::check() {
            return self.vg_public_key(vg);
        }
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
        let result = JacobianMontPoint::multiply(&self.scalar, &peer.point).as_affine();
        match low::ct::into_public(result.on_curve()) {
            true => Ok(SharedSecret(util::u64x6_to_big_endian(
                &result.x().demont().0,
            ))),
            false => Err(Error::Fault),
        }
    }

    /// The public key's X9.62 uncompressed encoding, by
    /// pyca/verified-garbage's `d·G`, which measured faster than rind's comb.
    #[expect(
        clippy::panic,
        reason = "only a fault reaches either panic: `Scalar` holds a value in [1, n), for which the routine returns a point on the curve"
    )]
    fn vg_public_key(&self, vg: low::p384_vg::MulBase) -> [u8; PublicKey::BYTES] {
        // It fails only for a scalar outside [1, n), which `Scalar`'s
        // checked decoding refuses.
        let encoded = match vg.public_key(&self.scalar.as_bytes()) {
            Some(encoded) => low::ct::into_public(encoded),
            None => panic!("internal fault"),
        };
        // Checked on the curve, as `public_point` checks rind's.
        match AffineMontPoint::from_x962_uncompressed(&encoded) {
            Ok(_) => encoded,
            Err(_) => panic!("internal fault"),
        }
    }

    #[expect(
        clippy::panic,
        reason = "only a fault reaches the panic: a multiple of G by a scalar in [1, n) is on the curve"
    )]
    fn public_point(&self) -> AffineMontPoint {
        let point = JacobianMontPoint::base_multiply(&self.scalar).as_affine();
        let point = low::ct::into_public(point);
        match point.on_curve() {
            true => point,
            false => panic!("internal fault"),
        }
    }

    fn generate(rng: &mut impl RandomSource) -> Result<Self, Error> {
        for _ in 0..64 {
            let mut r = [0u8; Scalar::BYTES];
            rng.fill(&mut r)?;
            low::ct::secret_slice(&mut r);
            if let Ok(p) = Self::from_bytes(&r) {
                return Ok(p);
            }
        }

        Err(Error::RngFailed)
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

/// A P-384 static private key.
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
        if let Some(vg) = low::p384_vg::MulBase::check() {
            return self.0.vg_public_key(vg);
        }
        self.0.public_point().as_bytes_uncompressed()
    }

    #[expect(
        clippy::unwrap_used,
        reason = "a 48-byte slice is within the length `from_bytes_reduced` accepts"
    )]
    pub(crate) fn public_key_x_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        if let Some(vg) = low::p384_vg::MulBase::check() {
            let encoded = self.0.vg_public_key(vg);
            return Scalar::from_bytes_reduced(&encoded[1..1 + FieldElement::BYTES]).unwrap();
        }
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

/// A shared secret output from a P-384 Diffie-Hellman operation.
///
/// It is not wiped on drop: `agreement::SharedSecret` wipes it.
pub(crate) struct SharedSecret(pub(crate) [u8; FieldElement::BYTES]);

#[derive(Clone, Copy, Debug, Default)]
struct AffineMontPoint {
    xy: [u64; 12],
}

impl AffineMontPoint {
    const X: Range<usize> = 0..6;
    const Y: Range<usize> = 6..12;

    #[expect(
        clippy::unwrap_used,
        reason = "x and y are FieldElement::BYTES = 48 bytes each, split from an encoding of checked length"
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

        let x = util::big_endian_slice_to_u64x6(x).unwrap();
        let y = util::big_endian_slice_to_u64x6(y).unwrap();

        // A coordinate at or above p would be reduced, giving the point a
        // second encoding.
        if !public_below_p(&x) || !public_below_p(&y) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        let point = Self::from_xy(FieldElement(x).as_mont(), FieldElement(y).as_mont());

        if !point.on_curve() {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        Ok(point)
    }

    /// Decodes an X9.62 compressed point: `x`, and the parity of `y`.
    ///
    /// p is 3 mod 4, so a square's root is its `(p + 1) / 4`th power
    /// (Euler's criterion). The root is squared back, so an `x` with no
    /// point is refused rather than given one. No point of a curve of prime
    /// order has `y = 0`, so `y` and `p - y` differ in parity.
    fn from_x962_compressed(bytes: &[u8]) -> Result<Self, Error> {
        let (tag, x) = match bytes.split_first() {
            Some((&tag @ (0x02 | 0x03), x)) => (tag, x),
            Some(_) => return Err(KeyFormatError::PointEncoding.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        };
        let x = util::big_endian_slice_to_u64x6(x).ok_or(KeyFormatError::WrongLength)?;
        if !public_below_p(&x) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        let x = FieldElement(x).as_mont();
        let rhs = x
            .mont_sqr()
            .add(&CURVE_A_MONT)
            .mont_mul(&x)
            .add(&CURVE_B_MONT);
        let y = rhs.mont_sqrt_candidate();
        if !y.mont_sqr().public_eq(&rhs) {
            return Err(KeyFormatError::NotOnCurve.into());
        }

        // Negate and select, as P-256 does, rather than branch on the parity.
        let y = y.demont();
        let negated = y.negate_mod_p();
        let flip = (y.0[0] ^ u64::from(tag)) & 1;
        let y = FieldElement::select(&y, &negated, flip as u8);
        Ok(Self::from_xy(x, y.as_mont()))
    }

    #[expect(
        clippy::unwrap_used,
        reason = "a 48-byte slice is within the length `from_bytes_reduced` accepts"
    )]
    fn x_scalar(&self) -> Scalar {
        let bytes = self.as_bytes_uncompressed();
        Scalar::from_bytes_reduced(&bytes[1..1 + FieldElement::BYTES]).unwrap()
    }

    fn from_xy(x: FieldElement, y: FieldElement) -> Self {
        let mut r = Self::default();
        r.xy[Self::X].copy_from_slice(&x.0[..]);
        r.xy[Self::Y].copy_from_slice(&y.0[..]);
        r
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..6, so the slice is 6 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xy[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 6..12, so the slice is 6 limbs"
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
        let rhs = x.mont_sqr(); // x ^ 2
        let rhs = rhs.add(&CURVE_A_MONT); // x ^ 2 + a
        let rhs = rhs.mont_mul(&x); // (x ^ 2 + a) * x   equiv  x ^ 3 + ax
        let rhs = rhs.add(&CURVE_B_MONT);

        let lhs = self.y().mont_sqr();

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
        x.copy_from_slice(&util::u64x6_to_big_endian(&self.x().demont().0));
        y.copy_from_slice(&util::u64x6_to_big_endian(&self.y().demont().0));
        r
    }

    #[cfg(test)]
    fn slow_multiply(&self, scalar: &Scalar) -> Self {
        let mut result = JacobianMontPoint::infinity();

        let mut j = JacobianMontPoint::from_affine(self);
        let zero = JacobianMontPoint::zero();

        for bit in scalar.bits() {
            result.add_inplace(&JacobianMontPoint::select(&zero, &j, bit));
            j = j.double();
        }

        result.as_affine()
    }

    /// Returns table[i - 1] if index > 0, or else the affine point at infinity
    fn lookup_comb(table: &[u64; 192], index: u8) -> Self {
        let mut r = Self::default();
        low::bignum_aff_point_select_p384(&mut r.xy, table, index);
        r
    }

    /// Returns table[i - 1] for a public index > 0
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "callers pass a nonzero NAF or Booth magnitude, 1 to 16, so offs <= 180 and offs + 12 <= 192"
    )]
    fn public_lookup_comb(table: &[u64; 192], index: u8) -> Self {
        let offs = (index - 1) as usize * 12;
        let mut r = Self::default();
        r.xy.copy_from_slice(&table[offs..offs + 12]);
        r
    }

    fn negate_y(&mut self) {
        let neg_y = self.y().negate_mod_p();
        self.xy[Self::Y].copy_from_slice(&neg_y.0);
    }

    fn maybe_negate_y(&mut self, sign: u8) {
        let y = self.y();
        let neg_y = y.negate_mod_p();
        let result = FieldElement::select(&y, &neg_y, sign);
        self.xy[Self::Y].copy_from_slice(&result.0);
    }

    /// Return g G + p self. Matching the borrowed table here keeps Aeneas
    /// from having to join the two borrows in the verifier.
    fn public_mul_base_add(
        &self,
        g: &Scalar,
        p: &Scalar,
        slices: Option<&[Self; 16]>,
    ) -> JacobianMontPoint {
        match slices {
            Some(table) => JacobianMontPoint::public_sliced_multiply(g, p, table),
            None => JacobianMontPoint::public_twin_multiply(g, p, &self.public_odd_multiples()),
        }
    }

    /// P, 3P, ..., 15P: the odd multiples a width-5 NAF digit picks, in
    /// affine form so that each is added by `p384_montjmixadd`.
    ///
    /// Each sum adds 2P to an odd multiple below n, never equal, as
    /// `p384_montjadd` requires, and none is at infinity.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i is in 1..8, the length of `multiples`"
    )]
    fn public_odd_multiples(&self) -> [Self; 8] {
        let p = JacobianMontPoint::from_affine(self);
        let p2 = p.double();
        let mut multiples = [p; 8];
        for i in 1..multiples.len() {
            multiples[i] = multiples[i - 1].add(&p2);
        }
        JacobianMontPoint::public_batch_as_affine(&multiples)
    }

    /// Slice j holds the first four odd multiples of 2^(96j) P. Each base
    /// still has prime order n, so adding twice the base to 1, 3 or 5 times
    /// it never doubles or gives infinity. Batch all four slices together.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "4*j..4*j+4 is within 0..16 for j in 0..4"
    )]
    fn build_slices(&self) -> [Self; 16] {
        let mut base = JacobianMontPoint::from_affine(self);
        let mut multiples = [base; 16];
        for j in 0..4 {
            if j != 0 {
                base.double_inplace_n(96);
            }
            let twice = base.double();
            let i = 4 * j;
            multiples[i] = base;
            multiples[i + 1] = base.add(&twice);
            multiples[i + 2] = multiples[i + 1].add(&twice);
            multiples[i + 3] = multiples[i + 2].add(&twice);
        }
        JacobianMontPoint::public_batch_as_affine(&multiples)
    }

    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i < 16, so the 18-word row ends at or before word 288"
    )]
    fn public_precomp_w5(&self) -> JacobianMontPointTableW5 {
        let mut r = [JacobianMontPoint::zero(); 16];

        // indices into r are intuitively 1-based; index i contains i * G,
        // and 0 * G is not useful to store.
        macro_rules! index {
            ($i:literal) => {
                $i - 1
            };
        }

        // Each sum adds distinct multiples below n, none at infinity, as
        // `p384_montjadd` requires.
        r[index!(1)] = JacobianMontPoint::from_affine(self);
        r[index!(2)] = r[index!(1)].double();
        r[index!(3)] = r[index!(1)].add(&r[index!(2)]);
        r[index!(4)] = r[index!(2)].double();
        r[index!(5)] = r[index!(1)].add(&r[index!(4)]);
        r[index!(6)] = r[index!(3)].double();
        r[index!(7)] = r[index!(1)].add(&r[index!(6)]);
        r[index!(8)] = r[index!(4)].double();
        r[index!(9)] = r[index!(1)].add(&r[index!(8)]);
        r[index!(10)] = r[index!(5)].double();
        r[index!(11)] = r[index!(1)].add(&r[index!(10)]);
        r[index!(12)] = r[index!(6)].double();
        r[index!(13)] = r[index!(1)].add(&r[index!(12)]);
        r[index!(14)] = r[index!(7)].double();
        r[index!(15)] = r[index!(1)].add(&r[index!(14)]);
        r[index!(16)] = r[index!(8)].double();

        let mut t = [0; 288];

        for (i, rr) in r.iter().enumerate() {
            t[18 * i..18 * (i + 1)].copy_from_slice(&rr.xyz);
        }

        t
    }
}

#[derive(Clone, Copy, Debug)]
struct JacobianMontPoint {
    xyz: [u64; 18],
}

impl JacobianMontPoint {
    const X: Range<usize> = 0..6;
    const Y: Range<usize> = 6..12;
    const XY: Range<usize> = 0..12;
    const Z: Range<usize> = 12..18;

    fn infinity() -> Self {
        Self {
            xyz: [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    fn public_is_infinity(&self) -> bool {
        self.z().public_eq(&FieldElement::default())
    }

    fn zero() -> Self {
        Self { xyz: [0; 18] }
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..6, so the slice is 6 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xyz[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 6..12, so the slice is 6 limbs"
    )]
    fn y(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Y].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Z is 12..18, so the slice is 6 limbs"
    )]
    fn z(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Z].try_into().unwrap())
    }

    /// `scalar * G`, for a `scalar` below n, by the comb layout of aws-lc's
    /// `ec_nistp_scalar_mul_base`.
    ///
    /// Window `w` of the 77 Booth-recoded 5-bit windows is `4j + t` for
    /// one tooth `t` in 0..4, and table `j` holds its multiples of
    /// `2^(20j) G`.  So each tooth's windows are added straight from the
    /// tables, and the 5 doublings between teeth supply the `2^(5t)`: 15
    /// doublings in all, rather than 380.
    ///
    /// No addition doubles, which `p384_montjmixadd` cannot.  Scaled by
    /// `2^(-5t)`, the accumulator and the table point are sums of digits of
    /// distinct windows, so they are unequal integers unless both are zero
    /// (infinity, which the addition handles).  Until window 76, which is
    /// added last, each is below `2^380`, so they are unequal mod n too.  At
    /// window 76, equal points would need the accumulator to be
    /// `16 * 2^380 - n`, making `scalar` `2^385 - n`, which is above n.
    ///
    /// The windows and tables are indexed rather than zipped, which Aeneas
    /// cannot translate.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "j < 20, the number of comb tables, tooth < 4, and w = 4 * j + tooth is read only when under 77, the number of windows"
    )]
    fn base_multiply(scalar: &Scalar) -> Self {
        let windows = scalar.booth_w5();

        let mut result = Self::infinity();
        for tooth in (0..4).rev() {
            if tooth != 3 {
                result.double_inplace_n(5);
            }

            // Only tooth 0 has a window, 76, in the last table.
            for j in 0..20 {
                let w = 4 * j + tooth;
                if w < 77 {
                    let (digit, sign) = windows[w];
                    let table = &precomp::CURVE_GENERATOR_PRECOMP_COMB[j];
                    let mut tmp = AffineMontPoint::lookup_comb(table, digit);
                    tmp.maybe_negate_y(sign);
                    result.add_inplace_affine(&tmp, digit);
                }
            }
        }

        result
    }

    /// `scalar * point`, by s2n-bignum's `p384_montjscalarmul`.
    #[cfg(not(any(rind_backend = "arm", rind_backend = "portable")))]
    fn multiply(scalar: &Scalar, point: &AffineMontPoint) -> Self {
        let mut r = Self::zero();
        low::p384_montjscalarmul(&mut r.xyz, &scalar.0, &Self::from_affine(point).xyz);
        r
    }

    /// `scalar * point`, by Booth-recoded 5-bit windows over the point's
    /// multiples.
    ///
    /// No addition doubles, which `p384_montjadd` cannot.  Before each, the
    /// accumulator is 32m P and the table point d P, for the nonnegative
    /// value m of the windows above and a digit d of at most 16.  So they
    /// are equal only if 32m - d is zero, when both are at infinity, or n,
    /// when the windows so far are worth 32m + d = n + 2d.  Below n, that
    /// needs the last window, a negative d, and n = -d mod 32, which the
    /// assertion below rules out.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    #[expect(clippy::indexing_slicing, reason = "w < 76 indexes the 77 windows")]
    fn multiply(scalar: &Scalar, point: &AffineMontPoint) -> Self {
        const { assert!(CURVE_ORDER[0] % 32 > 16) };
        let precomp = point.public_precomp_w5();
        let windows = scalar.booth_w5();

        // The top window's digit is never negative.
        let mut result = Self::lookup_w5(&precomp, windows[76].0, 0);
        for w in (0..76).rev() {
            result.double_inplace_n(5);
            let (digit, sign) = windows[w];
            result.add_inplace(&Self::lookup_w5(&precomp, digit, sign));
        }

        result
    }

    /// One-shot Straus multiplication with two width-5 NAFs. The first
    /// comb row holds G through 16G.
    #[expect(
        clippy::indexing_slicing,
        reason = "both NAFs have 385 digits and |p_digit| <= 15 so its half is below 8"
    )]
    fn public_twin_multiply(g: &Scalar, p: &Scalar, odd_multiples: &[AffineMontPoint; 8]) -> Self {
        let g_digits = g.public_naf::<5>();
        let p_digits = p.public_naf::<5>();
        let g_multiples = &precomp::CURVE_GENERATOR_PRECOMP_COMB[0];

        let mut result = Self::infinity();
        for i in (0..g_digits.len()).rev() {
            let (g_digit, p_digit) = (&g_digits[i], &p_digits[i]);
            if !result.public_is_infinity() {
                result = result.double();
            }
            if *p_digit != 0 {
                let i = usize::from(p_digit.unsigned_abs() / 2);
                let mut tmp = odd_multiples[i];
                if *p_digit < 0 {
                    tmp.negate_y();
                }
                result = result.public_add_affine(&tmp);
            }
            if *g_digit != 0 {
                let mut tmp =
                    AffineMontPoint::public_lookup_comb(g_multiples, g_digit.unsigned_abs());
                if *g_digit < 0 {
                    tmp.negate_y();
                }
                result = result.public_add_affine(&tmp);
            }
        }
        result
    }

    /// Split a single width-4 NAF at bits 96, 192 and 288. Only the top
    /// slice has a 97th digit, the possible carry at bit 384. Horner's rule
    /// then shares 96 doublings, with the slice bases supplying the shifts.
    fn public_sliced_multiply(g: &Scalar, p: &Scalar, table: &[AffineMontPoint; 16]) -> Self {
        let windows = g.booth_w5();
        let digits = p.public_naf::<4>();
        let mut result = Self::infinity().public_add_slice_digit(table, 12, digits[384]);
        #[expect(
            clippy::indexing_slicing,
            clippy::arithmetic_side_effects,
            reason = "i < 96 so i + 288 <= 383"
        )]
        for i in (0..96).rev() {
            result = result.double();
            result = result.public_add_slice_digit(table, 0, digits[i]);
            result = result.public_add_slice_digit(table, 4, digits[i + 96]);
            result = result.public_add_slice_digit(table, 8, digits[i + 192]);
            result = result.public_add_slice_digit(table, 12, digits[i + 288]);
            result = result.public_add_tooth(&windows, i);
        }
        result
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "start is 0, 4, 8 or 12 and the width-4 digit has magnitude at most 7"
    )]
    fn public_add_slice_digit(
        &self,
        table: &[AffineMontPoint; 16],
        start: usize,
        digit: i8,
    ) -> Self {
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
        reason = "j < 20, tooth < 4 and w is checked against the 77 windows"
    )]
    fn public_add_tooth(&self, windows: &[(u8, u8); 77], offset: usize) -> Self {
        if offset > 15 || !offset.is_multiple_of(5) {
            return *self;
        }
        let tooth = offset / 5;
        let mut result = *self;
        for j in 0..20 {
            let w = 4 * j + tooth;
            if w < 77 {
                let (digit, sign) = windows[w];
                if digit != 0 {
                    let table = &precomp::CURVE_GENERATOR_PRECOMP_COMB[j];
                    let mut point = AffineMontPoint::public_lookup_comb(table, digit);
                    if sign != 0 {
                        point.negate_y();
                    }
                    result = result.public_add_affine(&point);
                }
            }
        }
        result
    }

    fn from_affine(p: &AffineMontPoint) -> Self {
        let mut xyz: [u64; 18] = Default::default();
        xyz[Self::XY].copy_from_slice(&p.xy);
        xyz[Self::Z].copy_from_slice(&CURVE_ONE_MONT.0);
        Self { xyz }
    }

    fn as_affine(&self) -> AffineMontPoint {
        // inversion calculated outside montgomery domain
        // (benchmarked vs addition chain in montgomery)
        self.as_affine_by(&self.z().demont().inv().as_mont())
    }

    /// `points` in affine form, none at infinity, by one inversion of the
    /// product of their z's (Montgomery's trick).
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "N is 8 or 16, i < N, and i - 1 is used only for i >= 1"
    )]
    fn public_batch_as_affine<const N: usize>(points: &[Self; N]) -> [AffineMontPoint; N] {
        // `prefix[i]` is the product of the z's before `points[i]`.
        let mut prefix = [CURVE_ONE_MONT; N];
        for i in 1..prefix.len() {
            prefix[i] = prefix[i - 1].mont_mul(&points[i - 1].z());
        }
        let product = prefix[N - 1].mont_mul(&points[N - 1].z());
        let mut inv = product.demont().inv().as_mont();

        let mut r = [AffineMontPoint::default(); N];
        for i in (0..r.len()).rev() {
            // `inv` is the inverse of the z's up to `points[i]`.
            r[i] = points[i].as_affine_by(&inv.mont_mul(&prefix[i]));
            inv = inv.mont_mul(&points[i].z());
        }
        r
    }

    /// This point in affine form, given the inverse of its z.
    fn as_affine_by(&self, z_inv: &FieldElement) -> AffineMontPoint {
        // recover (x, y) from (x / z ^ 2, x / z ^ 3, z)
        let z2_inv = z_inv.mont_sqr();
        let z3_inv = z2_inv.mont_mul(z_inv);

        let x = self.x().mont_mul(&z2_inv);
        let y = self.y().mont_mul(&z3_inv);

        AffineMontPoint::from_xy(x, y)
    }

    /// `self + p`, for any points, including at infinity, equal, or opposite.
    ///
    /// `p384_montjmixadd` is proven to add unequal points, and to leave z
    /// zero when the points are equal or opposite, so it adds first, and
    /// only a zero z, a sum at infinity or of equal points, needs the check
    /// that tells the two apart.
    fn public_add_affine(&self, p: &AffineMontPoint) -> Self {
        if self.public_is_infinity() {
            return Self::from_affine(p);
        }

        let sum = self.add_affine(p);
        if !sum.public_is_infinity() {
            return sum;
        }
        // The points have the same x, so they are equal if their y's are,
        // with `p`'s scaled to this point's z.
        let z3 = self.z().mont_sqr().mont_mul(&self.z());
        match p.y().mont_mul(&z3).public_eq(&self.y()) {
            true => self.double(),
            false => Self::infinity(),
        }
    }

    /// Whether this point's x, reduced mod n, is `r`, for a point not at
    /// infinity.
    ///
    /// x = X / z², so this checks X = r * z², and (r + n) * z² when that is
    /// below p, the only other x that reduces to `r`. Unlike computing x,
    /// that needs no inversion.
    #[expect(clippy::indexing_slicing, reason = "i < 6, the limb count")]
    fn public_x_is(&self, r: &Scalar) -> bool {
        let z2 = self.z().mont_sqr();
        let is = |x: [u64; 6]| FieldElement(x).as_mont().mont_mul(&z2).public_eq(&self.x());
        if is(r.0) {
            return true;
        }
        let mut r_plus_n = [0; 6];
        let mut carry = false;
        for i in 0..6 {
            let (s, c1) = r.0[i].overflowing_add(CURVE_ORDER[i]);
            let (s, c2) = s.overflowing_add(u64::from(carry));
            r_plus_n[i] = s;
            carry = c1 | c2;
        }
        !carry && public_below_p(&r_plus_n) && is(r_plus_n)
    }

    #[must_use]
    fn double(&self) -> Self {
        let mut tmp = Self::zero();
        low::p384_montjdouble(&mut tmp.xyz, &self.xyz);
        tmp
    }

    fn double_inplace_n(&mut self, n: usize) {
        for _ in 0..n {
            let tmp = *self;
            low::p384_montjdouble(&mut self.xyz, &tmp.xyz);
        }
    }

    #[cfg(any(any(rind_backend = "arm", rind_backend = "portable"), test))]
    fn add_inplace(&mut self, p: &Self) {
        let mut r = Self::infinity();
        low::p384_montjadd(&mut r.xyz, &self.xyz, &p.xyz);
        *self = r;
    }

    /// Adds `p`, a table entry for `digit`, which is the affine point at
    /// infinity when `digit` is zero.
    fn add_inplace_affine(&mut self, p: &AffineMontPoint, digit: u8) {
        let mut r = Self::infinity();
        low::p384_montjmixadd(&mut r.xyz, &self.xyz, &p.xy);
        // `p384_montjmixadd` cannot take an affine point at infinity.
        *self = Self::select(self, &r, digit);
    }

    #[must_use]
    fn add_affine(&self, p: &AffineMontPoint) -> Self {
        let mut r = Self::infinity();
        low::p384_montjmixadd(&mut r.xyz, &self.xyz, &p.xy);
        r
    }

    #[must_use]
    fn add(&self, p: &Self) -> Self {
        let mut r = Self::infinity();
        low::p384_montjadd(&mut r.xyz, &self.xyz, &p.xyz);
        r
    }

    /// Return p0 if select == 0, p1 otherwise
    #[must_use]
    fn select(p0: &Self, p1: &Self, select: u8) -> Self {
        let mut r = Self::zero();
        let select = select as u64;
        low::bignum_mux(select, &mut r.xyz[..], &p1.xyz[..], &p0.xyz[..]);
        r
    }

    /// Returns `table[index - 1]`, negated if `sign` is set, or infinity
    /// for a zero `index`, in constant time.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    fn lookup_w5(table: &JacobianMontPointTableW5, index: u8, sign: u8) -> Self {
        let mut r = Self::infinity();
        low::bignum_jac_point_select_p384(&mut r.xyz, table, index);
        r.maybe_negate_y(sign);
        r
    }

    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    fn maybe_negate_y(&mut self, sign: u8) {
        let y = self.y();
        let neg_y = y.negate_mod_p();
        let result = FieldElement::select(&y, &neg_y, sign);
        self.xyz[Self::Y].copy_from_slice(&result.0);
    }
}

/// Whether `v` is below p, for public `v`.
///
/// A loop from the top limb rather than `Iterator::lt`, which Aeneas cannot
/// translate.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 6, so j = 5 - i is a limb index"
)]
fn public_below_p(v: &[u64; 6]) -> bool {
    for i in 0..6 {
        let j = 5 - i;
        if v[j] != CURVE_PRIME[j] {
            return v[j] < CURVE_PRIME[j];
        }
    }
    false
}

#[derive(Clone, Copy, Debug, Default)]
struct FieldElement([u64; 6]);

impl FieldElement {
    const BYTES: usize = 48;

    fn inv(&self) -> Self {
        let mut r = Self::default();
        low::bignum_inv_p384(&mut r.0, &self.0);
        r
    }

    /// Montgomery squaring mod p384
    fn mont_sqr(&self) -> Self {
        let mut r = Self::default();
        low::bignum_montsqr_p384(&mut r.0, &self.0);
        r
    }

    /// Addition mod p384
    fn add(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_add_p384(&mut r.0, &self.0, &other.0);
        r
    }

    /// Montgomery multiplication mod p384
    fn mont_mul(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_montmul_p384(&mut r.0, &self.0, &other.0);
        r
    }

    /// `n` Montgomery squarings mod p384
    fn mont_sqr_n(&self, n: usize) -> Self {
        let mut r = *self;
        for _ in 0..n {
            r = r.mont_sqr();
        }
        r
    }

    /// `self` to the `(p + 1) / 4`th power, in Montgomery form. That is
    /// `(2^255 - 1) * 2^127 + (2^32 - 1) * 2^94 + 2^30`: 255 set bits, a clear
    /// one, 32 set, 63 clear, one set, and 30 clear, so `xN = self^(2^N - 1)`
    /// builds `x255` and `x32`.
    fn mont_sqrt_candidate(&self) -> Self {
        let x2 = self.mont_sqr_n(1).mont_mul(self);
        let x3 = x2.mont_sqr_n(1).mont_mul(self);
        let x6 = x3.mont_sqr_n(3).mont_mul(&x3);
        let x12 = x6.mont_sqr_n(6).mont_mul(&x6);
        let x15 = x12.mont_sqr_n(3).mont_mul(&x3);
        let x30 = x15.mont_sqr_n(15).mont_mul(&x15);
        let x32 = x30.mont_sqr_n(2).mont_mul(&x2);
        let x60 = x30.mont_sqr_n(30).mont_mul(&x30);
        let x120 = x60.mont_sqr_n(60).mont_mul(&x60);
        let x240 = x120.mont_sqr_n(120).mont_mul(&x120);
        let x255 = x240.mont_sqr_n(15).mont_mul(&x15);
        x255.mont_sqr_n(33)
            .mont_mul(&x32)
            .mont_sqr_n(64)
            .mont_mul(self)
            .mont_sqr_n(30)
    }

    /// Remove one montgomery factor
    fn demont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_demont_p384(&mut r.0, &self.0);
        r
    }

    /// Add a montgomery factor
    fn as_mont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_tomont_p384(&mut r.0, &self.0);
        r
    }

    fn negate_mod_p(&self) -> Self {
        let mut r = Self::default();
        low::bignum_neg_p384(&mut r.0, &self.0);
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
pub(crate) struct Scalar([u64; 6]);

// SAFETY: plain words, so all zeroes is a value it can hold.
low::zeroable!(unsafe impl Zeroable for Scalar);

impl Scalar {
    pub(crate) const BYTES: usize = 48;

    /// Create a scalar from the given slice, which can be any size.
    ///
    /// If it is larger than 48 bytes, the leading bytes must be
    /// zero (this is deemed a non-secret property).
    ///
    /// This returns an error if the scalar is zero or larger than
    /// the curve order.
    pub(crate) fn from_bytes_checked(bytes: &[u8]) -> Result<Self, Error> {
        let full = Self(
            util::big_endian_slice_any_size_to_u64x6(bytes)
                .ok_or(KeyFormatError::ScalarOutOfRange)?,
        );

        full.into_range_check()
    }

    pub(crate) fn from_bytes_reduced(bytes: &[u8]) -> Result<Self, Error> {
        Ok(
            Self(util::big_endian_slice_any_size_to_u64x6(bytes).ok_or(Error::WrongLength)?)
                .reduce_mod_n(),
        )
    }

    /// `n - self mod n`.
    #[cfg(all(test, any(rind_backend = "x86_64", rind_backend = "aarch64")))]
    pub(crate) fn neg(&self) -> Self {
        let mut r = Self::default();
        low::bignum_modsub(&mut r.0, &[0; 6], &self.0, &CURVE_ORDER);
        r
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

    pub(crate) fn as_bytes(&self) -> [u8; Self::BYTES] {
        util::u64x6_to_big_endian(&self.0)
    }

    #[cfg(test)]
    fn small_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0])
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
        low::bignum_mod_n384(&mut r.0, &self.0);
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

    /// Return 2^768 mod n, ie MM mod n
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
        let mut temp = [0u64; 6 * 3];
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
        (0..384).map(|i| ((self.0[i / 64] >> (i % 64)) & 1) as u8)
    }

    /// The 77 Booth-recoded 5-bit windows of this scalar, lowest first:
    /// each a digit of at most 16 and its sign, 1 for negative, whose sum
    /// of `±digit * 32^w` is the scalar.
    ///
    /// Window `w` recodes the six bits from bit `5w - 1`, the bit below the
    /// scalar being zero. Its position is public, so the shifts reveal
    /// nothing of the scalar.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "w is in 1..77, so bit <= 379, word <= 5, word + 1 is read only when word < 5, and shift > 58 keeps 64 - shift positive"
    )]
    fn booth_w5(&self) -> [(u8, u8); 77] {
        let mut windows = [(0, 0); 77];
        windows[0] = booth_recode_w5(((self.0[0] << 1) & 0x3f) as u8);
        #[allow(
            clippy::needless_range_loop,
            reason = "indexed rather than `iter_mut`, which Aeneas cannot translate"
        )]
        for w in 1..77 {
            let bit = 5 * w - 1;
            let (word, shift) = (bit / 64, bit % 64);
            let mut value = self.0[word] >> shift;
            if shift > 58 && word < 5 {
                value |= self.0[word + 1] << (64 - shift);
            }
            windows[w] = booth_recode_w5((value & 0x3f) as u8);
        }
        windows
    }

    /// The width-`W` non-adjacent form of this scalar, by
    /// [`low::public_naf`].
    fn public_naf<const W: u32>(&self) -> [i8; 385] {
        let mut digits = [0; 385];
        low::public_naf::<W>(&self.0, &mut digits);
        digits
    }
}

/// The signed digit and sign of a 6-bit Booth window, as the comment above
/// BoringSSL's `ec_GFp_nistp_recode_scalar_bits` describes.
fn booth_recode_w5(v: u8) -> (u8, u8) {
    // Hidden, so the compiler cannot turn the select below into a branch on
    // the window, as it does where the CPU has no conditional move.
    let sign = core::hint::black_box(!((v >> 5).wrapping_sub(1)));

    let d = (1u16 << 6).wrapping_sub(v as u16).wrapping_sub(1) as u8;
    let d = (d & sign) | (v & !sign);
    let d = (d >> 1).wrapping_add(d & 1);

    (d, sign & 1)
}

/// 16 jacobian points
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
type JacobianMontPointTableW5 = [u64; 288];

/// 20 tables of 16 affine points
type AffineMontPointTableComb = [[u64; 192]; 20];

const CURVE_A_MONT: FieldElement = FieldElement([
    0x0000_0003_ffff_fffc,
    0xffff_fffc_0000_0000,
    0xffff_ffff_ffff_fffb,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
]);

const CURVE_B_MONT: FieldElement = FieldElement([
    0x0811_8871_9d41_2dcc,
    0xf729_add8_7a4c_32ec,
    0x77f2_209b_1920_022e,
    0xe337_4bee_9493_8ae2,
    0xb62b_21f4_1f02_2094,
    0xcd08_114b_604f_bff9,
]);

const CURVE_ONE_MONT: FieldElement = FieldElement([
    0xffff_ffff_0000_0001,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0001,
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0000,
]);

const CURVE_PRIME: [u64; 6] = [
    0x0000_0000_ffff_ffff,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

const CURVE_ORDER: [u64; 6] = [
    0xecec_196a_ccc5_2973,
    0x581a_0db2_48b0_a77a,
    0xc763_4d81_f437_2ddf,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

const CURVE_ORDER_MM: [u64; 6] = [
    0x2d31_9b24_19b4_09a9,
    0xff3d_81e5_df1a_a419,
    0xbc3e_483a_fcb8_2947,
    0xd40d_4917_4aab_1cc5,
    0x3fb0_5b7a_2826_6895,
    0x0c84_ee01_2b39_bf21,
];

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
