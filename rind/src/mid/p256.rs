// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::ops::Range;

use super::util;
use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::rng::{RandomSource, SystemRandom};

// Visible to `low`: on x86_64, pyca/verified-garbage's `d·G` reads this table
// too (admin/import-vg, `SHARED`).
pub(crate) mod precomp;

/// A P-256 public key.
#[derive(Clone, Debug)]
pub(crate) struct PublicKey {
    point: AffineMontPoint,
}

impl PublicKey {
    pub(crate) const BYTES: usize = 1 + FieldElement::BYTES + FieldElement::BYTES;

    /// Create an P-256 [`PublicKey`] from a byte slice.
    ///
    /// This must be exactly 65 bytes in length, using the X9.62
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
    /// An error is returned unless `bytes` is 33 bytes with tag 2 or 3, its
    /// `x` is below the field prime, and a point on the curve has that `x`.
    pub(crate) fn decompress<'a>(bytes: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = low::Entry::new_public();
        let point = Affine::from_compressed(bytes)?;
        // A `let`-`else` rather than `ok_or` and `?`, which Aeneas cannot
        // translate for a mutable borrow, so `proofs/` can prove it.
        let Some(output) = output.get_mut(..Self::BYTES) else {
            return Err(Error::WrongLength);
        };
        output.copy_from_slice(&point.to_uncompressed());
        Ok(output)
    }
}

/// A P-256 public key for ECDSA verification.
///
/// A one-shot key never pays to build the four slices. A second verification
/// builds them once, without making concurrent verifiers wait.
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

    pub(crate) fn raw_ecdsa_verify(&self, r: &Scalar, s: &Scalar, e: &Scalar) -> Result<(), Error> {
        let slices = self.slices.get_or_build(|| self.point.build_slices());
        if slices.is_none()
            && let Some(vg) = low::p256_vg::P256::check()
        {
            return vg_verify(vg, &self.point, r, s, e);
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
}

/// A P-256 private key.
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
        Self::generate(&mut SystemRandom)
    }

    /// Derive the corresponding public key, and return it in
    /// X9.62 uncompressed encoding.
    pub(crate) fn public_key_uncompressed(&self) -> [u8; PublicKey::BYTES] {
        let _entry = low::Entry::new_secret();
        if let Some(vg) = low::p256_vg::P256::check_public_key() {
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
        if let Some(vg) = low::p256_vg::P256::check() {
            return self.vg_diffie_hellman(vg, peer);
        }
        let result = peer.point.multiply(&self.scalar);
        match low::ct::into_public(result.on_curve()) {
            true => Ok(SharedSecret(util::u64x4_to_big_endian(
                &result.x().demont().0,
            ))),
            false => Err(Error::Fault),
        }
    }

    /// [`Self::public_key_uncompressed`], on pyca/verified-garbage's routine.
    #[expect(
        clippy::panic,
        reason = "only a fault reaches either panic: `Scalar` holds a value in [1, n), for which the routine returns a point on the curve"
    )]
    fn vg_public_key(&self, vg: low::p256_vg::P256) -> [u8; PublicKey::BYTES] {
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

    /// [`Self::diffie_hellman`], on pyca/verified-garbage's routine, which
    /// checks the peer's point again and fails only in fault conditions, as
    /// `PublicKey` holds a point on the curve.
    fn vg_diffie_hellman(
        &self,
        vg: low::p256_vg::P256,
        peer: &PublicKey,
    ) -> Result<SharedSecret, Error> {
        match vg.ecdh(&self.scalar.as_bytes(), &peer.point.as_bytes_uncompressed()) {
            Some(shared) => Ok(SharedSecret(shared)),
            None => Err(Error::Fault),
        }
    }

    #[expect(
        clippy::panic,
        reason = "only a fault reaches the panic: a multiple of G by a scalar in [1, n) is on the curve"
    )]
    fn public_point(&self) -> AffineMontPoint {
        let point = low::ct::into_public(AffineMontPoint::base_multiply(&self.scalar));
        match point.on_curve() {
            true => point,
            false => panic!("internal fault"),
        }
    }

    pub(crate) fn generate(rng: &mut impl RandomSource) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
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

/// A P-256 static private key.
///
/// This backs ECDSA, so it can be serialized and deserialized.
pub(crate) struct StaticPrivateKey(PrivateKey);

impl StaticPrivateKey {
    /// Generate a new random private key using the system RNG.
    #[cfg(test)]
    pub(crate) fn new_random() -> Result<Self, Error> {
        PrivateKey::generate(&mut SystemRandom).map(Self)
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
        PrivateKey::from_bytes(bytes).map(Self)
    }

    /// Return a fixed-length encoding of this private key's value, still secret.
    pub(crate) fn secret_bytes(&self) -> [u8; Scalar::BYTES] {
        self.0.secret_bytes()
    }

    /// Derive the corresponding public key, and return it in
    /// X9.62 uncompressed encoding.
    pub(crate) fn public_key_uncompressed(&self) -> [u8; PublicKey::BYTES] {
        let _entry = low::Entry::new_secret();
        if let Some(vg) = low::p256_vg::P256::check_public_key() {
            return self.0.vg_public_key(vg);
        }
        self.0.public_point().as_bytes_uncompressed()
    }

    /// Whether `encoded`, an X9.62 uncompressed point, is this key's public
    /// key.
    ///
    /// This checks the point against the Jacobian product, x * z² = X and
    /// y * z³ = Y, as BoringSSL's `EC_KEY_check_key` does, so it needs no
    /// inversion. Equal words are equal mod p, and z is not zero for a
    /// scalar in [1, n), so a match is this key's point; the parse refused
    /// coordinates at or above p, so the encoding is the canonical one. The
    /// key's own point matches because aws-lc's addition leaves X, Y, and z
    /// below p: `twins_agree` checks it word for word against s2n-bignum's,
    /// whose proof bounds them. They stay secret, as z says something of the
    /// scalar: only the answer is public.
    #[cfg(rind_backend = "x86_64")]
    pub(crate) fn public_key_is_uncompressed(&self, encoded: &[u8]) -> bool {
        let _entry = low::Entry::new_secret();
        let Ok(PublicKey { point }) = PublicKey::from_x962_uncompressed(encoded) else {
            return false;
        };
        let product = JacobianMontPoint::base_multiply(&self.0.scalar);
        let z2 = product.z().mont_sqr();
        let z3 = z2.mont_mul(&product.z());
        let x = point.x().mont_mul(&z2);
        let y = point.y().mont_mul(&z3);
        low::ct::into_public(
            low::bignum_eq(&x.0, &product.x().0) & low::bignum_eq(&y.0, &product.y().0),
        )
    }

    pub(crate) fn generate(rng: &mut impl RandomSource) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        PrivateKey::generate(rng).map(Self)
    }

    #[expect(
        clippy::unwrap_used,
        reason = "a 32-byte slice is within the length `from_bytes_reduced` accepts"
    )]
    pub(crate) fn public_key_x_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        if let Some(vg) = low::p256_vg::P256::check_public_key() {
            let encoded = self.0.vg_public_key(vg);
            return Scalar::from_bytes_reduced(&encoded[1..1 + Scalar::BYTES]).unwrap();
        }
        self.0.public_point().x_scalar()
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

/// [`VerifyingKey::raw_ecdsa_verify`], on pyca/verified-garbage's routine,
/// which takes `e` as a 32-byte hash, whose value it is, and checks `point`,
/// `r`, and `s` again.
fn vg_verify(
    vg: low::p256_vg::P256,
    point: &AffineMontPoint,
    r: &Scalar,
    s: &Scalar,
    e: &Scalar,
) -> Result<(), Error> {
    let mut signature = [0u8; 2 * Scalar::BYTES];
    let (r_bytes, s_bytes) = signature.split_at_mut(Scalar::BYTES);
    r_bytes.copy_from_slice(&r.as_bytes());
    s_bytes.copy_from_slice(&s.as_bytes());
    match vg.verify(&point.as_bytes_uncompressed(), &e.as_bytes(), &signature) {
        true => Ok(()),
        false => Err(Error::BadSignature),
    }
}

/// An affine P-256 point in Montgomery coordinates, checked on the curve.
#[derive(Clone, Copy)]
pub(crate) struct Affine(AffineMontPoint);

impl Affine {
    pub(crate) const BYTES: usize = 65;

    /// Decodes a compressed X9.62 point.
    ///
    /// Holds an `Entry`, which [`PublicKey::decompress`] takes.
    pub(crate) fn from_compressed(bytes: &[u8]) -> Result<Self, Error> {
        low::Entry::assert_held();
        AffineMontPoint::from_x962_compressed(bytes).map(Self)
    }

    /// Uncompressed X9.62 encoding. The coordinates are not declassified.
    pub(crate) fn to_uncompressed(self) -> [u8; Self::BYTES] {
        self.0.as_bytes_uncompressed()
    }
}

/// A shared secret output from a P-256 Diffie-Hellman operation.
///
/// It is not wiped on drop: `agreement::SharedSecret` wipes it.
pub(crate) struct SharedSecret(pub(crate) [u8; FieldElement::BYTES]);

#[derive(Clone, Copy, Debug, Default)]
struct AffineMontPoint {
    xy: [u64; 8],
}

impl AffineMontPoint {
    const X: Range<usize> = 0..4;
    const Y: Range<usize> = 4..8;

    #[expect(
        clippy::unwrap_used,
        reason = "x and y are FieldElement::BYTES = 32 bytes each, split from an encoding of checked length"
    )]
    fn from_x962_uncompressed(bytes: &[u8]) -> Result<Self, Error> {
        match bytes.first() {
            Some(&0x04) => (),
            Some(_) => return Err(KeyFormatError::Compressed.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        }

        if bytes.len() != PublicKey::BYTES {
            return Err(KeyFormatError::WrongLength.into());
        }

        let (_, xy) = bytes.split_at(1);
        let (x, y) = xy.split_at(FieldElement::BYTES);

        let x = util::big_endian_slice_to_u64x4(x).unwrap();
        let y = util::big_endian_slice_to_u64x4(y).unwrap();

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
        let x = util::big_endian_slice_to_u64x4(x).ok_or(KeyFormatError::WrongLength)?;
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

        // Always negate and select so the key's parity takes no branch.
        let y = y.demont();
        let negated = y.negate_mod_p();
        let flip = (y.0[0] ^ u64::from(tag)) & 1;
        let mut limbs = [0u64; 4];
        low::bignum_mux(flip, &mut limbs, &negated.0, &y.0);
        Ok(Self::from_xy(x, FieldElement(limbs).as_mont()))
    }

    #[expect(
        clippy::unwrap_used,
        reason = "a 32-byte slice is within the length `from_bytes_reduced` accepts"
    )]
    fn x_scalar(&self) -> Scalar {
        let bytes = self.as_bytes_uncompressed();
        Scalar::from_bytes_reduced(&bytes[1..1 + Scalar::BYTES]).unwrap()
    }

    fn from_xy(x: FieldElement, y: FieldElement) -> Self {
        let mut r = Self::default();
        r.xy[Self::X].copy_from_slice(&x.0[..]);
        r.xy[Self::Y].copy_from_slice(&y.0[..]);
        r
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..4, so the slice is 4 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xy[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 4..8, so the slice is 4 limbs"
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
        x.copy_from_slice(&util::u64x4_to_big_endian(&self.x().demont().0));
        y.copy_from_slice(&util::u64x4_to_big_endian(&self.y().demont().0));
        r
    }

    #[cfg(test)]
    fn slow_multiply(&self, scalar: &Scalar) -> Self {
        let mut result = JacobianMontPoint::infinity();

        let mut j = JacobianMontPoint::from_affine(self);
        let zero = JacobianMontPoint::zero();

        for bit in scalar.bits() {
            result = result.add(&JacobianMontPoint::select(&zero, &j, bit));
            j = j.double();
        }

        result.as_affine()
    }

    fn negate_y(&mut self) {
        let neg_y = self.y().negate_mod_p();
        self.xy[Self::Y].copy_from_slice(&neg_y.0);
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
    /// affine form so that each is added by `p256_montjmixadd`.
    ///
    /// Each sum adds 2P to an odd multiple below n, never equal, as
    /// `p256_montjadd` requires, and none is at infinity.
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

    /// Slice j holds the first four odd multiples of 2^(64j) P. Each base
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
                base.double_inplace_n(64);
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

    /// `scalar * self`, by s2n-bignum's `p256_montjscalarmul`.
    #[cfg(not(any(rind_backend = "aarch64", rind_backend = "x86_64")))]
    fn multiply(&self, scalar: &Scalar) -> Self {
        JacobianMontPoint::multiply(scalar, self).as_affine()
    }

    /// `scalar * self`, by s2n-bignum's `p256_scalarmul`.
    ///
    /// Its proofs cover each routine rind runs, from affine input to affine
    /// output, inversion included, for any scalar and a point on the curve,
    /// which `self` is. It takes and returns plain coordinates, the result
    /// proven only mod p, which `as_mont` reduces.
    #[cfg(any(rind_backend = "aarch64", rind_backend = "x86_64"))]
    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..4 and Self::Y 4..8, so each slice of `xy` is 4 limbs"
    )]
    fn multiply(&self, scalar: &Scalar) -> Self {
        let point = Self::from_xy(self.x().demont(), self.y().demont());
        let mut xy = [0; 8];
        low::p256_scalarmul(&mut xy, &scalar.0, &point.xy);
        let x = FieldElement(xy[Self::X].try_into().unwrap());
        let y = FieldElement(xy[Self::Y].try_into().unwrap());
        Self::from_xy(x.as_mont(), y.as_mont())
    }

    /// `scalar * G`, by aws-lc's routines over the generator table.
    #[cfg(rind_backend = "x86_64")]
    fn base_multiply(scalar: &Scalar) -> Self {
        JacobianMontPoint::base_multiply(scalar).as_affine()
    }

    /// `scalar * G`, by s2n-bignum's `p256_scalarmulbase` over the
    /// generator table.
    ///
    /// Its proof, which covers the aarch64 routine, assumes the table holds
    /// exactly the multiples of G that `admin/p256-precomp` writes, and
    /// returns plain affine coordinates.
    #[cfg(not(rind_backend = "x86_64"))]
    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..4 and Self::Y 4..8, so each slice of `xy` is 4 limbs"
    )]
    fn base_multiply(scalar: &Scalar) -> Self {
        let mut xy = [0; 8];
        low::p256_scalarmulbase(&mut xy, &scalar.0, &precomp::CURVE_GENERATOR_PRECOMP);
        let x = FieldElement(xy[Self::X].try_into().unwrap());
        let y = FieldElement(xy[Self::Y].try_into().unwrap());
        Self::from_xy(x.as_mont(), y.as_mont())
    }

    /// Returns `row[index - 1]`, for a public `index` above zero.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "index is a nonzero digit magnitude at most 64 on a 64-point row or 32 on a 32-point row"
    )]
    fn public_lookup(row: &[u64], index: u8) -> Self {
        Self {
            xy: row.as_chunks::<8>().0[index as usize - 1],
        }
    }

    /// Becomes `row`'s point `digit - 1`, or zeros for a zero `digit`, with
    /// `y` negated if `negate` is 1, in constant time.
    #[cfg(rind_backend = "x86_64")]
    fn select_w7(&mut self, row: &[u64; 512], digit: u8, negate: u8) {
        low::bignum_aff_point_select_p256(&mut self.xy, row, digit);
        let y = self.y();
        low::bignum_mux(
            negate.into(),
            &mut self.xy[Self::Y],
            &y.negate_mod_p().0,
            &y.0,
        );
    }
}

#[derive(Clone, Copy, Debug)]
struct JacobianMontPoint {
    xyz: [u64; 12],
}

impl JacobianMontPoint {
    const X: Range<usize> = 0..4;
    const Y: Range<usize> = 4..8;
    const XY: Range<usize> = 0..8;
    const Z: Range<usize> = 8..12;

    fn infinity() -> Self {
        Self {
            xyz: [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
        }
    }

    fn public_is_infinity(&self) -> bool {
        self.z().public_eq(&FieldElement::default())
    }

    fn zero() -> Self {
        Self { xyz: [0; 12] }
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::X is 0..4, so the slice is 4 limbs"
    )]
    fn x(&self) -> FieldElement {
        FieldElement(self.xyz[Self::X].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Y is 4..8, so the slice is 4 limbs"
    )]
    fn y(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Y].try_into().unwrap())
    }

    #[expect(
        clippy::unwrap_used,
        reason = "Self::Z is 8..12, so the slice is 4 limbs"
    )]
    fn z(&self) -> FieldElement {
        FieldElement(self.xyz[Self::Z].try_into().unwrap())
    }

    /// `scalar * point`, by s2n-bignum's `p256_montjscalarmul`.
    #[cfg(not(any(rind_backend = "aarch64", rind_backend = "x86_64")))]
    fn multiply(scalar: &Scalar, point: &AffineMontPoint) -> Self {
        let mut r = Self::zero();
        low::p256_montjscalarmul(&mut r.xyz, &scalar.0, &Self::from_affine(point).xyz);
        r
    }

    /// `scalar * G`, as aws-lc's `ecp_nistz256_point_mul_base` computes it:
    /// one addition from each generator table row per Booth-recoded 7-bit
    /// window, with every row scanned whole.
    ///
    /// No addition doubles, which `p256_point_add_affine` cannot: the
    /// accumulator sums lower windows, so it is a smaller integer than the
    /// table point, in magnitude, and below n.
    ///
    /// The rows are indexed rather than zipped with the windows, which
    /// Aeneas cannot translate.
    #[cfg(rind_backend = "x86_64")]
    fn base_multiply(scalar: &Scalar) -> Self {
        let windows = scalar.booth_w7();
        let mut point = AffineMontPoint::default();

        // The first point is infinity, with a zero `z`, when its digit is zero.
        let (digit, sign) = windows[0];
        point.select_w7(&precomp::CURVE_GENERATOR_PRECOMP.0[0], digit, sign);
        let mut result = Self::from_affine(&point);
        low::bignum_mux(
            digit.into(),
            &mut result.xyz[Self::Z],
            &CURVE_ONE_MONT.0,
            &[0; 4],
        );

        #[allow(
            clippy::needless_range_loop,
            reason = "the rows are indexed rather than zipped, which Aeneas cannot translate"
        )]
        #[expect(
            clippy::indexing_slicing,
            reason = "w < 37, the number of windows and of table rows"
        )]
        for w in 1..37 {
            let (digit, sign) = windows[w];
            point.select_w7(&precomp::CURVE_GENERATOR_PRECOMP.0[w], digit, sign);
            low::p256_point_add_affine(&mut result.xyz, &point.xy);
        }
        result
    }

    /// Public one-shot Straus multiplication. Width 5 for P and width 6
    /// for G, whose first generator row holds at least 32 multiples.
    #[expect(
        clippy::indexing_slicing,
        reason = "both NAFs have 257 digits, and |p_digit| <= 15 so its half is below 8"
    )]
    fn public_twin_multiply(g: &Scalar, p: &Scalar, odd_multiples: &[AffineMontPoint; 8]) -> Self {
        let g_digits = g.public_naf::<6>();
        let p_digits = p.public_naf::<5>();
        #[cfg(rind_backend = "x86_64")]
        let g_multiples = &precomp::CURVE_GENERATOR_PRECOMP.0[0][..];
        #[cfg(not(rind_backend = "x86_64"))]
        let g_multiples = &precomp::CURVE_GENERATOR_PRECOMP[0][..];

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
                let mut tmp = AffineMontPoint::public_lookup(g_multiples, g_digit.unsigned_abs());
                if *g_digit < 0 {
                    tmp.negate_y();
                }
                result = result.public_add_affine(&tmp);
            }
        }
        result
    }

    /// Split a single width-4 NAF at bits 64, 128 and 192. Only the top
    /// slice has a 65th digit, the possible carry at bit 256. Horner's rule
    /// then shares 64 doublings, with the slice bases supplying the shifts.
    fn public_sliced_multiply(g: &Scalar, p: &Scalar, table: &[AffineMontPoint; 16]) -> Self {
        let digits = p.public_naf::<4>();
        let mut result = Self::infinity().public_add_slice_digit(table, 12, digits[256]);
        #[expect(
            clippy::indexing_slicing,
            clippy::arithmetic_side_effects,
            reason = "i < 64 so i + 192 <= 255"
        )]
        for i in (0..64).rev() {
            result = result.double();
            result = result.public_add_slice_digit(table, 0, digits[i]);
            result = result.public_add_slice_digit(table, 4, digits[i + 64]);
            result = result.public_add_slice_digit(table, 8, digits[i + 128]);
            result = result.public_add_slice_digit(table, 12, digits[i + 192]);
        }
        result.public_add_generator(g)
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

    /// Add g G directly from the shifted rows. A window above half the
    /// radix borrows one radix from the next row, leaving a signed digit
    /// whose magnitude fits the row. The short last window absorbs any carry.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "width is 6 or 7, row * width <= 252, and window plus carry is at most 128"
    )]
    fn public_add_generator(&self, g: &Scalar) -> Self {
        #[cfg(rind_backend = "x86_64")]
        let (rows, width) = (&precomp::CURVE_GENERATOR_PRECOMP.0, 7usize);
        #[cfg(not(rind_backend = "x86_64"))]
        let (rows, width) = (&precomp::CURVE_GENERATOR_PRECOMP, 6usize);

        let radix = 1u8 << width;
        let mut carry = 0;
        let mut result = *self;
        #[expect(clippy::needless_range_loop, reason = "Aeneas translates indexed rows")]
        for row in 0..rows.len() {
            let bit = row * width;
            let (word, shift) = (bit / 64, bit % 64);
            let mut window = g.0[word] >> shift;
            if shift + width > 64 && word < 3 {
                window |= g.0[word + 1] << (64 - shift);
            }
            let digit = (window as u8 & (radix - 1)) + carry;
            let negative = digit > radix / 2;
            carry = u8::from(negative);
            let magnitude = if negative { radix - digit } else { digit };
            if magnitude != 0 {
                let mut point = AffineMontPoint::public_lookup(&rows[row], magnitude);
                if negative {
                    point.negate_y();
                }
                result = result.public_add_affine(&point);
            }
        }
        result
    }

    fn from_affine(p: &AffineMontPoint) -> Self {
        let mut xyz: [u64; 12] = Default::default();
        xyz[Self::XY].copy_from_slice(&p.xy);
        xyz[Self::Z].copy_from_slice(&CURVE_ONE_MONT.0);
        Self { xyz }
    }

    #[cfg(any(test, not(rind_backend = "aarch64")))]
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
    /// `p256_montjmixadd` is proven to add unequal points, and to leave z
    /// zero when the points are equal or opposite, so it adds first, and
    /// only a zero z, a sum at infinity or of equal points, needs the check
    /// that tells the two apart.
    fn public_add_affine(&self, p: &AffineMontPoint) -> Self {
        if self.public_is_infinity() {
            return Self::from_affine(p);
        }

        let mut sum = *self;
        sum.add_inplace_affine(p);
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
    #[expect(clippy::indexing_slicing, reason = "i < 4, the limb count")]
    fn public_x_is(&self, r: &Scalar) -> bool {
        let z2 = self.z().mont_sqr();
        let is = |x: [u64; 4]| FieldElement(x).as_mont().mont_mul(&z2).public_eq(&self.x());
        if is(r.0) {
            return true;
        }
        let mut r_plus_n = [0; 4];
        let mut carry = false;
        for i in 0..4 {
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
        low::p256_montjdouble(&mut tmp.xyz, &self.xyz);
        tmp
    }

    fn double_inplace_n(&mut self, n: usize) {
        for _ in 0..n {
            *self = self.double();
        }
    }

    fn add_inplace_affine(&mut self, p: &AffineMontPoint) {
        let mut r = Self::infinity();
        low::p256_montjmixadd(&mut r.xyz, &self.xyz, &p.xy);
        *self = r;
    }

    /// `self + p` by `p256_montjadd`.
    ///
    /// Unspecified when the points are equal, opposite, or at infinity.
    /// ECDSA's odd multiples never hit them: each adds `2P` to a smaller odd multiple.
    #[must_use]
    fn add(&self, p: &Self) -> Self {
        let mut r = Self::infinity();
        low::p256_montjadd(&mut r.xyz, &self.xyz, &p.xyz);
        r
    }

    /// Return p0 if select == 0, p1 otherwise
    #[cfg(test)]
    #[must_use]
    fn select(p0: &Self, p1: &Self, select: u8) -> Self {
        let mut r = Self::zero();
        let select = select as u64;
        low::bignum_mux(select, &mut r.xyz[..], &p1.xyz[..], &p0.xyz[..]);
        r
    }
}

/// Whether `v` is below p, for public `v`.
///
/// A loop from the top limb rather than `Iterator::lt`, which Aeneas cannot
/// translate; the compiled code is the same.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 4, so j = 3 - i is a limb index"
)]
fn public_below_p(v: &[u64; 4]) -> bool {
    for i in 0..4 {
        let j = 3 - i;
        if v[j] != CURVE_PRIME[j] {
            return v[j] < CURVE_PRIME[j];
        }
    }
    false
}

#[derive(Clone, Copy, Debug, Default)]
struct FieldElement([u64; 4]);

impl FieldElement {
    const BYTES: usize = 32;

    fn inv(&self) -> Self {
        let mut r = Self::default();
        low::bignum_inv_p256(&mut r.0, &self.0);
        r
    }

    /// Montgomery squaring mod p256
    fn mont_sqr(&self) -> Self {
        let mut r = Self::default();
        low::bignum_montsqr_p256(&mut r.0, &self.0);
        r
    }

    /// Addition mod p256
    fn add(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_add_p256(&mut r.0, &self.0, &other.0);
        r
    }

    /// Montgomery multiplication mod p256
    fn mont_mul(&self, other: &Self) -> Self {
        let mut r = Self::default();
        low::bignum_montmul_p256(&mut r.0, &self.0, &other.0);
        r
    }

    /// `n` Montgomery squarings mod p256
    fn mont_sqr_n(&self, n: usize) -> Self {
        let mut r = *self;
        for _ in 0..n {
            r = r.mont_sqr();
        }
        r
    }

    /// `self` to the `(p + 1) / 4`th power, `2^254 - 2^222 + 2^190 + 2^94`,
    /// in Montgomery form: `x32 = self^(2^32 - 1)`, shifted past one set bit
    /// and then another.
    fn mont_sqrt_candidate(&self) -> Self {
        let x2 = self.mont_sqr_n(1).mont_mul(self);
        let x4 = x2.mont_sqr_n(2).mont_mul(&x2);
        let x8 = x4.mont_sqr_n(4).mont_mul(&x4);
        let x16 = x8.mont_sqr_n(8).mont_mul(&x8);
        let x32 = x16.mont_sqr_n(16).mont_mul(&x16);
        x32.mont_sqr_n(32)
            .mont_mul(self)
            .mont_sqr_n(96)
            .mont_mul(self)
            .mont_sqr_n(94)
    }

    /// Remove one montgomery factor
    fn demont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_demont_p256(&mut r.0, &self.0);
        r
    }

    /// Add a montgomery factor
    fn as_mont(&self) -> Self {
        let mut r = Self::default();
        low::bignum_tomont_p256(&mut r.0, &self.0);
        r
    }

    fn negate_mod_p(&self) -> Self {
        let mut r = Self::default();
        low::bignum_neg_p256(&mut r.0, &self.0);
        r
    }

    /// Public equality
    fn public_eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

#[derive(Default)]
pub(crate) struct Scalar([u64; 4]);

// SAFETY: plain words, so all zeroes is a value it can hold.
low::zeroable!(unsafe impl Zeroable for Scalar);

impl Scalar {
    pub(crate) const BYTES: usize = 32;

    /// Create a scalar from the given slice, which can be any size.
    ///
    /// If it is larger than 32 bytes, the leading bytes must be
    /// zero (this is deemed a non-secret property).
    ///
    /// This returns an error if the scalar is zero or larger than
    /// the curve order.
    pub(crate) fn from_bytes_checked(bytes: &[u8]) -> Result<Self, Error> {
        let full = Self(
            util::big_endian_slice_any_size_to_u64x4(bytes)
                .ok_or(KeyFormatError::ScalarOutOfRange)?,
        );

        full.into_range_check()
    }

    pub(crate) fn from_bytes_reduced(bytes: &[u8]) -> Result<Self, Error> {
        Ok(
            Self(util::big_endian_slice_any_size_to_u64x4(bytes).ok_or(Error::WrongLength)?)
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

    pub(crate) fn as_bytes(&self) -> [u8; Self::BYTES] {
        util::u64x4_to_big_endian(&self.0)
    }

    #[cfg(test)]
    fn small_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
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
        low::bignum_mod_n256(&mut r.0, &self.0);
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

    /// Return 2^512 mod n, ie MM mod n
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
        let mut temp = [0u64; 4 * 3];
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
        (0..256).map(|i| ((self.0[i / 64] >> (i % 64)) & 1) as u8)
    }

    /// The 37 Booth-recoded 7-bit windows of this scalar, lowest first, each
    /// a digit and its sign.
    #[cfg(rind_backend = "x86_64")]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "w is in 1..37, so bit <= 251, word <= 3, word + 1 is read only when word < 3, and shift > 56 keeps 64 - shift positive"
    )]
    fn booth_w7(&self) -> [(u8, u8); 37] {
        let mut windows = [(0, 0); 37];
        windows[0] = booth_recode_w7(((self.0[0] << 1) & 0xff) as u8);
        #[allow(
            clippy::needless_range_loop,
            reason = "indexed rather than `iter_mut`, which Aeneas cannot translate"
        )]
        for w in 1..37 {
            let bit = 7 * w - 1;
            let (word, shift) = (bit / 64, bit % 64);
            let mut value = self.0[word] >> shift;
            if shift > 56 && word < 3 {
                value |= self.0[word + 1] << (64 - shift);
            }
            windows[w] = booth_recode_w7((value & 0xff) as u8);
        }
        windows
    }

    /// The width-`W` non-adjacent form of this scalar, by
    /// [`low::public_naf`].
    fn public_naf<const W: u32>(&self) -> [i8; 257] {
        let mut digits = [0; 257];
        low::public_naf::<W>(&self.0, &mut digits);
        digits
    }
}

/// The signed digit and sign of an 8-bit Booth window, as the comment above
/// BoringSSL's `ec_GFp_nistp_recode_scalar_bits` describes.
#[cfg(rind_backend = "x86_64")]
fn booth_recode_w7(v: u8) -> (u8, u8) {
    let sign = !((v >> 7).wrapping_sub(1));

    let d = (1u16 << 8).wrapping_sub(v as u16).wrapping_sub(1) as u8;
    let d = (d & sign) | (v & !sign);
    let d = (d >> 1).wrapping_add(d & 1);

    (d, sign & 1)
}

/// 37 rows of the 64 multiples `i * 2^(7 * j) * G`, one row per 7-bit window.
///
/// 37 := 256 / 7 + 1, as Booth recoding carries into a window above the top bit.
///
/// On a cache line's boundary: pyca/verified-garbage's `d·G` reads the table
/// too, 32 bytes at a time, and measured 1.3% slower where those loads
/// crossed lines.
#[cfg(rind_backend = "x86_64")]
#[repr(C, align(64))]
pub(crate) struct AffineMontPointTable(pub(crate) [[u64; 512]; 37]);

/// 43 rows of the 32 multiples `i * 2^(6 * j) * G`, one row per 6-bit window.
///
/// 43 := 256 / 6 + 1, as Booth recoding carries into a window above the top bit.
#[cfg(not(rind_backend = "x86_64"))]
type AffineMontPointTable = [[u64; 256]; 43];

const CURVE_A_MONT: FieldElement = FieldElement([
    0xffff_ffff_ffff_fffc,
    0x0000_0003_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_fffc_0000_0004,
]);

const CURVE_B_MONT: FieldElement = FieldElement([
    0xd89c_df62_29c4_bddf,
    0xacf0_05cd_7884_3090,
    0xe5a2_20ab_f721_2ed6,
    0xdc30_061d_0487_4834,
]);

const CURVE_ONE_MONT: FieldElement = FieldElement([
    0x0000_0000_0000_0001,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_fffe,
]);

const CURVE_PRIME: [u64; 4] = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

const CURVE_ORDER: [u64; 4] = [
    0xf3b9_cac2_fc63_2551,
    0xbce6_faad_a717_9e84,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_0000_0000,
];

const CURVE_ORDER_MM: [u64; 4] = [
    0x83244c95be79eea2,
    0x4699799c49bd6fa6,
    0x2845b2392b6bec59,
    0x66e12d94f3d95620,
];

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
