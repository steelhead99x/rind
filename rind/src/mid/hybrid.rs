// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! MLKEM768-P256 and MLKEM1024-P384, the CG hybrids of ML-KEM with P-256
//! and P-384 that draft-irtf-cfrg-concrete-hybrid-kems defines.
//!
//! See <https://datatracker.ietf.org/doc/draft-irtf-cfrg-concrete-hybrid-kems/>.
//! The combiner is the one [`super::xwing`] uses, kept apart since `proofs/`
//! states X-Wing's over its fixed lengths. The elliptic-curve arithmetic is
//! rind's own. Nothing here branches on a secret except the
//! in-range bit of a NIST scalar, which [`crate::mid::p256::Scalar`] already
//! publishes: a rejected candidate says nothing of the one kept.

use core::fmt;

use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::mlkem::{self, FixedArray, Message, MlKem768, MlKem1024, Params};
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::sha3::{Sha3_256Context, Shake256Sponge};
use crate::mid::{p256, p384};

/// A NIST curve as the draft's nominal group.
pub(crate) trait Curve: Sized {
    type Kem: Params;
    type Private;
    type Public: Clone;
    const LABEL: &'static [u8];

    fn random_scalar(seed: &[u8]) -> Result<Self::Private, Error>;
    fn write_public(sk: &Self::Private, out: &mut [u8]);
    fn parse_public(bytes: &[u8]) -> Result<Self::Public, Error>;
    /// The X coordinate. `pk` is on the curve and `sk` is in `[1, n)`.
    fn write_secret(sk: &Self::Private, pk: &Self::Public, out: &mut [u8]);
}

/// P-256. `RandomScalar` draws up to four 32-byte candidates from 128 bytes.
pub enum CurveP256 {}

/// P-384. `RandomScalar` draws one 48-byte candidate.
pub enum CurveP384 {}

impl Curve for CurveP256 {
    type Kem = MlKem768;
    type Private = p256::PrivateKey;
    type Public = p256::PublicKey;
    const LABEL: &'static [u8] = b"MLKEM768-P256";

    fn random_scalar(seed: &[u8]) -> Result<Self::Private, Error> {
        // Candidates in order. Whether each is in `[1, n)` is public.
        let (candidates, _) = seed.as_chunks::<{ p256::Scalar::BYTES }>();
        for candidate in candidates {
            if let Ok(key) = p256::PrivateKey::from_bytes(candidate) {
                return Ok(key);
            }
        }
        Err(KeyFormatError::ScalarOutOfRange.into())
    }

    fn write_public(sk: &Self::Private, out: &mut [u8]) {
        out.copy_from_slice(&sk.public_key_uncompressed());
    }

    fn parse_public(bytes: &[u8]) -> Result<Self::Public, Error> {
        p256::PublicKey::from_x962_uncompressed(bytes)
    }

    #[expect(
        clippy::panic,
        reason = "only a fault reaches the panic: the scalar is in [1, n) and the peer point is on the curve"
    )]
    fn write_secret(sk: &Self::Private, pk: &Self::Public, out: &mut [u8]) {
        match sk.diffie_hellman(pk) {
            Ok(secret) => out.copy_from_slice(&secret.0),
            Err(_) => panic!("internal fault"),
        }
    }
}

impl Curve for CurveP384 {
    type Kem = MlKem1024;
    type Private = p384::PrivateKey;
    type Public = p384::PublicKey;
    const LABEL: &'static [u8] = b"MLKEM1024-P384";

    fn random_scalar(seed: &[u8]) -> Result<Self::Private, Error> {
        p384::PrivateKey::from_bytes(seed)
    }

    fn write_public(sk: &Self::Private, out: &mut [u8]) {
        out.copy_from_slice(&sk.public_key_uncompressed());
    }

    fn parse_public(bytes: &[u8]) -> Result<Self::Public, Error> {
        p384::PublicKey::from_x962_uncompressed(bytes)
    }

    #[expect(
        clippy::panic,
        reason = "only a fault reaches the panic: the scalar is in [1, n) and the peer point is on the curve"
    )]
    fn write_secret(sk: &Self::Private, pk: &Self::Public, out: &mut [u8]) {
        match sk.diffie_hellman(pk) {
            Ok(secret) => out.copy_from_slice(&secret.0),
            Err(_) => panic!("internal fault"),
        }
    }
}

const P256_ELEMENT: usize = 65;
const P256_SS: usize = 32;
const P256_SCALAR_SEED: usize = 128;
/// `Nek` of MLKEM768-P256.
pub(crate) const P256_EK: usize = 1184 + P256_ELEMENT;
/// `Nct` of MLKEM768-P256.
pub(crate) const P256_CT: usize = 1088 + P256_ELEMENT;
const P256_EXPANDED: usize = 64 + P256_SCALAR_SEED;
/// `EncapsDerand` input of MLKEM768-P256.
pub(crate) const P256_RANDOM: usize = 32 + P256_SCALAR_SEED;

const P384_ELEMENT: usize = 97;
const P384_SS: usize = 48;
const P384_SCALAR_SEED: usize = 48;
/// `Nek` of MLKEM1024-P384.
pub(crate) const P384_EK: usize = 1568 + P384_ELEMENT;
/// `Nct` of MLKEM1024-P384.
pub(crate) const P384_CT: usize = 1568 + P384_ELEMENT;
const P384_EXPANDED: usize = 64 + P384_SCALAR_SEED;
/// `EncapsDerand` input of MLKEM1024-P384.
pub(crate) const P384_RANDOM: usize = 32 + P384_SCALAR_SEED;

#[expect(
    clippy::arithmetic_side_effects,
    reason = "each hybrid length is its ML-KEM length plus the uncompressed point, both fixed by the draft"
)]
const fn prefix(total: usize, element: usize) -> usize {
    total - element
}

const _: () = {
    assert!(P256_ELEMENT == p256::PublicKey::BYTES);
    assert!(P384_ELEMENT == p384::PublicKey::BYTES);
    assert!(P256_EK == 1249 && P256_CT == 1153 && P256_RANDOM == 160);
    assert!(P384_EK == 1665 && P384_CT == 1665 && P384_RANDOM == 80);
};

/// MLKEM768-P256's decapsulation key.
pub(crate) type DecapP256 =
    DecapKey<CurveP256, P256_ELEMENT, P256_SS, P256_EK, P256_CT, P256_EXPANDED, P256_RANDOM>;
/// MLKEM768-P256's encapsulation key.
pub(crate) type EncapP256 =
    EncapKey<CurveP256, P256_ELEMENT, P256_SS, P256_EK, P256_CT, P256_EXPANDED, P256_RANDOM>;
/// MLKEM768-P256's ciphertext.
pub(crate) type CiphertextP256 = Ciphertext<CurveP256, P256_ELEMENT, P256_CT>;

/// MLKEM1024-P384's decapsulation key.
pub(crate) type DecapP384 =
    DecapKey<CurveP384, P384_ELEMENT, P384_SS, P384_EK, P384_CT, P384_EXPANDED, P384_RANDOM>;
/// MLKEM1024-P384's encapsulation key.
pub(crate) type EncapP384 =
    EncapKey<CurveP384, P384_ELEMENT, P384_SS, P384_EK, P384_CT, P384_EXPANDED, P384_RANDOM>;
/// MLKEM1024-P384's ciphertext.
pub(crate) type CiphertextP384 = Ciphertext<CurveP384, P384_ELEMENT, P384_CT>;

/// The hybrid's private key: the 32-byte seed's expansion, kept so
/// decapsulation does not expand it again.
#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
pub struct DecapKey<
    C: Curve,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> {
    scalar: C::Private,
    /// `ek_T`, uncompressed, which the combiner hashes.
    pk: [u8; ELEMENT],
    point: C::Public,
    mlkem: mlkem::DecapKey<C::Kem>,
}

#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> DecapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
    /// Wipes and frees ML-KEM's decoded key, so a holder's drop can wipe
    /// the rest of this value.
    pub(crate) fn free_decoded(&mut self) {
        self.mlkem.free_decoded();
    }

    /// `GenerateKeyPair`: a fresh 32-byte seed and the key it expands to.
    ///
    /// Fails if the random source fails, or if `RandomScalar` rejects every
    /// candidate in the expansion. The latter is negligible for a uniform seed.
    pub(crate) fn generate() -> Result<(Self, [u8; 32]), Error> {
        let _entry = low::Entry::new_secret();
        let mut seed = [0u8; 32];
        SystemRandom.fill(&mut seed)?;
        low::ct::secret_slice(&mut seed);
        Ok((Self::from_seed(&seed)?, seed))
    }

    /// `DeriveKeyPair`: expand `seed` with SHAKE256, then ML-KEM's
    /// `KeyGen_internal` and the group's `RandomScalar`.
    pub(crate) fn from_seed(seed: &[u8; 32]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        #[cfg(any(test, feature = "__ctgrind"))]
        let seed = &low::ct::into_secret(*seed);

        let mut expanded = [0u8; EXPANDED];
        let mut shake = Shake256Sponge::new();
        shake.absorb(seed);
        shake.finish().squeeze(&mut expanded);

        let (mlkem_seed, scalar_seed) = expanded.split_at(64);
        let mut mlkem_seed_arr = [0u8; 64];
        mlkem_seed_arr.copy_from_slice(mlkem_seed);
        let mlkem = mlkem::DecapKey::<C::Kem>::keygen_internal(&mlkem_seed_arr);
        let scalar = C::random_scalar(scalar_seed)?;
        let mut pk = [0u8; ELEMENT];
        C::write_public(&scalar, &mut pk);
        let point = C::parse_public(&pk).map_err(|_| Error::Fault)?;
        Ok(Self {
            scalar,
            pk,
            point,
            mlkem,
        })
    }

    /// The encapsulation key, `ek_PQ || ek_T`.
    pub(crate) fn encapsulation_key(&self) -> EncapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM> {
        let _entry = low::Entry::new_public();
        let mlkem = self.mlkem.encapsulation_key();
        let mut bytes = [0u8; EK];
        let (ek_pq, ek_t) = bytes.split_at_mut(prefix(EK, ELEMENT));
        ek_pq.copy_from_slice(mlkem.as_bytes().as_ref());
        ek_t.copy_from_slice(&self.pk);
        EncapKey {
            bytes,
            point: self.point.clone(),
            mlkem,
        }
    }

    /// `Decaps`: ML-KEM's implicit rejection, then the group's shared secret.
    ///
    /// The ciphertext's point was checked when it was parsed, so this cannot
    /// fail.
    #[expect(
        clippy::expect_used,
        reason = "the ML-KEM prefix is the parameter set's ciphertext length, checked when the ciphertext was parsed"
    )]
    pub(crate) fn decaps(&self, ciphertext: &Ciphertext<C, ELEMENT, CT>) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        let (ct_pq, ct_t) = ciphertext.bytes.split_at(prefix(CT, ELEMENT));
        let ct_pq = mlkem::Ciphertext::<C::Kem>::from_slice(ct_pq)
            .expect("a ciphertext's ML-KEM prefix is its parameter set's length");
        let ss_pq = self.mlkem.decaps(&ct_pq);
        let mut ss_t = [0u8; SS];
        C::write_secret(&self.scalar, &ciphertext.point, &mut ss_t);
        combiner(ss_pq.as_ref(), &ss_t, ct_t, &self.pk, C::LABEL)
    }
}

impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> Drop for DecapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
    fn drop(&mut self) {
        self.mlkem.free_decoded();
        low::zeroise_value(self);
    }
}

impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> low::Zeroable for DecapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
}

/// An encapsulation key.
#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
pub struct EncapKey<
    C: Curve,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> {
    bytes: [u8; EK],
    point: C::Public,
    mlkem: mlkem::EncapKey<C::Kem>,
}

#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> EncapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
    pub(crate) fn free_decoded(&mut self) {
        self.mlkem.free_decoded();
    }

    /// Parse `ek_PQ || ek_T`.
    ///
    /// Fails on the wrong length, on ML-KEM's modulus check, or when the
    /// traditional half is not an uncompressed point on the curve.
    pub(crate) fn from_bytes(input: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        let bytes: [u8; EK] = input.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        let (ek_pq, ek_t) = bytes.split_at(prefix(EK, ELEMENT));
        let mlkem_bytes = <C::Kem as Params>::EncapKeyBytes::from_slice(ek_pq)
            .ok_or(KeyFormatError::WrongLength)?;
        // The point first: `mlkem::EncapKey` leaves its decoded form's wipe to
        // its holder, so nothing may fail after it is decoded.
        let point = C::parse_public(ek_t)?;
        let mlkem = mlkem::EncapKey::from_bytes(&mlkem_bytes)?;
        Ok(Self {
            bytes,
            point,
            mlkem,
        })
    }

    pub(crate) fn as_bytes(&self) -> &[u8; EK] {
        &self.bytes
    }

    /// `Encaps`: a fresh ML-KEM message and a fresh scalar seed.
    pub(crate) fn encaps(&self) -> Result<(SharedSecret, Ciphertext<C, ELEMENT, CT>), Error> {
        let _entry = low::Entry::new_secret();
        let mut randomness = [0u8; RANDOM];
        SystemRandom.fill(&mut randomness)?;
        self.encaps_derand(&randomness)
    }

    /// `EncapsDerand`. `randomness` is ML-KEM's message, then the group's
    /// `RandomScalar` seed.
    pub(crate) fn encaps_derand(
        &self,
        randomness: &[u8; RANDOM],
    ) -> Result<(SharedSecret, Ciphertext<C, ELEMENT, CT>), Error> {
        #[cfg(any(test, feature = "__ctgrind"))]
        let randomness = &low::ct::into_secret(*randomness);

        let (m_bytes, scalar_seed) = randomness.split_at(32);
        let mut m = [0u8; 32];
        m.copy_from_slice(m_bytes);
        let scalar = C::random_scalar(scalar_seed)?;
        let mut ct_t = [0u8; ELEMENT];
        C::write_public(&scalar, &mut ct_t);
        let point = C::parse_public(&ct_t).map_err(|_| Error::Fault)?;
        let mut ss_t = [0u8; SS];
        C::write_secret(&scalar, &self.point, &mut ss_t);
        let (ss_pq, ct_pq) = self.mlkem.encaps_internal(Message(m));

        let mut bytes = [0u8; CT];
        let (ct_pq_out, ct_t_out) = bytes.split_at_mut(prefix(CT, ELEMENT));
        ct_pq_out.copy_from_slice(ct_pq.as_ref());
        ct_t_out.copy_from_slice(&ct_t);
        let (_, ek_t) = self.bytes.split_at(prefix(EK, ELEMENT));
        Ok((
            combiner(ss_pq.as_ref(), &ss_t, &ct_t, ek_t, C::LABEL),
            Ciphertext { bytes, point },
        ))
    }
}

impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> Clone for EncapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes,
            point: self.point.clone(),
            mlkem: self.mlkem.clone(),
        }
    }
}

impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> Drop for EncapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
    fn drop(&mut self) {
        self.mlkem.free_decoded();
        low::zeroise_value(self);
    }
}

impl<
    C,
    const ELEMENT: usize,
    const SS: usize,
    const EK: usize,
    const CT: usize,
    const EXPANDED: usize,
    const RANDOM: usize,
> low::Zeroable for EncapKey<C, ELEMENT, SS, EK, CT, EXPANDED, RANDOM>
where
    C: Curve,
{
}

/// A ciphertext, `ct_PQ || ct_T`, with `ct_T` checked on the curve.
#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
pub struct Ciphertext<C: Curve, const ELEMENT: usize, const CT: usize> {
    bytes: [u8; CT],
    point: C::Public,
}

impl<C: Curve, const ELEMENT: usize, const CT: usize> Clone for Ciphertext<C, ELEMENT, CT> {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes,
            point: self.point.clone(),
        }
    }
}

#[allow(
    private_bounds,
    reason = "Curve stays crate-private; these types are only named through doc(hidden) associated types"
)]
impl<C, const ELEMENT: usize, const CT: usize> Ciphertext<C, ELEMENT, CT>
where
    C: Curve,
{
    /// The ciphertext. The wrong length is [`Error::WrongLength`]. A
    /// traditional half that is not an uncompressed point on the curve is
    /// [`Error::KeyRejected`].
    pub(crate) fn parse(input: &[u8]) -> Result<Self, Error> {
        let bytes: [u8; CT] = input.try_into().map_err(|_| Error::WrongLength)?;
        let (_, ct_t) = bytes.split_at(prefix(CT, ELEMENT));
        let point = C::parse_public(ct_t)?;
        Ok(Self { bytes, point })
    }
}

impl<C: Curve, const ELEMENT: usize, const CT: usize> fmt::Debug for Ciphertext<C, ELEMENT, CT> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Ciphertext").field(&self.bytes).finish()
    }
}

impl<C: Curve, const ELEMENT: usize, const CT: usize> AsRef<[u8]> for Ciphertext<C, ELEMENT, CT> {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

/// The CG framework's `C2PRICombiner`: SHA3-256 of
/// `ss_PQ || ss_T || ct_T || ek_T || label`.
fn combiner(
    ss_pq: &[u8; 32],
    ss_t: &[u8],
    ct_t: &[u8],
    ek_t: &[u8],
    label: &[u8],
) -> SharedSecret {
    let mut h = Sha3_256Context::new();
    h.update(ss_pq);
    h.update(ss_t);
    h.update(ct_t);
    h.update(ek_t);
    h.update(label);
    SharedSecret(h.finish())
}

/// A 32-byte shared secret, wiped on drop.
pub struct SharedSecret([u8; 32]);

impl AsRef<[u8; 32]> for SharedSecret {
    fn as_ref(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        low::zeroise(&mut self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p256_keeps_the_first_scalar_in_range() {
        let mut seed = [0xffu8; P256_SCALAR_SEED];
        assert!(CurveP256::random_scalar(&seed).is_err());
        // 1, big-endian, is in range and is the second candidate. The first
        // stays at or above the order.
        seed[32..64].fill(0);
        seed[63] = 1;
        let key = CurveP256::random_scalar(&seed).unwrap();
        let mut expect = [0u8; 32];
        expect[31] = 1;
        assert_eq!(low::ct::into_public(key.secret_bytes()), expect);
    }

    #[test]
    fn p384_rejects_zero_and_all_ones() {
        assert!(CurveP384::random_scalar(&[0; 48]).is_err());
        assert!(CurveP384::random_scalar(&[0xff; 48]).is_err());
        let mut seed = [0u8; 48];
        seed[47] = 1;
        assert!(CurveP384::random_scalar(&seed).is_ok());
    }
}
