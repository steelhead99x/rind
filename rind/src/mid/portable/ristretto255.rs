// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ristretto255 (RFC 9496) over curve25519-dalek.

use alloc::vec::Vec;

use curve25519_dalek::constants::RISTRETTO_BASEPOINT_TABLE;
use curve25519_dalek::ristretto::{CompressedRistretto, RistrettoPoint};

use crate::low;
pub(crate) use crate::mid::edwards25519::Scalar;

/// A ristretto255 element.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Element(RistrettoPoint);

impl Element {
    /// Variable-time generator-plus-point sum for public inputs.
    pub(crate) fn public_mul_base_add(&self, g: &Scalar, p: &Scalar) -> Self {
        Self(RistrettoPoint::vartime_double_scalar_mul_basepoint(
            &p.0, &self.0, &g.0,
        ))
    }

    /// Variable-time sum of public point products, in passes of at most
    /// [`SUM_PASS`](crate::mid::SUM_PASS) terms, since dalek's sum holds
    /// scratch for each term it is given.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn public_mul_sum<'a>(
        terms: impl IntoIterator<Item = (&'a Self, &'a Scalar)>,
    ) -> Self {
        use curve25519_dalek::traits::{Identity, VartimeMultiscalarMul};
        let mut terms = terms.into_iter().peekable();
        let mut pass = Vec::with_capacity(terms.size_hint().0.min(crate::mid::SUM_PASS));
        let mut sum = RistrettoPoint::identity();
        loop {
            pass.clear();
            pass.extend(terms.by_ref().take(crate::mid::SUM_PASS));
            // FROST's share check for participant 1 weights every term by one,
            // which dalek's sum would still run a full doubling chain for.
            sum += match pass
                .iter()
                .all(|(_, scalar)| scalar.0 == curve25519_dalek::Scalar::ONE)
            {
                true => pass.iter().map(|(point, _)| point.0).sum(),
                false => RistrettoPoint::vartime_multiscalar_mul(
                    pass.iter().map(|(_, scalar)| &scalar.0),
                    pass.iter().map(|(point, _)| &point.0),
                ),
            };
            if terms.peek().is_none() {
                return Self(sum);
            }
        }
    }

    /// `[scalar]G`, for the generator `G`.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn mul_base(scalar: &Scalar) -> Self {
        low::Entry::assert_held();
        Self(RISTRETTO_BASEPOINT_TABLE * &scalar.0)
    }

    /// RFC 9496 4.3.1's decoding, or `None` for an encoding it rejects.
    ///
    /// dalek branches on whether the encoding is canonical and non-negative,
    /// and then on whether it decodes, so only a public encoding is in
    /// constant time; every encoding rind decodes is a peer's.
    pub(crate) fn from_bytes(bytes: &[u8; 32]) -> Option<Self> {
        low::Entry::assert_held();
        CompressedRistretto(*bytes).decompress().map(Self)
    }

    /// RFC 9496 4.3.2's encoding.
    pub(crate) fn to_bytes(self) -> [u8; 32] {
        low::Entry::assert_held();
        self.0.compress().to_bytes()
    }

    /// 1 if `self` is the identity, else 0, in constant time: dalek's `==`
    /// is its `ct_eq`.
    pub(crate) fn is_identity(&self) -> u64 {
        use curve25519_dalek::traits::Identity;
        low::Entry::assert_held();
        u64::from(self.0 == RistrettoPoint::identity())
    }

    /// RFC 9496 4.3.4's one-way map from 64 uniformly random bytes.
    pub(crate) fn from_uniform_bytes(bytes: &[u8; 64]) -> Self {
        low::Entry::assert_held();
        Self(RistrettoPoint::from_uniform_bytes(bytes))
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    #[cfg(test)]
    pub(crate) fn add(&self, other: &Self) -> Self {
        Self(self.0 + other.0)
    }

    /// `[scalar]self`, in constant time.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn mul(&self, scalar: &Scalar) -> Self {
        low::Entry::assert_held();
        Self(self.0 * scalar.0)
    }
}
