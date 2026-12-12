// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The edwards25519 group over curve25519-dalek for Ed25519, ristretto255, and ECVRF.

use alloc::vec::Vec;

use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};

use crate::error::Error;
use crate::low;
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::util;

// Both are plain integer arrays in every dalek backend, so all zeroes is a
// value they can hold.
impl low::Zeroable for Scalar {}
impl low::Zeroable for Point {}

/// A point on edwards25519.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Point(pub(crate) EdwardsPoint);

impl Point {
    /// RFC 8032 5.1.3's decoding, or `None` for an encoding it rejects: `y`
    /// not below `p`, no point with that `y`, or `x = 0` with the sign bit
    /// set, as s2n-bignum's `edwards25519_decode` does on the other
    /// backends.
    ///
    /// Only public encodings are decoded: whether one decodes is public.
    pub(crate) fn from_bytes(bytes: &[u8; 32]) -> Option<Self> {
        // dalek reduces `y` modulo `p`, and takes a set sign bit on `x = 0`
        // (where `y = ±1`) as `x = 0`, so each point would have a second
        // encoding.
        let mut y = *bytes;
        y[31] &= 0x7f;
        let negative_zero = bytes[31] >> 7 == 1 && (y == ONE || y == P_MINUS_ONE);
        if !is_below_p(&y) || negative_zero {
            return None;
        }
        CompressedEdwardsY(*bytes).decompress().map(Self)
    }

    /// RFC 8032 5.1.2's encoding.
    pub(crate) fn to_bytes(self) -> [u8; 32] {
        self.0.compress().0
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn neg(&self) -> Self {
        Self(-self.0)
    }

    /// `8 * self`, which leaves only its component in the prime-order
    /// subgroup.
    pub(crate) fn mul_by_cofactor(&self) -> Self {
        Self(self.0.mul_by_cofactor())
    }

    /// Variable-time generator-plus-point sum for public inputs.
    pub(crate) fn public_mul_base_add(&self, g: &Scalar, p: &Scalar) -> Self {
        Self(EdwardsPoint::vartime_double_scalar_mul_basepoint(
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
        let mut sum = EdwardsPoint::identity();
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
                false => EdwardsPoint::vartime_multiscalar_mul(
                    pass.iter().map(|(_, scalar)| &scalar.0),
                    pass.iter().map(|(point, _)| &point.0),
                ),
            };
            if terms.peek().is_none() {
                return Self(sum);
            }
        }
    }

    /// `[scalar]B`, for the curve's base point `B`.
    pub(crate) fn mul_base(scalar: &Scalar) -> Self {
        Self(EdwardsPoint::mul_base(&scalar.0))
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn add(&self, other: &Self) -> Self {
        Self(self.0 + other.0)
    }

    /// `[scalar]self`, in constant time.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's point operators are group operations, which cannot overflow or panic"
    )]
    pub(crate) fn mul(&self, scalar: &Scalar) -> Self {
        Self(self.0 * scalar.0)
    }
}

/// `y = 1`, little-endian.
const ONE: [u8; 32] = {
    let mut one = [0u8; 32];
    one[0] = 1;
    one
};

/// `y = p - 1 = 2^255 - 20`, little-endian.
const P_MINUS_ONE: [u8; 32] = {
    let mut p = [0xffu8; 32];
    p[0] = 0xec;
    p[31] = 0x7f;
    p
};

/// Whether the little-endian `y` is below `p = 2^255 - 19`: whether, at its
/// highest byte that differs from `p - 1`'s, it is the smaller, or no byte
/// differs.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i starts at y.len() and is decremented only while above zero, so it indexes y and P_MINUS_ONE, both 32 bytes"
)]
fn is_below_p(y: &[u8; 32]) -> bool {
    let mut i = y.len();
    while i > 0 {
        i -= 1;
        if y[i] != P_MINUS_ONE[i] {
            return y[i] < P_MINUS_ONE[i];
        }
    }
    true
}

/// An integer modulo the prime order `L` of edwards25519's base point,
/// reduced.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Scalar(pub(crate) curve25519_dalek::Scalar);

impl Scalar {
    /// `1`.
    pub(crate) const ONE: Self = Self(curve25519_dalek::Scalar::ONE);

    /// Reads a little-endian scalar, or `None` unless it is below `L`.
    ///
    /// Whether it is below `L` is public; the value stays secret.
    pub(crate) fn from_canonical_bytes(bytes: &[u8; 32]) -> Option<Self> {
        // rind compares against `L` itself: dalek's canonicity check goes
        // through subtle's `ct_eq`, which branches on 32-bit PowerPC. A
        // canonical scalar is its own reduction.
        const ORDER: [u64; 4] = [
            0x5812631a5cf5d3ed,
            0x14def9dea2f79cd6,
            0x0000000000000000,
            0x1000000000000000,
        ];
        let canonical = low::bignum_cmp_lt(&util::little_endian_to_u64x4(bytes), &ORDER);
        (low::ct::into_public(canonical) == 1)
            .then(|| Self(curve25519_dalek::Scalar::from_bytes_mod_order(*bytes)))
    }

    /// Reduces 64 little-endian bytes modulo `L`.
    pub(crate) fn from_uniform_bytes(bytes: &[u8; 64]) -> Self {
        Self(curve25519_dalek::Scalar::from_bytes_mod_order_wide(bytes))
    }

    pub(crate) fn to_bytes(self) -> [u8; 32] {
        self.0.to_bytes()
    }

    /// `self * other mod L`.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "only tests multiply scalars alone until FROST does"
        )
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's scalar operators are arithmetic mod L, which cannot overflow or panic"
    )]
    pub(crate) fn mul(&self, other: &Self) -> Self {
        Self(self.0 * other.0)
    }

    /// `self * other + addend mod L`.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's scalar operators are arithmetic mod L, which cannot overflow or panic"
    )]
    pub(crate) fn mul_add(&self, other: &Self, addend: &Self) -> Self {
        Self(self.0 * other.0 + addend.0)
    }

    /// `1 / self mod L`, or `None` for zero, which has no inverse.
    ///
    /// Whether `self` is zero is public; the value stays secret.
    pub(crate) fn invert(&self) -> Option<Self> {
        let zero = low::ct::into_public(self.is_zero());
        (!zero).then(|| Self(self.0.invert()))
    }

    /// `-self mod L`.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "dalek's scalar operators are arithmetic mod L, which cannot overflow or panic"
    )]
    pub(crate) fn neg(&self) -> Self {
        Self(-self.0)
    }

    /// Whether this is zero, computed in constant time. Not dalek's `==`:
    /// on 32-bit PowerPC, LLVM compiles subtle's byte comparisons to a branch
    /// on each byte (see UPSTREAM.md, "subtle's comparisons branch on 32-bit
    /// PowerPC").
    pub(crate) fn is_zero(&self) -> bool {
        let any = self
            .0
            .as_bytes()
            .iter()
            .fold(0, |acc, b| acc | u64::from(*b));
        low::ct::flag(low::ct::is_zero(any))
    }

    /// A uniformly random nonzero scalar: 64 bytes from the system's random
    /// source, reduced modulo `L`.
    pub(crate) fn random() -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        // Zero has a chance of 2^-252 a draw, so only a broken source fails.
        for _ in 0..64 {
            let mut bytes = [0u8; 64];
            SystemRandom.fill(&mut bytes)?;
            low::ct::secret_slice(&mut bytes);
            let scalar = Self::from_uniform_bytes(&bytes);
            if !low::ct::into_public(scalar.is_zero()) {
                return Ok(scalar);
            }
        }
        Err(Error::RngFailed)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    /// `is_zero` and `invert` agree with dalek's comparison on zero, on `L`,
    /// which reduces to it, and on each single bit below 252 (the higher ones
    /// reduce to several), which a check of only some bytes would miss.
    #[test]
    fn is_zero_sees_every_bit() {
        let order: [u8; 32] =
            hex::decode("edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010")
                .unwrap()
                .try_into()
                .unwrap();
        let mut inputs = vec![[0; 32], order];
        for bit in 0..256 {
            let mut bytes = [0; 32];
            bytes[bit / 8] = 1 << (bit % 8);
            inputs.push(bytes);
        }
        for bytes in inputs {
            let s = curve25519_dalek::Scalar::from_bytes_mod_order(bytes);
            let zero = s == curve25519_dalek::Scalar::ZERO;
            assert_eq!(Scalar(s).is_zero(), zero, "{bytes:02x?}");
            assert_eq!(Scalar(s).invert().is_none(), zero, "{bytes:02x?}");
        }
    }
}
