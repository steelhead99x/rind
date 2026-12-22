// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#![deny(unsafe_code)]

// libcrux exposes whole operations rather than the field and bignum
// arithmetic these build on, so the portable backend, which armv7 builds on,
// swaps them at this layer.
#[cfg(not(any(rind_backend = "arm", rind_backend = "portable")))]
pub(super) mod aes_gcm;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
#[path = "portable/aes_gcm.rs"]
pub(super) mod aes_gcm;
#[cfg(not(any(rind_backend = "arm", rind_backend = "portable")))]
pub(super) mod ed25519;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
#[path = "portable/ed25519.rs"]
pub(super) mod ed25519;
#[cfg_attr(
    any(rind_backend = "arm", rind_backend = "portable"),
    path = "portable/ristretto255.rs"
)]
pub(super) mod ristretto255;

pub(super) mod aes;
pub(super) mod aes_cbc;
pub(super) mod aes_kw;
pub(super) mod argon2;
pub(super) mod blake2b;
pub(super) mod chacha20;
pub(super) mod chacha20poly1305;
#[cfg_attr(
    any(rind_backend = "arm", rind_backend = "portable"),
    path = "portable/edwards25519.rs"
)]
pub(super) mod edwards25519;
pub(super) mod gcm_sealer;
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
pub(super) mod half_size;
pub(super) mod hash_to_curve;
pub(super) mod hybrid;
pub(super) mod md5;
#[cfg(feature = "ml-dsa")]
pub(super) mod mldsa;
pub(super) mod mlkem;
pub(super) mod p256;
pub(super) mod p384;
pub(super) mod p521;
pub(super) mod pbkdf2_vg;
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod ristretto255_tests;
pub(super) mod rng;
pub(super) mod rsa_key_size;
pub(super) mod rsa_priv;
pub(super) mod rsa_pub;
pub(super) mod sha1;
pub(super) mod sha2;
pub(super) mod sha3;
#[cfg(feature = "slh-dsa")]
pub(super) mod slhdsa;
pub(super) mod util;
pub(super) mod x25519;
pub(super) mod xchacha20poly1305;
pub(super) mod xwing;

use alloc::vec::Vec;

/// Terms per pass of a public sum. Each pass carries the last one's sum as a
/// term of scalar one, so a sum's scratch stays bounded whatever the batch,
/// for a doubling chain more per pass.
pub(crate) const SUM_PASS: usize = 128;

/// A public sum's passes over one group, which [`sum_passes`] runs.
///
/// The passes are a trait rather than closures so that the proofs' model of
/// `sum_passes`, whose iterator adapters Aeneas cannot translate, reaches each
/// group's translated pass through the trait.
pub(crate) trait SumPass {
    /// The points summed.
    type Point;
    /// Their scalars.
    type Scalar;
    /// A point and its scalar, as a pass reads them.
    type Term;
    /// A pass's sum.
    type Sum;

    /// The term for `scalar * point`.
    fn term(point: &Self::Point, scalar: &Self::Scalar) -> Self::Term;

    /// The term of scalar one that carries `sum` into the next pass, if any.
    fn carry(sum: &Self::Sum) -> Option<Self::Term>;

    /// The sum of each term's scalar times its point, for a whole input of at
    /// most two terms.
    fn few(terms: &[Self::Term]) -> Self::Sum;

    /// The sum of each term's scalar times its point, for a pass of a longer
    /// input.
    fn pass(terms: &[Self::Term]) -> Self::Sum;
}

/// The sum of each scalar times its point, in passes of at most [`SUM_PASS`]
/// terms, each carrying the last one's sum. A sum of at most two terms
/// allocates no pass buffer.
pub(crate) fn sum_passes<'a, S: SumPass>(
    terms: impl Iterator<Item = (&'a S::Point, &'a S::Scalar)>,
) -> S::Sum
where
    S::Point: 'a,
    S::Scalar: 'a,
{
    let mut terms = terms
        .map(|(point, scalar)| S::term(point, scalar))
        .peekable();
    let Some(first) = terms.next() else {
        return S::few(&[]);
    };
    let Some(second) = terms.next() else {
        return S::few(&[first]);
    };
    if terms.peek().is_none() {
        return S::few(&[first, second]);
    }
    let size = terms.size_hint().0.saturating_add(2).min(SUM_PASS);
    let mut pass = Vec::with_capacity(size.saturating_add(1));
    pass.extend([first, second]);
    pass.extend(terms.by_ref().take(SUM_PASS - 2));
    loop {
        let sum = S::pass(&pass);
        if terms.peek().is_none() {
            return sum;
        }
        pass.clear();
        pass.extend(S::carry(&sum));
        pass.extend(terms.by_ref().take(SUM_PASS));
    }
}

/// Width-two Straus over public NIST points. At each digit the Jacobian sum
/// doubles and gains the signed bases for that column. The only odd multiple
/// needed is the input affine point, so no table needs normalization.
macro_rules! public_straus {
    ($affine:ty, $words:literal, $digits:literal) => {
        /// The sum of each scalar times its point, from their width-two forms.
        fn public_sum(terms: &[($affine, [u64; $words])]) -> Self {
            let mut forms = alloc::vec::Vec::new();
            for (point, scalar) in terms {
                let mut digits = [0; $digits];
                crate::low::public_naf::<2>(scalar, &mut digits);
                forms.push((*point, digits));
            }
            Self::public_straus(&forms)
        }

        /// Normalizes one pass for the next pass, whose carry is affine.
        fn public_sum_pass(terms: &[($affine, [u64; $words])]) -> Option<$affine> {
            let total = Self::public_sum(terms);
            if total.public_is_infinity() {
                None
            } else {
                Some(total.as_affine())
            }
        }

        fn public_straus(terms: &[($affine, [i8; $digits])]) -> Self {
            let mut sum = Self::infinity();
            for i in (0..$digits).rev() {
                if !sum.public_is_infinity() {
                    sum = sum.double();
                }
                sum = sum.public_add_column(terms, i);
            }
            sum
        }

        #[expect(
            clippy::indexing_slicing,
            reason = "the column is below the digit count"
        )]
        fn public_add_column(mut self, terms: &[($affine, [i8; $digits])], i: usize) -> Self {
            for (point, digits) in terms {
                self = self.public_add_digit(point, digits[i]);
            }
            self
        }

        fn public_add_digit(self, point: &$affine, digit: i8) -> Self {
            if digit > 0 {
                self.public_add_affine(point)
            } else if digit < 0 {
                let mut negative = *point;
                negative.negate_y();
                self.public_add_affine(&negative)
            } else {
                self
            }
        }
    };
}
pub(super) use public_straus;

/// A NIST curve's [`SumPass`]: a pass's Jacobian sum, as its affine point or
/// `None` at infinity, which carries nothing into the next pass.
macro_rules! nist_sum_pass {
    ($jacobian:ty, $affine:ty, $words:literal) => {
        impl crate::mid::SumPass for $jacobian {
            type Point = Point;
            type Scalar = Scalar;
            type Term = ($affine, [u64; $words]);
            type Sum = Option<Point>;

            fn term(point: &Point, scalar: &Scalar) -> Self::Term {
                (point.0, scalar.0)
            }

            fn carry(sum: &Option<Point>) -> Option<Self::Term> {
                let point = sum.as_ref()?;
                let mut one = [0; $words];
                one[0] = 1;
                Some((point.0, one))
            }

            fn few(terms: &[Self::Term]) -> Option<Point> {
                Some(Point(Self::public_sum_pass(terms)?))
            }

            fn pass(terms: &[Self::Term]) -> Option<Point> {
                Some(Point(Self::public_sum_pass(terms)?))
            }
        }
    };
}
pub(super) use nist_sum_pass;
