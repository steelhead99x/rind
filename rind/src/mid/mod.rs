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
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
pub(super) mod half_size;
pub(super) mod hash_to_curve;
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

/// Terms per pass of a public sum. Each pass carries the last one's sum as a
/// term of scalar one, so a sum's scratch stays bounded whatever the batch,
/// for a doubling chain more per pass.
pub(crate) const SUM_PASS: usize = 128;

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

        /// The sum of each scalar times its point, or `None` at infinity, in
        /// passes of at most [`SUM_PASS`](crate::mid::SUM_PASS) terms.
        fn public_sum_passes(
            terms: impl Iterator<Item = ($affine, [u64; $words])>,
        ) -> Option<$affine> {
            let one: [u64; $words] = core::array::from_fn(|i| u64::from(i == 0));
            let mut terms = terms.peekable();
            let size = terms.size_hint().0.min(crate::mid::SUM_PASS);
            let mut pass = alloc::vec::Vec::with_capacity(size.saturating_add(1));
            let mut sum = None;
            loop {
                pass.clear();
                pass.extend(sum.map(|point| (point, one)));
                pass.extend(terms.by_ref().take(crate::mid::SUM_PASS));
                let total = Self::public_sum(&pass);
                sum = (!total.public_is_infinity()).then(|| total.as_affine());
                if terms.peek().is_none() {
                    return sum;
                }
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
