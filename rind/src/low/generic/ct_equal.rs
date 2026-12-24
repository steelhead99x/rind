// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::low::{Entry, ct, ct_compare_16, ct_compare_bytes};

/// Whether `a` and `b` are equal, revealed: for a caller that accepts or
/// rejects on the result. A caller that must keep it secret, as ML-KEM's
/// implicit rejection must, takes [`ct_equal_word`].
#[inline]
pub(crate) fn ct_equal(a: &[u8], b: &[u8]) -> bool {
    ct::into_public(ct_equal_word(a, b)) == 1
}

/// 1 if `a` and `b` are equal, else 0, kept secret. It is a word, not a
/// bool: PowerPC keeps a bool in a condition register bit, and without
/// `isel` makes one a value with a branch.
#[inline]
pub(crate) fn ct_equal_word(a: &[u8], b: &[u8]) -> u64 {
    Entry::assert_held();
    // Every AEAD open checks a 16-byte tag, which compares as whole words
    // rather than through the byte loop. Borrowed rather than copied, the
    // words load from where they are, not from a copy just stored, however
    // LLVM splits the crate. Slices of unequal lengths, which are public,
    // differ.
    let diff: usize = if a.len() != b.len() {
        1
    } else {
        match (<&[u8; 16]>::try_from(a), <&[u8; 16]>::try_from(b)) {
            (Ok(a), Ok(b)) => ct_compare_16(a, b),
            _ => ct_compare_bytes(a, b).into(),
        }
    };
    ct::is_zero(diff as u64)
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // Every length up to 1 KiB, the 16-byte words included, differing in
    // each byte in turn, under inputs `admin/ctgrind` keeps secret.
    #[test]
    fn matches_eq() {
        equiv(&[], &[]);
        for n in 1..1024 {
            let a = vec![0u8; n];
            equiv(&a, &a.clone());
            for i in 0..n {
                let mut b = vec![0u8; n];
                b[i] = 1 << (i % 8);
                equiv(&a, &b);
            }
        }
        equiv(&[0; 16], &[0; 15]);
    }

    fn equiv(a: &[u8], b: &[u8]) {
        let want = a == b;
        let (mut a, mut b) = (a.to_vec(), b.to_vec());
        ct::secret_slice(&mut a);
        ct::secret_slice(&mut b);
        assert_eq!(u64::from(want), ct::into_public(ct_equal_word(&a, &b)));
        assert_eq!(want, ct_equal(&a, &b));
    }
}
