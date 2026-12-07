// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Where pyca/verified-garbage's HMAC key setup does not run: no routine, so
//! HMAC keys through the hash's own compression.

/// HMAC-SHA-384's keyed states, `K₀ ⊕ ipad` then `K₀ ⊕ opad`, each after its
/// one block.
pub(crate) fn sha384(_: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    None
}

/// As [`sha384`], for HMAC-SHA-512.
pub(crate) fn sha512(_: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    None
}
