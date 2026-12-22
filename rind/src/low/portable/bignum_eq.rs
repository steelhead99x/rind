// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Constant-time equality of two little-endian bignums, of any widths.
///
/// Always inlined, so a caller widening the bool to a word, as a secret
/// verdict must stay, does so before PowerPC keeps it in a condition
/// register bit, which without `isel` it makes a value with a branch.
#[inline(always)]
pub(crate) fn bignum_eq(x: &[u64], y: &[u64]) -> bool {
    let mut diff = 0u64;
    for i in 0..x.len().max(y.len()) {
        diff |= x.get(i).copied().unwrap_or(0) ^ y.get(i).copied().unwrap_or(0);
    }
    crate::low::ct::flag(crate::low::ct::is_zero(diff))
}
