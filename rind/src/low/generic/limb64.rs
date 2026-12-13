// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The portable public-key arithmetic on 64-bit limbs, for 64-bit targets
//! and wasm32 with its `wide-arithmetic` feature, which form a 128-bit
//! product in one or two multiply instructions, for a quarter of
//! [`super::limb32`]'s products.
//!
//! Each module here is also `limb32`'s, over 32-bit limbs.

// fiat-crypto's field arithmetic on 64-bit words, with each select's mask
// behind a value barrier: see admin/import-fiat.
#[path = "fiat/p256_64.rs"]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
pub(crate) mod fiat_p256;
#[path = "fiat/p256_scalar_64.rs"]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p256_scalar;
#[path = "fiat/p384_64.rs"]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p384;
#[path = "fiat/p384_scalar_64.rs"]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p384_scalar;
#[path = "fiat/p521_64.rs"]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p521;

/// One limb.
type Limb = u64;
/// Twice a limb, which holds a product of two and two more limbs.
type Wide = u128;
/// A limb, signed, as `safegcd` takes its values.
type Signed = i64;
/// Twice a signed limb.
type SignedWide = i128;

/// `x`'s limbs, which are its words, so `_buf` goes unused.
fn limbs<'a, const N: usize>(x: &'a [u64], _buf: &'a mut [Limb; N]) -> &'a [Limb] {
    x
}

/// Copies `x`'s limbs into the words of `z`, as far as both go.
fn join(x: &[Limb], z: &mut [u64]) {
    let n = x.len().min(z.len());
    #[expect(clippy::indexing_slicing, reason = "n is the shorter of both lengths")]
    z[..n].copy_from_slice(&x[..n]);
}

#[path = "mont.rs"]
#[allow(
    clippy::duplicate_mod,
    clippy::modulo_one,
    clippy::useless_conversion,
    trivial_numeric_casts,
    reason = "shared with `limb32`, whose limbs are narrower than a word"
)]
pub(crate) mod mont;
#[path = "p256.rs"]
#[allow(
    clippy::duplicate_mod,
    clippy::modulo_one,
    clippy::useless_conversion,
    trivial_numeric_casts,
    reason = "shared with `limb32`, whose limbs are narrower than a word"
)]
pub(crate) mod p256;
#[path = "p256_mul64.rs"]
mod p256_mul;
#[path = "p384.rs"]
#[allow(
    clippy::duplicate_mod,
    clippy::modulo_one,
    clippy::useless_conversion,
    trivial_numeric_casts,
    reason = "shared with `limb32`, whose limbs are narrower than a word"
)]
pub(crate) mod p384;
#[path = "p384_mul64.rs"]
mod p384_mul;
#[path = "p521.rs"]
#[allow(
    clippy::duplicate_mod,
    clippy::modulo_one,
    clippy::useless_conversion,
    trivial_numeric_casts,
    reason = "shared with `limb32`, whose limbs are narrower than a word"
)]
pub(crate) mod p521;
#[path = "safegcd.rs"]
#[allow(
    clippy::duplicate_mod,
    clippy::useless_conversion,
    trivial_numeric_casts,
    reason = "shared with `limb32`, whose limbs are narrower than a word"
)]
pub(crate) mod safegcd;
