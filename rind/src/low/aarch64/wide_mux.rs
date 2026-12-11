// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Schedules s2n-bignum's elliptic-curve routines for this core's multiplier.
//!
//! The sibling modules without a `_narrow` suffix are s2n-bignum's `_alt`
//! schedules, written for cores that issue `umulh` widely. The `_narrow`
//! modules are the other schedules. Cortex-A76 retires a `umulh` once
//! every four cycles, and there the narrow X25519 is the one aws-lc runs.
//! Both are correct on every core. Linux selects narrow only for
//! Cortex-A72, Cortex-A76, and Neoverse N1; every other core, including
//! one this crate does not recognise, keeps `_alt`. `cpu::wide_multiplier`
//! is the choice.
//!
//! Each routine, the field product and square included, loads that cached
//! flag and calls its schedule directly. The scalar multiplications inline
//! their own field arithmetic after one such choice. A function pointer
//! would add an indirect call on every product the Rust field type makes.

#[inline]
pub(crate) fn p256_montjmixadd(p3: &mut [u64; 12], p1: &[u64; 12], p2: &[u64; 8]) {
    if super::cpu::wide_multiplier() {
        super::p256_montjmixadd::p256_montjmixadd(p3, p1, p2)
    } else {
        super::p256_montjmixadd_narrow::p256_montjmixadd(p3, p1, p2)
    }
}

#[inline]
pub(crate) fn p256_scalarmul(res: &mut [u64; 8], scalar: &[u64; 4], point: &[u64; 8]) {
    if super::cpu::wide_multiplier() {
        super::p256_scalarmul::p256_scalarmul(res, scalar, point)
    } else {
        super::p256_scalarmul_narrow::p256_scalarmul(res, scalar, point)
    }
}

#[inline]
pub(crate) fn p256_scalarmulbase(res: &mut [u64; 8], scalar: &[u64; 4], table: &[[u64; 256]; 43]) {
    if super::cpu::wide_multiplier() {
        super::p256_scalarmulbase::p256_scalarmulbase(res, scalar, table)
    } else {
        super::p256_scalarmulbase_narrow::p256_scalarmulbase(res, scalar, table)
    }
}
