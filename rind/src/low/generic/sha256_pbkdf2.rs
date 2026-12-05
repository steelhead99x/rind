// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Where no routine runs PBKDF2-HMAC-SHA256's rounds after the first: none,
//! so callers keep rind's loop over its HMAC.

use core::num::NonZeroU32;

/// A routine this CPU runs, which here is none.
#[derive(Clone, Copy)]
pub(crate) enum Sha256Pbkdf2 {}

impl Sha256Pbkdf2 {
    pub(crate) fn new() -> Option<Self> {
        None
    }

    pub(crate) fn rounds(
        self,
        _: &[u32; 8],
        _: &[u32; 8],
        _: &[u8; 32],
        _: NonZeroU32,
    ) -> [u8; 32] {
        match self {}
    }
}
