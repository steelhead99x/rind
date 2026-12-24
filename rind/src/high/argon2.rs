// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2id, standardized in [RFC 9106](https://datatracker.ietf.org/doc/html/rfc9106).

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt;

use crate::Error;
use crate::low::{Entry, ct, ct_equal, zeroable, zeroise, zeroise_value};
use crate::mid::argon2::{Cost, argon2id};

// The shortest stored key `Secret::verify` takes: a shorter one is easier to
// match by chance.
const MIN_STORED_LEN: usize = 16;

/// Memory, passes, and lanes to validate with [`Params::new`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Memory to use, in KiB.
    pub memory_kib: u32,
    /// Number of passes over the memory.
    pub passes: u32,
    /// Number of lanes into which the memory is divided.
    pub lanes: u32,
}

/// How much memory and time Argon2id spends: RFC 9106's `m`, `t`, and `p`.
///
/// Derive and verify take these from the caller, never from the value they
/// check, so only the caller sets what a call costs: about `memory_kib`
/// KiB, held for the call, and `passes` times that much hashing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    memory_kib: u32,
    passes: u32,
    lanes: u32,
}

impl Params {
    /// RFC 9106's first recommendation: 2 GiB, one pass, and four lanes.
    pub const FIRST_RECOMMENDED: Self = Self {
        memory_kib: 1 << 21,
        passes: 1,
        lanes: 4,
    };

    /// RFC 9106's second recommendation, for when 2 GiB is too much: 64 MiB,
    /// three passes, and four lanes.
    pub const SECOND_RECOMMENDED: Self = Self {
        memory_kib: 1 << 16,
        passes: 3,
        lanes: 4,
    };

    /// Validates `config`: `memory_kib` KiB of memory, `passes` passes over
    /// it, and `lanes` lanes.
    ///
    /// Fails with [`Error::Unsupported`] below RFC 9106's minimums: one pass,
    /// one lane, and 8 KiB per lane, or with 2^24 lanes or more. The memory
    /// is used in whole multiples of 4 KiB per lane, rounding down.
    ///
    /// The named costs below reproduce [`Self::SECOND_RECOMMENDED`].
    ///
    /// ```
    /// use rind::argon2::{Config, Params};
    ///
    /// let params = Params::new(Config {
    ///     memory_kib: 64 * 1024,
    ///     passes: 3,
    ///     lanes: 4,
    /// })
    /// .unwrap();
    /// assert_eq!(params, Params::SECOND_RECOMMENDED);
    /// ```
    pub const fn new(config: Config) -> Result<Self, Error> {
        let Config {
            memory_kib,
            passes,
            lanes,
        } = config;
        if passes == 0 || lanes == 0 || lanes >= 1 << 24 || (memory_kib as u64) < 8 * lanes as u64 {
            return Err(Error::Unsupported);
        }
        Ok(Self {
            memory_kib,
            passes,
            lanes,
        })
    }

    pub(super) const fn cost(self) -> Cost {
        Cost {
            memory_kib: self.memory_kib,
            passes: self.passes,
            lanes: self.lanes,
        }
    }
}

/// A password, kept for every salt and cost it derives with; wiped on drop.
pub struct Secret(
    /// A copy of the password, `None` only once wiped.
    Option<Box<[u8]>>,
);

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Secret").finish_non_exhaustive()
    }
}

impl Secret {
    /// Keeps a copy of `password`, which may be any length below 2^32 bytes.
    pub fn new(password: &[u8]) -> Self {
        Self(Some(password.into()))
    }

    fn password(&self) -> &[u8] {
        self.0.as_deref().unwrap_or_default()
    }

    /// Fills `out` with the key Argon2id derives from the password and
    /// `salt` at the cost `params` sets.
    ///
    /// Give each password its own `salt`, such as 16 random bytes stored with
    /// the key, so an attacker's guesses at one cannot be reused on another.
    /// The lanes are filled on the calling thread, with no other threads.
    ///
    /// Fails with [`Error::WrongLength`] if `out` is shorter than the 4 bytes
    /// RFC 9106 allows, `salt` is shorter than 8 bytes, or `out`, the
    /// password, or `salt` is 2^32 bytes or longer, and with
    /// [`Error::OutOfMemory`] if the memory `params` asks for cannot be
    /// allocated. `out` is unchanged on failure. Use at least 16 bytes for
    /// stored password hashes checked by [`Secret::verify`].
    pub fn derive(&self, params: Params, salt: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        self.check_lengths(salt, out.len())?;
        // Argon2id fails only allocating its memory, before it writes `out`.
        argon2id(params.cost(), self.password(), salt, &[], &[], out)
    }

    /// Checks in constant time that `previously_derived` is what
    /// [`Secret::derive`] makes for `params` and `salt`.
    ///
    /// The key derived is as long as `previously_derived`. Fails with
    /// [`Error::WrongLength`] if that is shorter than 16 bytes, with
    /// [`Error::BadSignature`] if the keys differ, and otherwise as
    /// [`Secret::derive`] does. A shorter stored value is refused because it
    /// is easier to match.
    pub fn verify(
        &self,
        params: Params,
        salt: &[u8],
        previously_derived: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        if previously_derived.len() < MIN_STORED_LEN {
            return Err(Error::WrongLength);
        }
        self.check_lengths(salt, previously_derived.len())?;
        // On the heap, since the key may be far larger than a thread's stack.
        let mut key = Vec::new();
        if key.try_reserve_exact(previously_derived.len()).is_err() {
            return Err(Error::OutOfMemory);
        }
        key.resize(previously_derived.len(), 0);
        let result = match argon2id(params.cost(), self.password(), salt, &[], &[], &mut key) {
            Ok(()) => Ok(ct::into_public(ct_equal(&key, previously_derived))),
            Err(err) => Err(err),
        };
        // Heap scratch as good as a key derived from the password.
        zeroise(&mut key);
        match result? {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }

    // RFC 9106 encodes each length in 32 bits, and allows tags of 4 bytes or
    // more; its reference refuses salts shorter than 8 bytes.
    fn check_lengths(&self, salt: &[u8], out_len: usize) -> Result<(), Error> {
        match self.password().len() <= u32::MAX as usize
            && salt.len() <= u32::MAX as usize
            && out_len <= u32::MAX as usize
            && salt.len() >= 8
            && out_len >= 4
        {
            true => Ok(()),
            false => Err(Error::WrongLength),
        }
    }
}

impl Drop for Secret {
    fn drop(&mut self) {
        if let Some(mut password) = self.0.take() {
            zeroise(&mut password);
        }
        zeroise_value(self);
    }
}

// SAFETY: `None` once wiped.
zeroable!(unsafe impl Zeroable for Secret);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
