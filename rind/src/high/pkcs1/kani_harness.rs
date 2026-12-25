// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Kani's bounded proofs that PKCS#1's PSS verification and OAEP decoding
//! neither panic, overflow, nor index out of bounds on any encoded message up
//! to each harness's bound, as in `high/asn1/kani_harness.rs`.
//!
//! The hash is [`AnyHash`], which returns any value of a SHA-1-sized output
//! each time it is asked, so the padding's checks are explored for every
//! hash output rather than for SHA-1's: the hashes themselves, beyond what a
//! model checker explores, are no part of these proofs.

use super::{decode_oaep, verify_pss_sig};
use crate::high::digest::{Digest, Id};
use crate::high::hash::{Hash, HashBlock, HashContext, HashState, LegacySha1};
use crate::low::Entry;

/// The longest encoded message for PSS: the 22 bytes its length check needs
/// with a SHA-1-sized hash, a padding string, and a salt, and 2 more, so a
/// salt and a padding string both fit.
const PSS_EM: usize = 24;

/// PSS verification, over every encoded message up to [`PSS_EM`] bytes, with
/// `em_bits` as its callers derive `em_len` from it, every hash of the
/// message, and every salt length its callers ask for.
#[kani::proof]
#[kani::unwind(22)]
fn verify_pss_never_panics() {
    // Its comparison asserts that an `Entry` is held, as a public one is.
    let _entry = Entry::new_public();
    let mut em: [u8; PSS_EM] = kani::any();
    let em = kani::slice::any_slice_of_array_mut(&mut em);
    let em_bits: usize = kani::any();
    kani::assume(em_bits.div_ceil(8) == em.len());
    let m_hash: [u8; 20] = kani::any();
    // `PssSalt`'s lengths: the hash's, the longest that fits, or a `u16`.
    let s_len = kani::any::<Option<u16>>().map(usize::from);
    let _ = verify_pss_sig::<AnyHash>(em, em_bits, &m_hash, s_len);
}

/// The longest encoded message for OAEP: the 42 bytes, `2 * hLen + 2`, of the
/// shortest that decoding takes with a SHA-1-sized hash, and 6 more, so the
/// `0x01` may fall anywhere in a padding string and a message of up to 6.
const OAEP_K: usize = 48;

/// OAEP decoding, over every encoded message up to [`OAEP_K`] bytes, into an
/// output of up to 4 bytes, so a message too long for it is in range too.
///
/// It checks one length at a time, so each loop unrolls only as far as that
/// length takes it. Over one unknown length, MGF1's nested loops unroll to the
/// unwinding bound squared, which took 18 GB, more than CI's runners have.
#[kani::proof]
#[kani::unwind(50)]
fn decode_oaep_never_panics() {
    // Its comparison asserts that an `Entry` is held, as a public one is.
    let _entry = Entry::new_public();
    for k in 0..=OAEP_K {
        let mut em: [u8; OAEP_K] = kani::any();
        let mut out = [0u8; 4];
        let out = kani::slice::any_slice_of_array_mut(&mut out);
        let _ = decode_oaep::<AnyHash>(&mut em[..k], b"", out);
    }
}

/// A hash with SHA-1's output length whose every output is any value.
struct AnyHash;

impl Hash for AnyHash {
    type Context = AnyOutput;
    type State = AnyOutput;
    const ID: Id = Id::Sha1;

    fn initial() -> Self::State {
        AnyOutput
    }

    fn new() -> Self::Context {
        AnyOutput
    }

    fn zeroed_block() -> HashBlock {
        LegacySha1::zeroed_block()
    }
}

/// [`AnyHash`]'s context and chaining value, which ignore their input.
#[derive(Clone)]
struct AnyOutput;

impl HashContext for AnyOutput {
    fn update(&mut self, _: &[u8]) {}

    fn finish(&self) -> Digest {
        any_digest()
    }
}

impl HashState for AnyOutput {
    type Context = AnyOutput;

    fn update_blocks(&mut self, _: &[u8]) {}

    fn finish_with(&self, _: &[u8]) -> Digest {
        any_digest()
    }

    fn resume(&self) -> Self::Context {
        AnyOutput
    }
}

fn any_digest() -> Digest {
    Digest::new(AnyHash::ID, &kani::any::<[u8; 20]>())
}
