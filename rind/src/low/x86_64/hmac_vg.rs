// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! HMAC-SHA-384's and HMAC-SHA-512's key setup on pyca/verified-garbage's
//! AVX-512 routines (`super::vg`), which hash both pads' blocks together.
//! VG's dispatcher picks them only with AVX-512 FP16, Intel's cores from
//! Sapphire Rapids on, and so does rind.

use super::cpu::HaveFp16ForVgHmac;
use super::vg::vg_hmac_sha384_init_avx512::vg_hmac_sha384_init_avx512;
use super::vg::vg_hmac_sha512_init_avx512::vg_hmac_sha512_init_avx512;

/// VG's streaming state of SHA-384 and SHA-512: the hash value, as eight
/// little-endian words, then a buffer for a partial block.
type State = [u8; 192];

/// A routine's signature: the two states to key, then the key and its length.
type Init = unsafe extern "sysv64" fn(*mut State, *mut State, *const u8, usize);

/// HMAC-SHA-384's keyed states, `K₀ ⊕ ipad` then `K₀ ⊕ opad`, each after its
/// one block, for a key of any length; `None` where the CPU lacks what VG's
/// routine runs.
pub(crate) fn sha384(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    Some(run(proof, vg_hmac_sha384_init_avx512, key))
}

/// As [`sha384`], for HMAC-SHA-512.
pub(crate) fn sha512(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    Some(run(proof, vg_hmac_sha512_init_avx512, key))
}

fn run(_: HaveFp16ForVgHmac, init: Init, key: &[u8]) -> ([u64; 8], [u64; 8]) {
    let (mut inner, mut outer) = ([0u8; 192], [0u8; 192]);
    // SAFETY: `inner`, `outer`, and `key` are distinct Rust objects, valid
    // for the sizes given, so none overlaps another, the stack, or the end of
    // the address space. The token proves the CPU has the features of both
    // routines, which have the same ones.
    unsafe { init(&mut inner, &mut outer, key.as_ptr(), key.len()) };
    (hash_value(&inner), hash_value(&outer))
}

/// The hash value of a streaming state: its first 64 bytes.
fn hash_value(state: &State) -> [u64; 8] {
    let mut h = [0u64; 8];
    let (words, _) = state.as_chunks::<8>();
    for (word, bytes) in h.iter_mut().zip(words) {
        *word = u64::from_le_bytes(*bytes);
    }
    h
}
