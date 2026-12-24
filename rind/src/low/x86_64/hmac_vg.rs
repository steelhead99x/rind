// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! HMAC-SHA-384's and HMAC-SHA-512's key setup on pyca/verified-garbage's
//! AVX-512 routines (`super::vg`), which hash both pads' blocks together.
//! VG's dispatcher picks them only with AVX-512 FP16, Intel's cores from
//! Sapphire Rapids on, and so does rind.

use core::ptr;

use super::cpu::HaveFp16ForVgHmac;
use super::vg::vg_hmac_sha384_init_avx512::vg_hmac_sha384_init_avx512;
use super::vg::vg_hmac_sha512_init_avx512::vg_hmac_sha512_init_avx512;

/// VG's 192-byte streaming state of SHA-384 and SHA-512, in 64-byte rows: the
/// hash value, as eight little-endian words, then a buffer for a partial
/// block.
type State = [[u64; 8]; 3];
const _: () = assert!(size_of::<State>() == 192);

/// HMAC-SHA-384's keyed states, `K₀ ⊕ ipad` then `K₀ ⊕ opad`, each after its
/// one block, for a key of any length; `None` where the CPU lacks what VG's
/// routine runs.
pub(crate) fn sha384(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    let (mut inner, mut outer) = ([[0; 8]; 3], [[0; 8]; 3]);
    init384(proof, &mut inner, &mut outer, key);
    Some((inner[0], outer[0]))
}

/// As [`sha384`], for HMAC-SHA-512.
pub(crate) fn sha512(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    let (mut inner, mut outer) = ([[0; 8]; 3], [[0; 8]; 3]);
    init512(proof, &mut inner, &mut outer, key);
    Some((inner[0], outer[0]))
}

// The two raw calls, the only lines here `admin/prove` does not translate.
// `admin/vg-bridges` checks their arguments against the call it binds.

#[inline(always)]
fn init384(_: HaveFp16ForVgHmac, inner: &mut State, outer: &mut State, key: &[u8]) {
    // SAFETY: `inner` and `outer` are 192 readable and writable bytes and
    // `key` `key.len()` readable ones. They are distinct Rust objects, so
    // none overlaps another, the stack, or the end of the address space. The
    // token proves the CPU has the routine's features.
    unsafe {
        vg_hmac_sha384_init_avx512(
            ptr::from_mut(inner).cast(),
            ptr::from_mut(outer).cast(),
            key.as_ptr(),
            key.len(),
        );
    }
}

#[inline(always)]
fn init512(_: HaveFp16ForVgHmac, inner: &mut State, outer: &mut State, key: &[u8]) {
    // SAFETY: as in `init384`, whose routine takes the same arguments and
    // features.
    unsafe {
        vg_hmac_sha512_init_avx512(
            ptr::from_mut(inner).cast(),
            ptr::from_mut(outer).cast(),
            key.as_ptr(),
            key.len(),
        );
    }
}
