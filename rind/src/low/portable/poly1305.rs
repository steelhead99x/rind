// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The portable backend's Poly1305: rind's 26-bit limbs in
//! `generic::poly1305_32` on 32-bit or multiplier-free targets, where each limb product is one
//! 32x32->64-bit multiply, or four 16-bit halves where build.rs sets
//! `rind_mul16`, and rind's 64-bit limbs in `generic::poly1305` on
//! 64-bit ones, as x86_64 runs without SSE4.1. Neither counts its input, so
//! neither limits the AEADs' message length.
//!
//! HACL*'s verified streaming `Hacl_MAC_Poly1305`, rind's copy in
//! `mac_poly1305`, is here for armv7 without NEON and for tests. It too uses
//! 26-bit limbs, but keeps them in `u64`s, so a 32-bit core without NEON
//! spends most of its time in 64-bit multiplies and adds, and it takes at
//! most `u32::MAX` bytes.

#[cfg(any(rind_backend = "arm", test))]
use libcrux_hacl_rs::streaming_types::error_code;
#[cfg(any(rind_backend = "arm", test))]
use super::mac_poly1305::{self, state_t};

#[cfg(all(
    rind_backend = "portable",
    target_pointer_width = "64",
    not(any(rind_limb = "32", rind_mul16))
))]
pub(crate) use crate::low::generic::poly1305::Poly1305;
#[cfg(all(
    rind_backend = "portable",
    any(target_pointer_width = "32", rind_limb = "32", rind_mul16)
))]
pub(crate) use crate::low::generic::poly1305_32::Poly1305;

#[cfg(any(rind_backend = "arm", test))]
pub(crate) struct Hacl([state_t; 1]);

#[cfg(any(rind_backend = "arm", test))]
impl Hacl {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        let mut state = [state_t {
            block_state: [0; 25],
            buf: [0; 16],
            total_len: 0,
            p_key: [0; 32],
        }];
        mac_poly1305::reset(&mut state, key);
        Self(state)
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        // HACL refuses more than `u32::MAX` bytes in total, which the AEADs
        // cannot reach in a 32-bit address space: their AAD and message are
        // disjoint slices in the same address space as this state, plus at
        // most 46 bytes of padding and lengths.
        let len = u32::try_from(bytes.len()).expect("Poly1305 input fits 32 bits");
        let result = mac_poly1305::update(&mut self.0, bytes, len);
        assert!(
            matches!(result, error_code::Success),
            "Poly1305 input fits 32 bits"
        );
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        let mut tag = [0u8; 16];
        mac_poly1305::digest(&self.0, &mut tag);
        tag
    }
}

#[cfg(any(rind_backend = "arm", test))]
impl Drop for Hacl {
    fn drop(&mut self) {
        // `p_key` is the one-time key, and `block_state` and `buf` derive from
        // it and the message: one wipe of the whole value, as the 64-bit
        // `generic::poly1305` does.
        crate::low::zeroise_value(self);
    }
}

#[cfg(any(rind_backend = "arm", test))]
impl crate::low::Zeroable for Hacl {}

#[cfg(test)]
#[cfg(target_pointer_width = "64")]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;

    // On a 64-bit host, compare HACL* with the Poly1305 this module
    // selected: 64-bit limbs, or the 26-bit limbs when `rind_limb = "32"`.
    // Every length up to 200 bytes, plus some longer, each fed whole and in
    // ragged pieces, and all-ones blocks and key, which push the accumulator
    // to its largest values before the final reduction. The key and message
    // are secret, so under `admin/ctgrind` this also checks both are
    // constant time in them.
    #[test]
    fn hacl_matches_generic() {
        let key: [u8; 32] = core::array::from_fn(|i| 0xa5 ^ (i as u8).wrapping_mul(29));
        let msg: Vec<u8> = (0..1100u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        for (mut key, mut msg) in [(key, msg), ([0xff; 32], vec![0xff; 1100])] {
            ct::secret_slice(&mut key);
            ct::secret_slice(&mut msg);
            for len in (0..=200).chain([255, 256, 257, 1023, 1024, 1025, 1100]) {
                let msg = &msg[..len];
                let mut want = Poly1305::new(&key);
                want.add_bytes(msg);
                let want = ct::into_public(want.finish());

                for piece in [len.max(1), 1, 7, 16, 31, 33] {
                    let mut got = Hacl::new(&key);
                    for chunk in msg.chunks(piece) {
                        got.add_bytes(chunk);
                    }
                    assert_eq!(
                        ct::into_public(got.finish()),
                        want,
                        "{len} bytes in pieces of {piece}"
                    );
                }
            }
        }
    }
}
