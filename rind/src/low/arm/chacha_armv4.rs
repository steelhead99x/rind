// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The ChaCha20 keystream, using aws-lc's `chacha-armv4` routines: NEON from
//! 192 bytes where the CPU has it, as aws-lc chooses, and the integer
//! routine otherwise.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`.
//! `proofs/hol-light/armv7/chacha_armv4.ml` proves, on s2n-bignum's AArch32
//! model, that both routines compute RFC 8439's encryption in place. The
//! integer theorem covers every nonempty buffer and the NEON theorem covers
//! buffers of at least 192 bytes. Both cover return to an A32 or T32 caller.
//! For both routines, branches and memory accesses from entry to return
//! depend only on the public addresses and length, including when the NEON
//! routine hands the remaining bytes to the integer loop.

use super::cpu::HaveNeon;

unsafe extern "C" {
    #[link_name = aws_lc_symbol!("ChaCha20_ctr32_nohw")]
    fn ChaCha20_ctr32_nohw(
        out: *mut u8,
        input: *const u8,
        len: usize,
        key: *const u32,
        counter_nonce: *const u32,
    );

    #[link_name = aws_lc_symbol!("ChaCha20_ctr32_neon")]
    fn ChaCha20_ctr32_neon(
        out: *mut u8,
        input: *const u8,
        len: usize,
        key: *const u32,
        counter_nonce: *const u32,
    );
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/chacha-armv4.s"),
    ".fpu vfpv3",
    ChaCha20_ctr32_nohw = sym ChaCha20_ctr32_nohw,
    ChaCha20_ctr32_neon = sym ChaCha20_ctr32_neon,
);

/// Below this length aws-lc runs the integer routine even with NEON, which
/// computes three blocks at a time plus one in integer registers.
const NEON_MIN_LEN: usize = 192;

/// XORs the keystream for `state` into `buffer`.
///
/// `state` is the ChaCha20 input block: the constants, key, block counter,
/// and nonce. Both proofs add the block index to the initial counter modulo
/// 2^32. Callers rule out wrapping with `mid::chacha20::check_counter` as
/// RFC 8439 requires.
pub(super) fn chacha20_ctr32(state: &[u32; 16], buffer: &mut [u8], neon: Option<HaveNeon>) {
    let len = buffer.len();
    // Both routines require at least one byte.
    if len == 0 {
        return;
    }
    match neon {
        // SAFETY: the buffer holds at least `NEON_MIN_LEN` bytes.
        Some(token) if len >= NEON_MIN_LEN => unsafe { cipher_neon(token, state, buffer) },
        // SAFETY: the buffer is nonempty.
        _ => unsafe { cipher_nohw(state, buffer) },
    }
}

/// Encrypts a nonempty buffer with the integer routine.
///
/// # Safety
/// `buffer` must be nonempty.
#[inline]
unsafe fn cipher_nohw(state: &[u32; 16], buffer: &mut [u8]) {
    let ptr = buffer.as_mut_ptr();
    // SAFETY: input and output alias exactly, the buffer is nonempty, and
    // the final twelve aligned words of the state hold the key and counter/nonce.
    unsafe {
        asm_call!(unsafe extern "C" ChaCha20_ctr32_nohw(
            ptr, ptr, buffer.len(), state[4..12].as_ptr(), state[12..].as_ptr(),
        ))
    }
}

/// Encrypts a buffer with the NEON routine.
///
/// # Safety
/// The CPU token must be valid and `buffer` must contain at least
/// `NEON_MIN_LEN` bytes.
#[inline]
unsafe fn cipher_neon(_: HaveNeon, state: &[u32; 16], buffer: &mut [u8]) {
    let ptr = buffer.as_mut_ptr();
    // SAFETY: as in cipher_nohw, and the token proves NEON.
    unsafe {
        asm_call!(unsafe extern "C" ChaCha20_ctr32_neon(
            ptr, ptr, buffer.len(), state[4..12].as_ptr(), state[12..].as_ptr(),
        ))
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::super::axiom_vectors::{calls, words};
    use super::*;
    use crate::low::ct;

    /// Runs `cipher` on `axiom`'s calls, whose states hold a nonzero key,
    /// counter, and nonce, each at its offset, and no ChaCha20 constants.
    fn matches_axiom_vectors(axiom: &str, cipher: impl Fn(&[u32; 16], &mut [u8])) {
        for [state, mut buffer, want] in calls(axiom) {
            let state: [u64; 8] = words(&state);
            let state = core::array::from_fn(|i| (state[i / 2] >> (32 * (i % 2))) as u32);
            cipher(&state, &mut buffer);
            assert_eq!(buffer, want, "{axiom}, {} bytes", want.len());
        }
    }

    #[test]
    fn nohw_matches_axiom_vectors() {
        // SAFETY: each buffer is nonempty.
        matches_axiom_vectors("chacha_nohw_spec_generated", |state, buffer| unsafe {
            cipher_nohw(state, buffer);
        });
    }

    #[test]
    fn neon_matches_axiom_vectors() {
        let Some(token) = HaveNeon::check() else {
            return;
        };
        matches_axiom_vectors("chacha_neon_spec_generated", |state, buffer| {
            assert!(buffer.len() >= NEON_MIN_LEN);
            // SAFETY: the buffer is long enough, and the token proves NEON.
            unsafe { cipher_neon(token, state, buffer) }
        });
    }

    // Every other test sees only the routine the length picks, so NEON is
    // checked against the integer routine here: around its block and
    // three-block boundaries, and on to the last block before the counter
    // wraps. The key and input are secret, so under `admin/ctgrind` this also
    // checks both routines are constant time in them.
    #[test]
    fn neon_matches_nohw() {
        if HaveNeon::check().is_none() {
            return;
        }
        let mut key: [u32; 8] = core::array::from_fn(|i| 0x0101_0101u32.wrapping_mul(i as u32 + 1));
        let mut input: Vec<u8> = (0..1100u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        ct::secret_slice(&mut key);
        ct::secret_slice(&mut input);
        for counter in [0, 1, u32::MAX - 16] {
            let counter_nonce = [counter, 0x4a00_0000, 0x0900_0000, 0x0700_0000];
            for len in (1..=320).chain([511, 512, 513, 1023, 1024, 1025, 1088]) {
                let mut want = input[..len].to_vec();
                let mut got = want.clone();
                // SAFETY: each buffer is `len` bytes, and the CPU has NEON.
                unsafe {
                    asm_call!(unsafe extern "C" ChaCha20_ctr32_nohw(
                        want.as_mut_ptr(),
                        want.as_ptr(),
                        len,
                        key.as_ptr(),
                        counter_nonce.as_ptr(),
                    ));
                    asm_call!(unsafe extern "C" ChaCha20_ctr32_neon(
                        got.as_mut_ptr(),
                        got.as_ptr(),
                        len,
                        key.as_ptr(),
                        counter_nonce.as_ptr(),
                    ));
                }
                ct::public_slice(&mut want);
                ct::public_slice(&mut got);
                assert_eq!(got, want, "counter {counter}, {len} bytes");
            }
        }
    }
}
