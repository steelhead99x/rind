// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The ChaCha20 keystream, using aws-lc's `chacha-armv4` routines: NEON from
//! 192 bytes where the CPU has it, as aws-lc chooses, and the integer
//! routine otherwise.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`.
//! `proofs/hol-light/armv7/chacha_armv4.ml` proves, on s2n-bignum's AArch32
//! model, that the integer routine, called in place on a nonempty buffer as
//! `chacha20_ctr32` calls it, computes RFC 8439's encryption. The NEON
//! routine is not yet formally verified: its correctness rests on its use and
//! testing in OpenSSL, BoringSSL, and aws-lc, and on rind's tests of it
//! against RFC 8439, Wycheproof, aws-lc-rs, and the integer routine.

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
/// and nonce. The integer routine's proof shows each block's counter is the
/// initial counter plus the block's index, modulo 2^32, as the proof's spec
/// computes it; RFC 8439 defines no wrap, and no proof covers the NEON
/// routine. Callers rule wrapping out with `mid::chacha20::check_counter`.
pub(super) fn chacha20_ctr32(state: &[u32; 16], buffer: &mut [u8], neon: Option<HaveNeon>) {
    let len = buffer.len();
    // Both routines require at least one byte.
    if len == 0 {
        return;
    }
    let ptr = buffer.as_mut_ptr();
    let key = state[4..12].as_ptr();
    let counter_nonce = state[12..].as_ptr();
    match neon {
        // SAFETY: `buffer` is `len` readable and writable bytes, which the
        // routine allows to alias exactly, and `key` and `counter_nonce` are
        // 8 and 4 aligned words. The token proves NEON.
        Some(_) if len >= NEON_MIN_LEN => unsafe {
            asm_call!(unsafe extern "C" ChaCha20_ctr32_neon(ptr, ptr, len, key, counter_nonce))
        },
        // SAFETY: as above; this routine needs only ARMv7.
        _ => unsafe {
            asm_call!(unsafe extern "C" ChaCha20_ctr32_nohw(ptr, ptr, len, key, counter_nonce))
        },
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;

    // Every other test sees only the routine the length picks, so NEON is
    // checked against the integer routine here: around its block and
    // three-block boundaries, and on to the last block before the counter
    // wraps. The key and input are secret, so under `admin/ctgrind` this also
    // checks both routines are constant time in them.
    #[test]
    fn neon_matches_nohw() {
        if HaveNeon::check().is_none() {
            crate::test::skipped("needs HaveNeon");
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
