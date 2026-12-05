// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::mem::MaybeUninit;

use super::aes::{AesKey, HwKey};
use super::aes_nohw::NohwKey;
use super::cpu::HaveVaesForVgAes;
use super::vg::vg_aes_ctr_vaes::vg_aes_ctr_vaes;
use super::vpaes_x86_64::VpaesKey;
use crate::low::generic::ctr::{self, Ctr32};

/// XORs AES-CTR keystream into `inout`.
///
/// The counter blocks are `nonce` followed by the big-endian `counter`,
/// `counter + 1`, and so on, wrapping within 32 bits.
pub(crate) fn apply(key: &AesKey, nonce: &[u8; 12], counter: u32, inout: &mut [u8]) {
    match key {
        AesKey::Hw(key) => ctr::blocks(key, nonce, counter, inout),
        AesKey::Vpaes(key) => ctr::blocks(key, nonce, counter, inout),
        AesKey::Nohw(key) => ctr::blocks(key, nonce, counter, inout),
    }
}

impl Ctr32 for HwKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        hw_ctr32(self, ivec, blocks)
    }
}

impl Ctr32 for VpaesKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        Self::ctr32(self, ivec, blocks)
    }
}

impl Ctr32 for NohwKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        Self::ctr32(self, ivec, blocks)
    }
}

/// XORs counter-mode keystream into whole blocks: with pyca/verified-garbage's
/// VAES routine where [`vg_token`] gives its token, and otherwise with aws-lc's
/// AES-NI routine, the fastest with or without AVX.
///
/// The counter blocks are `ivec`, then `ivec` with its last four bytes, a
/// big-endian counter, incremented with 32-bit wrapping.
fn hw_ctr32(key: &HwKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    match vg_token(ivec, inout.len()) {
        Some(token) => vg_ctr32(key, ivec, inout, token),
        None => aws_lc_ctr32(key, ivec, inout),
    }
}

/// The token for VG's VAES routine, if the CPU has VAES and the routine takes
/// a run of `blocks` from `ivec`: at least `VG_FROM` blocks, none past the
/// 32-bit counter's wrap. VG's routine increments the whole block, carrying
/// into the nonce where the counter wraps, so a run that wraps takes aws-lc's:
/// `mid::aes` splits its messages there, so only a direct caller's run at the
/// wrap does.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    reason = "the counter is the block's low 32 bits, below 2^32"
)]
fn vg_token(ivec: &[u8; 16], blocks: usize) -> Option<HaveVaesForVgAes> {
    let counter = u128::from_be_bytes(*ivec) as u32;
    if blocks >= VG_FROM && blocks as u64 <= (1u64 << 32) - u64::from(counter) {
        HaveVaesForVgAes::check()
    } else {
        None
    }
}

/// The fewest blocks VG's VAES routine takes: one pass of its 16-block
/// loop. Shorter runs take its tail code alone, which measured 5% to 40%
/// slower than aws-lc's on Sapphire Rapids; at 16 blocks VG measured level
/// with it to 1.3 times as fast, and from 32 blocks 1.4 to 2.2 times.
const VG_FROM: usize = 16;

/// [`hw_ctr32`] with VG's `vg_aes_ctr_vaes`, on 256-bit VAES vectors, for a
/// run of blocks whose 32-bit counter does not wrap.
fn vg_ctr32(key: &HwKey, ivec: &[u8; 16], blocks: &mut [[u8; 16]], _: HaveVaesForVgAes) {
    let (schedule, rounds) = key.vg_schedule();
    // The routine leaves the next counter block here, which the caller
    // computes itself.
    let mut ctr = *ivec;
    let mut scratch = MaybeUninit::<[u64; 272]>::uninit();
    // SAFETY: `schedule` is 240 readable bytes holding the key schedule for
    // `rounds` rounds, 10, 12, or 14 (`vg_schedule`); `ctr`, `blocks`, and
    // `scratch` are distinct Rust objects of 16, `16 * blocks.len()`, and
    // 2176 bytes, none of which overlaps the stack below the return address
    // or wraps the address space, as no object does. The token proves the
    // CPU has AVX, SSSE3, AES-NI, AVX2, and VAES.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_ctr_vaes(
            schedule,
            rounds,
            &mut ctr,
            blocks.as_mut_ptr(),
            blocks.len(),
            scratch.as_mut_ptr(),
        ))
    };
}

/// [`hw_ctr32`] with aws-lc's `aes_hw_ctr32_encrypt_blocks`.
fn aws_lc_ctr32(key: &HwKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: `inout` is `inout.len()` readable and writable blocks, which
    // aws-lc allows to alias, and `key` an `AES_KEY`. Only a `HaveAesHardware`
    // token builds `key`, proving the AES-NI and SSE4.1 the routine uses. It
    // returns at once for zero blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_hw_ctr32_encrypt_blocks(
            io,
            io,
            inout.len(),
            key.as_aes_key(),
            ivec,
        ))
    }
}

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
unsafe extern "sysv64" fn aes_hw_ctr32_encrypt_blocks(
    input: *const u8,
    output: *mut u8,
    blocks: usize,
    key: *const u8,
    ivec: *const [u8; 16],
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_ctr32_encrypt_blocks.linux.s"),
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_ctr32_encrypt_blocks.apple.s"),
        options(att_syntax),
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::x86_64::cpu::{HaveAesHardware, HaveSsse3};

    fn bytes(n: usize, seed: u32) -> Vec<u8> {
        (0..n as u32)
            .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect()
    }

    // Every other test sees only the path the CPU picks, so the paths are
    // compared here with vpaes: the dispatch, aws-lc's AES-NI routine, and
    // VG's VAES routine where the CPU has it, for each key size, across the
    // 32-bit counter's wrap, at lengths that take aws-lc's single-block
    // shortcut and each of its tails, and around each of VG's 2-, 8-, and
    // 16-block steps.
    #[test]
    fn paths_match() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            crate::test::skipped("needs HaveAesHardware and HaveSsse3");
            return;
        };
        let vaes = HaveVaesForVgAes::check();
        if vaes.is_none() {
            crate::test::skipped("VG's AES-CTR needs VAES");
        }
        let mut lens: Vec<usize> = (0..=40).collect();
        lens.extend([
            47, 48, 49, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1023, 1024, 1025,
        ]);
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let aes_key = AesKey::new(&key);
            let AesKey::Hw(hw) = &aes_key else {
                unreachable!("the CPU has AES-NI")
            };
            let vpaes = VpaesKey::new(&key, ssse3);
            let nonce: [u8; 12] = bytes(12, seed).try_into().unwrap();
            for counter in [0, 1, u32::MAX - 16, u32::MAX - 3, u32::MAX] {
                for &blocks in &lens {
                    for tail in [0, 1, 15] {
                        let len = 16 * blocks + tail;
                        let what = format!("{key_len}-byte key, counter {counter}, {len} bytes");
                        let mut want = bytes(len, counter);
                        ctr::blocks(&vpaes, &nonce, counter, &mut want);

                        let mut got = bytes(len, counter);
                        ctr::blocks(hw, &nonce, counter, &mut got);
                        assert_eq!(got, want, "{what}");
                    }

                    let what = format!("{key_len}-byte key, counter {counter}, {blocks} blocks");
                    let msg: Vec<[u8; 16]> = bytes(16 * blocks, counter).as_chunks().0.to_vec();
                    let mut want = msg.clone();
                    vpaes.ctr32(&ivec(&nonce, counter), &mut want);

                    let mut got = msg.clone();
                    aws_lc_ctr32(hw, &ivec(&nonce, counter), &mut got);
                    assert_eq!(got, want, "{what}, aws-lc");

                    // VG's routine takes only runs that do not wrap.
                    let fits = blocks as u64 <= (1 << 32) - u64::from(counter);
                    if let (Some(token), true) = (vaes, fits) {
                        let mut got = msg.clone();
                        vg_ctr32(hw, &ivec(&nonce, counter), &mut got, token);
                        assert_eq!(got, want, "{what}, VG");
                    }
                }
            }
        }
    }

    fn ivec(nonce: &[u8; 12], counter: u32) -> [u8; 16] {
        let mut ivec = [0u8; 16];
        ivec[..12].copy_from_slice(nonce);
        ivec[12..].copy_from_slice(&counter.to_be_bytes());
        ivec
    }

    // VG's VAES routine, which valgrind cannot run, with a secret key and
    // message, for `admin/ct-sde` under Alder Lake, which has VAES without
    // AVX-512: its 16-block loop and every tail. The counter block is public
    // here, as `mid::aes` passes it, and VG's contract lets the time depend
    // on its last four bytes.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_ctr_vaes_avx2() {
        use crate::low::x86_64::ct_sde;
        let token = HaveVaesForVgAes::check().expect("VAES");
        let mut seed = ct_sde::seed();
        let mut next = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 56) as u8
        };
        for key_len in [16, 24, 32] {
            let key: Vec<u8> = (0..key_len).map(|_| next()).collect();
            let key = AesKey::new(&key);
            let AesKey::Hw(hw) = &key else {
                panic!("the CPU has AES-NI")
            };
            let mut msg: Vec<[u8; 16]> = (0..16 + 15)
                .map(|_| core::array::from_fn(|_| next()))
                .collect();
            let ivec = ivec(&[7; 12], 5);
            ct_sde::traced(|| vg_ctr32(hw, &ivec, &mut msg, token));
        }
    }
}
