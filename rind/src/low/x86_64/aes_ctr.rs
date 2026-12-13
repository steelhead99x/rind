// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{AesKey, HwKey};
use super::aes_nohw::NohwKey;
use super::cpu::HaveVaesForVgAesCtr;
use super::curve25519_ifma::Scratch;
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

/// The fewest blocks VG's VAES routine takes: below them aws-lc's AES-NI
/// routine, with less to set up, is faster. On Arrow Lake, AES-128 over two
/// blocks took 7.7 ns by aws-lc's and 10.8 ns by VG's, and over four 15.5 ns
/// and 12.5 ns.
const VG_MIN_BLOCKS: usize = 4;

impl Ctr32 for HwKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        if blocks.len() >= VG_MIN_BLOCKS
            && let Some(token) = HaveVaesForVgAesCtr::check()
        {
            return vg_ctr32(self, token, ivec, blocks);
        }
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

/// XORs counter-mode keystream into whole blocks with aws-lc's AES-NI
/// routine, the fastest without VAES or for fewer than [`VG_MIN_BLOCKS`].
///
/// The counter blocks are `ivec`, then `ivec` with its last four bytes, a
/// big-endian counter, incremented with 32-bit wrapping.
fn hw_ctr32(key: &HwKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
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

/// XORs counter-mode keystream into whole blocks with pyca/verified-garbage's
/// VAES routine on 256-bit vectors, as `hw_ctr32` does.
///
/// VG's routine increments all 128 bits of the counter block, so this calls
/// it on each run of blocks up to where the 32-bit counter wraps, starting
/// the next run at `ivec`'s first 12 bytes again. The counter is public, as
/// VG's constant-time theorem and aws-lc's routine, which splits there too,
/// let it be.
fn vg_ctr32(key: &HwKey, token: HaveVaesForVgAesCtr, ivec: &[u8; 16], mut inout: &mut [[u8; 16]]) {
    let ivec = u128::from_be_bytes(*ivec);
    let nonce = ivec & !u128::from(u32::MAX);
    let mut counter = ivec as u32;
    while !inout.is_empty() {
        let len = vg_run_len(counter, inout.len());
        let (run, rest) = inout.split_at_mut(len);
        let ctr = (nonce | u128::from(counter)).to_be_bytes();
        vg_ctr128(key, token, ctr, run);
        counter = counter.wrapping_add(len as u32);
        inout = rest;
    }
}

/// Number of blocks in the next run, up to the 32-bit wrap.
#[inline(always)]
fn vg_run_len(counter: u32, blocks: usize) -> usize {
    // 2^32 - counter blocks, which cannot wrap a u64.
    let to_wrap = usize::try_from(u64::from(!counter).wrapping_add(1)).unwrap_or(usize::MAX);
    blocks.min(to_wrap)
}

/// XORs one run of whole blocks with VG's 128-bit counter.
#[inline(always)]
fn vg_ctr128(key: &HwKey, _: HaveVaesForVgAesCtr, mut ctr: [u8; 16], run: &mut [[u8; 16]]) {
    let (schedule, rounds) = key.vg_schedule();
    let mut scratch = Scratch::<272>::new();
    // SAFETY: `schedule` is 240 readable bytes holding the FIPS 197 key
    // schedule for `rounds` rounds, 10, 12, or 14 (`HwKey::vg_schedule`);
    // `ctr`, `run`, and `scratch` are distinct Rust objects of 16 bytes,
    // `run.len()` blocks, and 2176 bytes, none of which overlaps another,
    // `schedule`, or the stack below the return address. The token
    // proves the CPU has AVX, SSSE3, AES-NI, AVX2, and VAES.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_ctr_vaes(
            schedule,
            rounds,
            &mut ctr,
            run.as_mut_ptr(),
            run.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_aes_ctr")
)]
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

    /// aws-lc's AES-NI routine, whichever the CPU would pick.
    struct AwsLc<'a>(&'a HwKey);

    impl Ctr32 for AwsLc<'_> {
        fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
            hw_ctr32(self.0, ivec, blocks)
        }
    }

    /// VG's VAES routine.
    struct Vg<'a>(&'a HwKey, HaveVaesForVgAesCtr);

    impl Ctr32 for Vg<'_> {
        fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
            vg_ctr32(self.0, self.1, ivec, blocks)
        }
    }

    // Every other test sees only the path the CPU picks, so the three are
    // compared here: aws-lc's AES-NI routine, VG's VAES routine where the CPU
    // has VAES, and vpaes, for each key size, across the 32-bit counter's
    // wrap, including a run that ends at it, at lengths that take aws-lc's
    // single-block shortcut, each of its tails, and VG's loop and tails.
    #[test]
    fn paths_match() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            crate::test::skipped("needs HaveAesHardware and HaveSsse3");
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let aes_key = AesKey::new(&key);
            let AesKey::Hw(hw) = &aes_key else {
                unreachable!("the CPU has AES-NI")
            };
            let vpaes = VpaesKey::new(&key, ssse3);
            let nonce: [u8; 12] = bytes(12, seed).try_into().unwrap();
            for counter in [0, 1, u32::MAX - 15, u32::MAX - 3, u32::MAX] {
                for len in [
                    1, 15, 16, 17, 32, 48, 64, 80, 96, 112, 127, 128, 129, 255, 256, 257, 300, 511,
                    512, 513, 1000, 4113,
                ] {
                    let what = format!("{key_len}-byte key, counter {counter}, {len} bytes");
                    let mut want = bytes(len, counter);
                    ctr::blocks(&vpaes, &nonce, counter, &mut want);

                    let mut got = bytes(len, counter);
                    ctr::blocks(&AwsLc(hw), &nonce, counter, &mut got);
                    assert_eq!(got, want, "aws-lc, {what}");

                    if let Some(token) = HaveVaesForVgAesCtr::check() {
                        let mut got = bytes(len, counter);
                        ctr::blocks(&Vg(hw, token), &nonce, counter, &mut got);
                        assert_eq!(got, want, "VG, {what}");
                    }
                }
            }
        }
    }

    // VG's VAES routine, for each key size, on a secret key, nonce, and
    // data, from a public counter: its sixteen-block loop and the tails
    // after it.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_ctr_vaes_avx2() {
        use crate::low::x86_64::adx_mux::tests::Rng;
        use crate::low::x86_64::ct_sde;
        let mut rng = Rng(ct_sde::seed());
        let token = HaveVaesForVgAesCtr::check().expect("VAES");
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| rng.next() as u8).collect() };
        for key_len in [16, 24, 32] {
            let key = bytes(key_len);
            let key = ct_sde::traced(|| AesKey::new(&key));
            let AesKey::Hw(key) = &key else {
                panic!("AES-NI");
            };
            let mut ivec: [u8; 16] = bytes(16).try_into().unwrap();
            ivec[12..].copy_from_slice(&7u32.to_be_bytes());
            let mut blocks: Vec<[u8; 16]> = bytes(16 * 27).as_chunks().0.to_vec();
            ct_sde::traced(|| vg_ctr32(key, token, &ivec, &mut blocks));
        }
    }
}
