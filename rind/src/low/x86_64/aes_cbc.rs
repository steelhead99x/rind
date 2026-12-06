// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::mem::MaybeUninit;

use super::aes::{AesDecKey, AesKey, HwDecKey, HwKey};
use super::cpu::{HaveAvx512ForVgAes, HaveVaesForVgAes};
use super::vg::vg_aes_cbc_decrypt_vaes::vg_aes_cbc_decrypt_vaes;
use super::vg::vg_aes_cbc_decrypt_vaes_avx512::vg_aes_cbc_decrypt_vaes_avx512;

/// Encrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn encrypt(key: &AesKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesKey::Hw(key) => hw_encrypt(key, iv, blocks),
        AesKey::Vpaes(key) => key.cbc_encrypt(iv, blocks),
        AesKey::Nohw(key) => key.cbc_encrypt(iv, blocks),
    }
}

/// Decrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn decrypt(key: &AesDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesDecKey::Hw(key) => hw_decrypt(key, iv, blocks),
        AesDecKey::Vpaes(key) => key.cbc_decrypt(iv, blocks),
        AesDecKey::Nohw(key) => key.cbc_decrypt(iv, blocks),
    }
}

/// Encrypts whole blocks in place in CBC mode with aws-lc's AES-NI routine.
fn hw_encrypt(key: &HwKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    hw_cbc(key.as_aes_key(), iv, blocks, true)
}

/// Decrypts whole blocks in place in CBC mode: with pyca/verified-garbage's
/// VAES routines where the CPU has VAES, on 512-bit vectors where it also
/// has AVX-512, from `VG_FROM` blocks, and otherwise with aws-lc's AES-NI
/// routine.
fn hw_decrypt(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    let vg = if blocks.len() >= VG_FROM {
        Vg::check()
    } else {
        None
    };
    match vg {
        Some(vg) => vg_decrypt(key, iv, blocks, vg),
        None => aws_lc_decrypt(key, iv, blocks),
    }
}

/// [`hw_decrypt`] with aws-lc's `aes_hw_cbc_encrypt`, which takes the inverse
/// cipher's round keys.
fn aws_lc_decrypt(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    hw_cbc(key.inverse.as_aes_key(), iv, blocks, false)
}

/// The fewest blocks VG's VAES routines take: one pass of their 16-block
/// loop. Shorter runs take their tail code alone, which measured 5% to 40%
/// slower than aws-lc's on Sapphire Rapids; at 16 blocks VG measured level
/// with it to 1.3 times as fast, and from 32 blocks 1.4 to 2.2 times.
const VG_FROM: usize = 16;

/// Which of VG's VAES CBC decryption routines runs, and proof the CPU has
/// what it needs.
#[derive(Clone, Copy)]
enum Vg {
    /// `vg_aes_cbc_decrypt_vaes`, on 256-bit vectors.
    Avx2(HaveVaesForVgAes),
    /// `vg_aes_cbc_decrypt_vaes_avx512`, on 512-bit vectors.
    Avx512(HaveAvx512ForVgAes),
}

impl Vg {
    /// The widest routine the CPU runs, if any.
    fn check() -> Option<Self> {
        match (HaveAvx512ForVgAes::check(), HaveVaesForVgAes::check()) {
            (Some(token), _) => Some(Self::Avx512(token)),
            (None, Some(token)) => Some(Self::Avx2(token)),
            (None, None) => None,
        }
    }
}

/// [`hw_decrypt`] with one of VG's routines, which take the encryption key
/// schedule.
fn vg_decrypt(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]], vg: Vg) {
    let (schedule, rounds) = key.forward.vg_schedule();
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    let mut scratch = MaybeUninit::<[u64; 272]>::uninit();
    let (data, n, scratch) = (blocks.as_mut_ptr(), blocks.len(), scratch.as_mut_ptr());
    match vg {
        // SAFETY: `schedule` is 240 readable bytes holding the key schedule
        // for `rounds` rounds, 10, 12, or 14 (`vg_schedule`); `ivec`,
        // `blocks`, and `scratch` are distinct Rust objects of 16,
        // `16 * n`, and 2176 bytes, none of which overlaps the stack below
        // the return address or wraps the address space, as no object does.
        // The token proves the CPU has AVX, AES-NI, AVX2, and VAES.
        Vg::Avx2(_) => unsafe {
            asm_call!(unsafe extern "sysv64" vg_aes_cbc_decrypt_vaes(
                schedule, rounds, &mut ivec, data, n, scratch,
            ))
        },
        // SAFETY: as above, and the token proves AVX-512 F too.
        Vg::Avx512(_) => unsafe {
            asm_call!(unsafe extern "sysv64" vg_aes_cbc_decrypt_vaes_avx512(
                schedule, rounds, &mut ivec, data, n, scratch,
            ))
        },
    }
}

/// CBC with aws-lc's AES-NI routine: serial encryption, and decryption eight
/// blocks at a time.
///
/// `key` is an `AES_KEY` from a `HwKey` to encrypt, or a `HwInvKey` to
/// decrypt.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "blocks is in memory, so its 16 * len bytes fit in usize"
)]
fn hw_cbc(key: *const u8, iv: &[u8; 16], blocks: &mut [[u8; 16]], encrypt: bool) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `16 * blocks.len()` readable and writable bytes,
    // which aws-lc allows to alias, and `key` the `AES_KEY` for the
    // direction. Only a `HaveAesHardware` token builds it, proving the AES-NI
    // and SSSE3 the routine uses. It returns at once for zero bytes.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_hw_cbc_encrypt(
            io,
            io,
            16 * blocks.len(),
            key,
            &mut ivec,
            i32::from(encrypt),
        ))
    }
}

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
unsafe extern "sysv64" fn aes_hw_cbc_encrypt(
    input: *const u8,
    output: *mut u8,
    len: usize,
    key: *const u8,
    ivec: *mut [u8; 16],
    enc: i32,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_cbc_encrypt.linux.s"),
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_cbc_encrypt.apple.s"),
        options(att_syntax),
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::x86_64::aes_nohw::NohwKey;
    use crate::low::x86_64::cpu::HaveSsse3;
    use crate::low::x86_64::vpaes_x86_64::{VpaesDecKey, VpaesKey};

    // Every other test sees only the path the CPU picks, so each path is
    // compared here with a model chaining single blocks, for each key size,
    // at lengths around aws-lc's eight-block loop and each of its tails, and
    // around the 2-, 4-, 8-, 16-, and 32-block steps of VG's VAES routines
    // where the CPU has them.
    #[test]
    fn paths_match() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        let (vaes, avx512) = (HaveVaesForVgAes::check(), HaveAvx512ForVgAes::check());
        if vaes.is_none() {
            crate::test::skipped("VG's AES-CBC decryption needs VAES");
        }
        if avx512.is_none() {
            crate::test::skipped("VG's 512-bit AES-CBC decryption needs AVX-512 and VAES");
        }
        let mut lens: Vec<usize> = (0..=40).collect();
        lens.extend([47, 48, 49, 63, 64, 65, 127, 128, 129, 255, 256, 257]);
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let mut paths = vec![(
                AesKey::Nohw(NohwKey::new(&key)),
                AesDecKey::Nohw(NohwKey::new(&key)),
            )];
            if let Some(ssse3) = HaveSsse3::check() {
                paths.push((
                    AesKey::Vpaes(VpaesKey::new(&key, ssse3)),
                    AesDecKey::Vpaes(VpaesDecKey::new(&key, ssse3)),
                ));
            }
            let enc = AesKey::new(&key);
            if matches!(enc, AesKey::Hw(_)) {
                paths.push((enc, AesDecKey::new(&key)));
            }
            let model = NohwKey::new(&key);
            let iv: [u8; 16] = bytes(16, seed + 7).try_into().unwrap();
            for &blocks in &lens {
                let what = format!("{key_len}-byte key, {blocks} blocks");
                let msg: Vec<[u8; 16]> = bytes(16 * blocks, blocks as u32).as_chunks().0.to_vec();
                let mut want = msg.clone();
                let mut prev = iv;
                for block in &mut want {
                    for (b, p) in block.iter_mut().zip(prev) {
                        *b ^= p;
                    }
                    *block = model.encrypt_block(block);
                    prev = *block;
                }

                for (i, (enc, dec)) in paths.iter().enumerate() {
                    let mut got = msg.clone();
                    encrypt(enc, &iv, &mut got);
                    assert_eq!(got, want, "{what}, path {i} encrypts");
                    decrypt(dec, &iv, &mut got);
                    assert_eq!(got, msg, "{what}, path {i} decrypts");

                    let AesDecKey::Hw(hw) = dec else { continue };
                    let mut got = want.clone();
                    aws_lc_decrypt(hw, &iv, &mut got);
                    assert_eq!(got, msg, "{what}, aws-lc decrypts");
                    let vgs = [vaes.map(Vg::Avx2), avx512.map(Vg::Avx512)];
                    for vg in vgs.into_iter().flatten() {
                        let mut got = want.clone();
                        vg_decrypt(hw, &iv, &mut got, vg);
                        let width = match vg {
                            Vg::Avx2(_) => 256,
                            Vg::Avx512(_) => 512,
                        };
                        assert_eq!(got, msg, "{what}, VG's {width}-bit routine decrypts");
                    }
                }
            }
        }
    }

    // VG's VAES routines, which valgrind cannot run, with a secret key, IV,
    // and ciphertext, for `admin/ct-sde`: their widest loop and every tail.
    fn ct_sde_vg(vg: impl FnOnce() -> Option<Vg>) {
        use crate::low::x86_64::ct_sde;
        let vg = vg().expect("the CPU has the routine's features");
        let mut seed = ct_sde::seed();
        let mut next = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 56) as u8
        };
        for key_len in [16, 24, 32] {
            let key: Vec<u8> = (0..key_len).map(|_| next()).collect();
            let key = AesDecKey::new(&key);
            let AesDecKey::Hw(hw) = &key else {
                panic!("the CPU has AES-NI")
            };
            let iv: [u8; 16] = core::array::from_fn(|_| next());
            let mut msg: Vec<[u8; 16]> = (0..32 + 31)
                .map(|_| core::array::from_fn(|_| next()))
                .collect();
            ct_sde::traced(|| vg_decrypt(hw, &iv, &mut msg, vg));
        }
    }

    // Under Alder Lake, which has VAES without AVX-512.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_cbc_decrypt_vaes_avx2() {
        ct_sde_vg(|| HaveVaesForVgAes::check().map(Vg::Avx2));
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_cbc_decrypt_vaes_avx512() {
        ct_sde_vg(|| HaveAvx512ForVgAes::check().map(Vg::Avx512));
    }
}
