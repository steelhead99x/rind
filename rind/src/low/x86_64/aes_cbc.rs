// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{AesDecKey, AesKey, HwDecKey, HwKey};
use super::cpu::HaveVaesForAesCbc;
use super::curve25519_ifma::Scratch;

/// Encrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn encrypt(key: &AesKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesKey::Hw(key) => hw_encrypt(key, iv, blocks),
        AesKey::Vpaes(key) => key.cbc_encrypt(iv, blocks),
        AesKey::Nohw(key) => key.cbc_encrypt(iv, blocks),
    }
}

/// Decrypts whole blocks in place in CBC mode, the first chained from `iv`:
/// with an AES-NI key, from [`VAES_MIN_BLOCKS`] on VAES where the CPU has it,
/// otherwise with aws-lc's AES-NI routine.
pub(crate) fn decrypt(key: &AesDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesDecKey::Hw(key) => {
            if blocks.len() >= VAES_MIN_BLOCKS
                && let Some(token) = HaveVaesForAesCbc::check()
            {
                return vaes_decrypt(key, token, iv, blocks);
            }
            hw_decrypt(key, iv, blocks)
        }
        AesDecKey::Vpaes(key) => key.cbc_decrypt(iv, blocks),
        AesDecKey::Nohw(key) => key.cbc_decrypt(iv, blocks),
    }
}

/// Encrypts whole blocks in place in CBC mode with aws-lc's AES-NI routine.
fn hw_encrypt(key: &HwKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    hw_cbc(key.as_aes_key(), iv, blocks, true)
}

/// The fewest blocks the VAES routine takes: its 256-bit loop takes sixteen
/// at a time, and below that it runs the AES-NI loops aws-lc's routine,
/// whose tails interleave more, runs at least as fast.
const VAES_MIN_BLOCKS: usize = 16;

/// Decrypts whole blocks in place in CBC mode with aws-lc's AES-NI routine.
fn hw_decrypt(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    hw_cbc(key.as_aes_key(), iv, blocks, false)
}

/// Decrypts whole blocks in place in CBC mode with rind's VAES routine, on
/// the equivalent inverse cipher's schedule `key` holds.
fn vaes_decrypt(key: &HwDecKey, _: HaveVaesForAesCbc, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    let (schedule, rounds) = key.schedule();
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    // Its contract, `aesDecryptInvContract`, is VG's signature, scratch
    // included, though it touches none.
    let mut scratch = Scratch::<272>::new();
    // SAFETY: `schedule` is 240 readable bytes holding the equivalent
    // inverse cipher's schedule for `rounds` rounds, 10, 12, or 14
    // (`HwDecKey::schedule`); `ivec`, `blocks`, and `scratch` are distinct
    // Rust objects of 16 bytes, `blocks.len()` blocks, and 2176 bytes. The
    // token proves the CPU has AVX, AES-NI, AVX2, and VAES.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_cbc_decrypt_vaes(
            schedule,
            rounds,
            &mut ivec,
            blocks.as_mut_ptr(),
            blocks.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

/// rind's AES-CBC decryption on VAES and AVX2, of the `n` blocks at `data`
/// from the chaining value at `iv`, which it replaces with the last
/// ciphertext block, by the equivalent inverse cipher's schedule of `rounds`
/// rounds at `schedule`. It is the machine code of its Lean program,
/// `proofs/verified-garbage/RindIsa/X86_64/AesCbcVaes.lean`, which says how
/// it differs from pyca/verified-garbage's routine it follows.
#[unsafe(naked)]
unsafe extern "sysv64" fn aes_cbc_decrypt_vaes(
    schedule: *const [u8; 240],
    rounds: usize,
    iv: *mut [u8; 16],
    data: *mut [u8; 16],
    n: usize,
    scratch: *mut [u64; 272],
) {
    core::arch::naked_asm!(include_str!("aes_cbc_vaes.s"));
}

/// CBC with aws-lc's AES-NI routine: serial encryption, and decryption eight
/// blocks at a time.
///
/// `key` is an `AES_KEY` from a `HwKey` to encrypt, or a `HwDecKey` to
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
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_aes_cbc")
)]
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
    // the VAES routine's sixteen-block loop and its eight- and one-block
    // tails. aws-lc's and the VAES routine's decryption run at every length
    // too, whichever the dispatch picks.
    #[test]
    fn paths_match() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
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
            for blocks in [
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 40, 47, 48, 75,
                257,
            ] {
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
                    let AesDecKey::Hw(dec) = dec else { continue };
                    let mut got = want.clone();
                    hw_decrypt(dec, &iv, &mut got);
                    assert_eq!(got, msg, "{what}, aws-lc decrypts");
                    if let Some(token) = HaveVaesForAesCbc::check() {
                        let mut got = want.clone();
                        vaes_decrypt(dec, token, &iv, &mut got);
                        assert_eq!(got, msg, "{what}, VAES decrypts");
                    }
                }
            }
        }
    }

    // The VAES routine, for each key size, on a secret key, chaining value,
    // and data: its sixteen-block loop, its eight-block tail, and three
    // single blocks.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_cbc_vaes_avx2() {
        use crate::low::x86_64::adx_mux::tests::Rng;
        use crate::low::x86_64::ct_sde;
        let mut rng = Rng(ct_sde::seed());
        let token = HaveVaesForAesCbc::check().expect("VAES");
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| rng.next() as u8).collect() };
        for key_len in [16, 24, 32] {
            let key = bytes(key_len);
            let key = ct_sde::traced(|| AesDecKey::new(&key));
            let AesDecKey::Hw(key) = &key else {
                panic!("AES-NI");
            };
            let iv: [u8; 16] = bytes(16).try_into().unwrap();
            let mut blocks: Vec<[u8; 16]> = bytes(16 * 27).as_chunks().0.to_vec();
            ct_sde::traced(|| vaes_decrypt(key, token, &iv, &mut blocks));
        }
    }
}
