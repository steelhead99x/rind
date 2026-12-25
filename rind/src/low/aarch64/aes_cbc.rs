// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{AesDecKey, AesKey, HwDecKey, HwKey, RoundKey, aes_load_keys, aes_rounds};

/// Encrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn encrypt(key: &AesKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesKey::Hw(HwKey::Aes128(key)) => aes128_cbc_encrypt(iv, key.round_keys(), blocks),
        AesKey::Hw(HwKey::Aes192(key)) => aes192_cbc_encrypt(iv, key.round_keys(), blocks),
        AesKey::Hw(HwKey::Aes256(key)) => aes256_cbc_encrypt(iv, key.round_keys(), blocks),
        AesKey::Vpaes(key) => key.cbc_encrypt(iv, blocks),
    }
}

/// Decrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn decrypt(key: &AesDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesDecKey::Hw(HwDecKey::Aes128(round_keys)) => {
            aes128_cbc_decrypt(iv, &round_keys.0, blocks)
        }
        AesDecKey::Hw(HwDecKey::Aes192(round_keys)) => {
            aes192_cbc_decrypt(iv, &round_keys.0, blocks)
        }
        AesDecKey::Hw(HwDecKey::Aes256(round_keys)) => {
            aes256_cbc_decrypt(iv, &round_keys.0, blocks)
        }
        AesDecKey::Vpaes(key) => key.cbc_decrypt(iv, blocks),
    }
}

// The NOP starts the first round at an even instruction of the aligned routine,
// where the M5 fuses each round with its MixColumns ([`aes_rounds`]).
macro_rules! aes_cbc_encrypt_kernel {
    ($asm:ident, $name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            iv: &[u8; 16],
            round_keys: &[RoundKey; $keys],
            blocks: *mut [u8; 16],
            count: usize,
        ) {
            core::arch::naked_asm!(
                ".p2align 6",
                ".arch_extension aes",
                // v31 holds the chain before its final XOR. Fold that key
                // into the first round and compensate for it in the IV.
                "ldr q16, [x1, #(16 * ({keys} - 1))]",
                "ldr q17, [x1]",
                "eor v17.16b, v17.16b, v16.16b",
                ".irp k,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if \\k <= {penult}",
                "ldr q\\k, [x1, #(16 * (\\k - 17))]",
                ".endif",
                ".endr",
                "ldr q31, [x0]",
                "eor v31.16b, v31.16b, v16.16b",
                "nop",
                "cbz x3, 2f",
                "1:",
                "ldr q0, [x2]",
                "eor v0.16b, v0.16b, v17.16b",
                "aese v31.16b, v0.16b",
                "aesmc v31.16b, v31.16b",
                ".irp k,18,19,20,21,22,23,24,25,26,27,28,29,30",
                ".if \\k <= {penult}",
                "aese v31.16b, v\\k\\().16b",
                ".if \\k < {penult}",
                "aesmc v31.16b, v31.16b",
                ".endif",
                ".endif",
                ".endr",
                "eor v0.16b, v31.16b, v16.16b",
                "str q0, [x2]",
                "add x2, x2, #16",
                "subs x3, x3, #1",
                "b.ne 1b",
                "2:",
                "ret",
                keys = const $keys,
                penult = const $keys + 15,
            );
        }

        fn $name(iv: &[u8; 16], round_keys: &[RoundKey; $keys], blocks: &mut [[u8; 16]]) {
            // SAFETY: the hardware key token selects this routine, and the
            // kernel reads only the schedule and IV and writes `blocks`,
            // however many there are.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    iv,
                    round_keys,
                    blocks.as_mut_ptr(),
                    blocks.len()
                ))
            }
        }
    };
}

aes_cbc_encrypt_kernel!(
    aes128_cbc_encrypt_asm,
    aes128_cbc_encrypt,
    11,
    "__TEXT,__text_cbc_e128"
);
aes_cbc_encrypt_kernel!(
    aes192_cbc_encrypt_asm,
    aes192_cbc_encrypt,
    13,
    "__TEXT,__text_cbc_e192"
);
aes_cbc_encrypt_kernel!(
    aes256_cbc_encrypt_asm,
    aes256_cbc_encrypt,
    15,
    "__TEXT,__text_cbc_e256"
);

/// Assembly that decrypts the block at x2 and steps past it, leaving Z set
/// after the last of x5.
macro_rules! cbc_decrypt_one {
    () => {
        concat!(
            "ldr q0, [x2]\n",
            "mov v1.16b, v0.16b\n",
            aes_rounds!("aesd", "aesimc", "v0"),
            "
            eor v0.16b, v0.16b, v31.16b
            str q0, [x2]
            mov v31.16b, v1.16b
            add x2, x2, #16
            subs x5, x5, #1"
        )
    };
}

// Each block runs all its rounds before the next begins: the M5's window is
// deep enough to overlap them, 4% to 7% faster than interleaving them by
// round, and Neoverse V3 runs both orders within 1%. The tail is unrolled
// because the M5 mispredicts a loop that short in some address layouts, which
// cost up to 19% at 32 bytes.
macro_rules! aes_cbc_decrypt_kernel {
    ($asm:ident, $name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            iv: &[u8; 16],
            round_keys: &[RoundKey; $keys],
            blocks: *mut [u8; 16],
            count: usize,
        ) {
            core::arch::naked_asm!(
                ".p2align 6",
                ".arch_extension aes",
                "cbz x3, 4f",
                "ldr q31, [x0]",
                aes_load_keys!(),
                "lsr x4, x3, #3",
                "and x5, x3, #7",
                "cbz x4, 2f",
                "1:",
                "ldp q0, q1, [x2]",
                "ldp q2, q3, [x2, #32]",
                "ldp q4, q5, [x2, #64]",
                "ldp q6, q7, [x2, #96]",
                aes_rounds!("aesd", "aesimc", "v0"),
                aes_rounds!("aesd", "aesimc", "v1"),
                aes_rounds!("aesd", "aesimc", "v2"),
                aes_rounds!("aesd", "aesimc", "v3"),
                aes_rounds!("aesd", "aesimc", "v4"),
                aes_rounds!("aesd", "aesimc", "v5"),
                aes_rounds!("aesd", "aesimc", "v6"),
                aes_rounds!("aesd", "aesimc", "v7"),
                // Reuse the first two key registers for the previous
                // ciphertexts. Save block seven before overwriting it.
                "ldp q16, q17, [x2, #96]",
                "eor v7.16b, v7.16b, v16.16b",
                "ldp q16, q17, [x2, #64]",
                "eor v6.16b, v6.16b, v17.16b",
                "eor v5.16b, v5.16b, v16.16b",
                "ldp q16, q17, [x2, #32]",
                "eor v4.16b, v4.16b, v17.16b",
                "eor v3.16b, v3.16b, v16.16b",
                "stp q4, q5, [x2, #64]",
                "ldp q16, q17, [x2]",
                "eor v2.16b, v2.16b, v17.16b",
                "eor v1.16b, v1.16b, v16.16b",
                "eor v0.16b, v0.16b, v31.16b",
                "ldr q31, [x2, #112]",
                "stp q6, q7, [x2, #96]",
                "stp q2, q3, [x2, #32]",
                "stp q0, q1, [x2]",
                "ldp q16, q17, [x1]",
                "add x2, x2, #128",
                "subs x4, x4, #1",
                "b.ne 1b",
                "2:",
                "cbz x5, 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "b.eq 4f",
                cbc_decrypt_one!(),
                "4:",
                "ret",
                last = const $keys + 15,
            );
        }

        fn $name(iv: &[u8; 16], round_keys: &[RoundKey; $keys], blocks: &mut [[u8; 16]]) {
            // SAFETY: the hardware key token selects this routine, and the
            // kernel reads only the schedule and IV and writes `blocks`,
            // however many there are.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    iv,
                    round_keys,
                    blocks.as_mut_ptr(),
                    blocks.len()
                ))
            }
        }
    };
}

aes_cbc_decrypt_kernel!(
    aes128_cbc_decrypt_asm,
    aes128_cbc_decrypt,
    11,
    "__TEXT,__text_cbc_d128"
);
aes_cbc_decrypt_kernel!(
    aes192_cbc_decrypt_asm,
    aes192_cbc_decrypt,
    13,
    "__TEXT,__text_cbc_d192"
);
aes_cbc_decrypt_kernel!(
    aes256_cbc_decrypt_asm,
    aes256_cbc_decrypt,
    15,
    "__TEXT,__text_cbc_d256"
);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::aarch64::vpaes_armv8::{VpaesDecKey, VpaesKey};

    #[test]
    fn paths_match() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let model = VpaesKey::new(&key);
            let mut paths = vec![(
                AesKey::Vpaes(VpaesKey::new(&key)),
                AesDecKey::Vpaes(VpaesDecKey::new(&key)),
            )];
            let enc = AesKey::new(&key);
            if matches!(enc, AesKey::Hw(_)) {
                paths.push((enc, AesDecKey::new(&key)));
            }
            let iv: [u8; 16] = bytes(16, seed + 7).try_into().unwrap();
            for blocks in [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23] {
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
                }
            }
        }
    }
}
