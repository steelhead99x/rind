// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

fn bytes(n: usize, seed: u32) -> Vec<u8> {
    (0..n as u32)
        .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
        .collect()
}

fn blocks(n: usize, seed: u32) -> Vec<[u8; 16]> {
    bytes(16 * n, seed).as_chunks().0.to_vec()
}

// FIPS-197 Appendix C.1 to C.3, which hold the circuits to AES itself rather
// than to another implementation, and decryption inverts them.
#[test]
fn fips197() {
    let plaintext = 0x00112233_44556677_8899aabb_ccddeeffu128.to_be_bytes();
    for (key_len, ciphertext) in [
        (16, 0x69c4e0d8_6a7b0430_d8cdb780_70b4c55au128),
        (24, 0xdda97ca4_864cdfe0_6eaf70a0_ec0d7191u128),
        (32, 0x8ea2b7ca_516745bf_eafc4990_4b496089u128),
    ] {
        let key = NohwKey::new(&(0..key_len).collect::<Vec<u8>>()).schedule();
        assert_eq!(key.key_len(), usize::from(key_len));
        let mut block = key.encrypt_block(&plaintext);
        assert_eq!(block, ciphertext.to_be_bytes(), "{key_len}-byte key");
        key.decrypt_block(&mut block);
        assert_eq!(block, plaintext, "{key_len}-byte key");
    }
}

// Every length up to two passes and a tail, so each lane and lane count,
// against the single-block cipher, with the counter's 32-bit wrap inside the
// first pass of eight blocks and past it.
#[test]
fn modes_match_blocks() {
    for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
        let key = NohwKey::new(&bytes(key_len, seed)).schedule();
        let [iv] = blocks(1, seed + 7).try_into().unwrap();
        for n in 0..=2 * BATCH + 3 {
            let input = blocks(n, seed);

            for counter in [0, u32::MAX - 3, u32::MAX - 12] {
                let mut ivec = iv;
                ivec[12..].copy_from_slice(&counter.to_be_bytes());
                let mut got = input.clone();
                key.ctr32(&ivec, &mut got);
                for (i, (got, input)) in (0..).zip(got.iter().zip(&input)) {
                    ivec[12..].copy_from_slice(&counter.wrapping_add(i).to_be_bytes());
                    let mut want = key.encrypt_block(&ivec);
                    xor_block(&mut want, input);
                    assert_eq!(*got, want, "{key_len}-byte key, block {i} of {n}");
                }
            }

            let mut got = input.clone();
            key.cbc_encrypt(&iv, &mut got);
            let mut prev = iv;
            for (got, input) in got.iter().zip(&input) {
                let mut want = *input;
                xor_block(&mut want, &prev);
                assert_eq!(*got, key.encrypt_block(&want), "{key_len}-byte key");
                prev = *got;
            }
            key.cbc_decrypt(&iv, &mut got);
            assert_eq!(got, input, "{key_len}-byte key, {n} blocks");
        }
    }
}

// vpaes is the arm above this one, so the two must agree.
#[cfg(rind_backend = "x86_64")]
#[test]
fn matches_vpaes() {
    use crate::low::x86_64::cpu::HaveSsse3;
    use crate::low::x86_64::vpaes_x86_64::VpaesKey;

    let Some(token) = HaveSsse3::check() else {
        return;
    };
    for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
        let key = bytes(key_len, seed);
        let nohw = NohwKey::new(&key);
        let vpaes = VpaesKey::new(&key, token);
        let [iv] = blocks(1, seed + 7).try_into().unwrap();
        for n in [1, 2, 3, 8, 11] {
            let mut got = blocks(n, seed);
            let mut want = got.clone();
            nohw.ctr32(&iv, &mut got);
            vpaes.ctr32(&iv, &mut want);
            assert_eq!(got, want, "{key_len}-byte key, {n} blocks");
        }
    }
}
