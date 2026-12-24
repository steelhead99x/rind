// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

// Counter mode over every length to two passes of eight blocks and past
// them, so each partial block after each count of whole ones, against the
// single-block cipher, with the counter's 32-bit wrap inside the first pass
// and past it.
#[test]
fn ctr32_matches_blocks() {
    let input: Vec<u8> = (0..273u32)
        .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
        .collect();
    for key_len in [16, 24, 32] {
        let key = AesKey::new(&input[..key_len]);
        assert_eq!(key.key_len(), key_len);
        for counter in [0, u32::MAX - 3, u32::MAX - 12] {
            let mut ivec = [7; 16];
            let mut want = input.clone();
            for (i, chunk) in (0..).zip(want.chunks_mut(16)) {
                ivec[12..].copy_from_slice(&u32::wrapping_add(counter, i).to_be_bytes());
                let stream = key.encrypt_block(&ivec);
                chunk.iter_mut().zip(stream).for_each(|(b, s)| *b ^= s);
            }

            ivec[12..].copy_from_slice(&counter.to_be_bytes());
            for len in 0..=input.len() {
                let mut got = input.clone();
                key.ctr32(&ivec, &mut got[..len]);
                let what = format!("{key_len}-byte key, counter {counter}, {len} bytes");
                assert_eq!(got[..len], want[..len], "{what}");
                assert_eq!(got[len..], input[len..], "{what}");
            }
        }
    }
}
