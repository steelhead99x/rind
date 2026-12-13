// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::ct;

// Each key size, a secret message sealed in pieces of each size, against the
// one-shot seal: pieces under, at, and past a block, and past a chunk of
// counter mode. Under `admin/ctgrind`, which keeps the key and message
// secret, it also checks sealing in pieces is constant time in both.
#[test]
fn pieces_match_one_shot() {
    let msg: Vec<u8> = (0..3300u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect();
    let (nonce, aad) = ([9; 12], b"seventeen bytes!!");
    for key_len in [16, 24, 32] {
        let key = AesGcm::new(&[0x5a; 32][..key_len]);
        for len in [0, 1, 15, 16, 17, 100, 3300] {
            let mut want = msg[..len].to_vec();
            let mut want_tag = [0; 16];
            key.encrypt(&nonce, aad, &mut want, &mut want_tag).unwrap();

            for piece in [1, 7, 16, 33, 3100] {
                let mut got = msg[..len].to_vec();
                ct::secret_slice(&mut got);
                let mut sealer = GcmSealer::new(&key, &nonce, aad).unwrap();
                for chunk in got.chunks_mut(piece) {
                    sealer.update(chunk).unwrap();
                    sealer.update(&mut []).unwrap();
                }
                let tag = sealer.finish();
                assert_eq!(
                    (got.as_slice(), tag),
                    (want.as_slice(), want_tag),
                    "{key_len} {len} {piece}"
                );
            }
        }
    }
}

// The limit is the one-shot seal's, and a piece that would pass it fails,
// unchanged, while one that reaches it seals, its last block's counter
// 2^32 - 1.
#[test]
fn refuses_past_limit() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(check_gcm_lengths(0, MAX_LEN as usize), Ok(()));
        assert_eq!(
            check_gcm_lengths(0, MAX_LEN as usize + 1),
            Err(Error::WrongLength)
        );
    }

    let key = AesGcm::new(&[1; 16]);
    let mut sealer = GcmSealer::new(&key, &[0; 12], b"").unwrap();
    // As far as the message so far takes the counter: ceil(len / 16)
    // blocks from 2.
    sealer.len = MAX_LEN - 17;
    sealer.counter = u32::MAX;
    let mut piece = [7u8; 18];
    assert_eq!(sealer.update(&mut piece), Err(Error::WrongLength));
    assert_eq!(piece, [7; 18]);
    sealer.update(&mut piece[..17]).unwrap();
    sealer.update(&mut []).unwrap();
    assert_eq!(sealer.update(&mut [0]), Err(Error::WrongLength));
}
