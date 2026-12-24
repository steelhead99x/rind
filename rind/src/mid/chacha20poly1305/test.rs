// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::mem::ManuallyDrop;

use super::*;
use crate::low::ct;

// A secret message sealed in pieces of each size, against the one-shot seal:
// pieces under, at, and past a ChaCha20 block, a group of them, and a Poly1305
// block. Under `admin/ctgrind`, which keeps the key and message secret, it also
// checks sealing in pieces is constant time in both.
#[test]
fn pieces_match_one_shot() {
    let msg: Vec<u8> = (0..1100u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect();
    let (nonce, aad) = ([9; 12], b"seventeen bytes!!");
    let key = ChaCha20Poly1305::new([0x5a; 32]);
    for len in [0, 1, 15, 16, 17, 63, 64, 65, 1100] {
        let mut want = msg[..len].to_vec();
        let mut want_tag = [0; 16];
        key.encrypt(&nonce, aad, &mut want, &mut want_tag).unwrap();

        for piece in [1, 7, 16, 33, 64, 100, 700, 1050] {
            let mut got = msg[..len].to_vec();
            ct::secret_slice(&mut got);
            let mut sealer = ChaCha20Poly1305Sealer::new(&key, &nonce, aad);
            for chunk in got.chunks_mut(piece) {
                sealer.update(chunk).unwrap();
                sealer.update(&mut []).unwrap();
            }
            let tag = sealer.finish();
            assert_eq!(
                (got.as_slice(), tag),
                (want.as_slice(), want_tag),
                "{len} {piece}"
            );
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
        assert_eq!(check_counter(1, MAX_LEN as usize), Ok(()));
        assert_eq!(
            check_counter(1, MAX_LEN as usize + 1),
            Err(Error::WrongLength)
        );
    }

    let key = ChaCha20Poly1305::new([1; 32]);
    let mut sealer = ChaCha20Poly1305Sealer::new(&key, &[0; 12], b"");
    // As far as the message so far takes the counter: ceil(len / 64)
    // blocks from 1.
    sealer.state.len = MAX_LEN - 65;
    sealer.state.counter = u32::MAX;
    let mut piece = [7u8; 66];
    assert_eq!(sealer.update(&mut piece), Err(Error::WrongLength));
    assert_eq!(piece, [7; 66]);
    sealer.update(&mut piece[..65]).unwrap();
    sealer.update(&mut []).unwrap();
    assert_eq!(sealer.update(&mut [0]), Err(Error::WrongLength));
}

/// [`crate::aead::Key`] wipes its whole value instead of dropping the
/// cipher in it, so no public key reaches this type's own wipe.
#[test]
#[expect(unsafe_code, reason = "reads the dropped key's bytes in place")]
fn drop_wipes_the_key() {
    let mut key = ManuallyDrop::new(ChaCha20Poly1305::new([0xa5; 32]));
    // SAFETY: dropped once, and the bytes it leaves in place are plain
    // integers, still owned by `key`.
    let wiped = unsafe {
        ManuallyDrop::drop(&mut key);
        (&raw const *key).cast::<[u8; 32]>().read()
    };
    assert_eq!(wiped, [0; 32]);
}
