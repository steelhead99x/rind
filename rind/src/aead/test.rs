// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

/// The last sequence number is given once, and the counter never wraps to one
/// already given.
#[test]
fn nonce_counter_runs_out() {
    let iv = [0x5a; 12];
    let mut nonces = NonceCounter {
        iv,
        next: ZeroableOption::Some(u64::MAX - 1),
    };
    for seq in [u64::MAX - 1, u64::MAX] {
        let nonce = nonces.next().unwrap();
        assert_eq!(nonce.0, Nonce::from_sequence(&iv, seq).0);
    }
    for _ in 0..2 {
        assert_eq!(nonces.next().err(), Some(Error::MessageLimitReached));
    }
}

/// A wiped counter has no nonce left, rather than starting again from 0.
#[test]
fn wiped_nonce_counter_gives_no_nonce() {
    let mut nonces = NonceCounter::new(&[0x5a; 12]);
    zeroise_value(&mut nonces);
    assert_eq!(nonces.iv, [0; 12]);
    assert_eq!(nonces.next().err(), Some(Error::MessageLimitReached));
}

// Walking the parts takes stack for the logarithm of their number, where a walk
// that took it for each part would overflow a test thread's.
#[test]
fn any_number_of_parts() {
    fn check<A: Algorithm>(key: &Key<A>) {
        let whole = vec![7; 1 << 18];
        let parts: Vec<&[u8]> = whole.chunks(1).collect();
        let nonce = || Nonce::assume_unique_for_key([0; 12]);

        let mut want = b"hello".to_vec();
        key.seal_in_place_append_tag(nonce(), &[&whole], &mut want)
            .unwrap();
        let mut got = b"hello".to_vec();
        key.seal_in_place_append_tag(nonce(), &parts, &mut got)
            .unwrap();
        assert_eq!(got, want);
        assert_eq!(
            key.open_in_place(&[0; 12], &parts, &mut got).unwrap(),
            b"hello"
        );
    }
    check(&Key::<Aes128Gcm>::new(&[1; 16]));
    check(&Key::<ChaCha20Poly1305>::new(&[1; 32]));
}
