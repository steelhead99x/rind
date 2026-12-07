// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The module's TLS 1.3 record sequencing against aws-lc-rs. rind has no TLS
//! record key, so the other tests' comparison with rind cannot cover it.
#![cfg(rind_fips_module)]

use rind_fips::aead;

/// `len` random bytes, from the module.
fn random(len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    rind_fips::rand::fill(&mut out).unwrap();
    out
}

/// A TLS 1.3 record key seals and refuses each record as aws-lc's does.
#[test]
fn tls13_records() {
    use aws_lc_rs::aead::{Aad, Nonce, TlsProtocolId, TlsRecordSealingKey};

    for (ours, theirs_algorithm) in [
        (&aead::AES_128_GCM, &aws_lc_rs::aead::AES_128_GCM),
        (&aead::AES_256_GCM, &aws_lc_rs::aead::AES_256_GCM),
    ] {
        let key = random(ours.key_len());
        let iv: [u8; 12] = random(12).try_into().unwrap();
        let mut ours_key =
            aead::TlsRecordSealingKey::new(ours, aead::TlsProtocolId::TLS13, &key).unwrap();
        let mut theirs_key =
            TlsRecordSealingKey::new(theirs_algorithm, TlsProtocolId::TLS13, &key).unwrap();
        // Increasing, repeated, decreasing, and wrapping sequence numbers,
        // then random ones.
        let mut seqs = vec![0, 0, 1, 2, 2, 1, 10, 9, u64::MAX, u64::MAX - 1, u64::MAX];
        let mut counter = 0u64;
        seqs.extend((0..64).map(|_| {
            counter = counter.wrapping_add(u64::from(random(1)[0] % 3));
            counter
        }));
        let mut ours_key_late =
            aead::TlsRecordSealingKey::new(ours, aead::TlsProtocolId::TLS13, &key).unwrap();
        let mut theirs_key_late =
            TlsRecordSealingKey::new(theirs_algorithm, TlsProtocolId::TLS13, &key).unwrap();
        for (i, seq) in seqs.into_iter().enumerate() {
            let mut nonce = iv;
            for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
                *n ^= s;
            }
            let (aad, message) = (random(13), random(i * 3));
            // The first keys see the fixed steps; fresh ones see the random
            // sequence from its start.
            let (ours_key, theirs_key) = match i < 11 {
                true => (&mut ours_key, &mut theirs_key),
                false => (&mut ours_key_late, &mut theirs_key_late),
            };
            let mut ours_out = message.clone();
            let ours_result = ours_key.seal_in_place_append_tag(
                aead::Nonce::assume_unique_for_key(nonce),
                &aad,
                &mut ours_out,
            );
            let mut theirs_out = message.clone();
            let theirs_result = theirs_key.seal_in_place_append_tag(
                Nonce::assume_unique_for_key(nonce),
                Aad::from(&aad),
                &mut theirs_out,
            );
            assert_eq!(
                ours_result.is_ok(),
                theirs_result.is_ok(),
                "record {i}, seq {seq}"
            );
            match ours_result {
                Ok(()) => assert_eq!(ours_out, theirs_out),
                Err(error) => {
                    // Both zero the record; aws-lc-rs also appends a zero tag.
                    assert_eq!(error, rind_fips::Error::MessageLimitReached);
                    assert!(ours_out.iter().all(|&b| b == 0));
                    assert_eq!(theirs_out, vec![0; message.len() + 16]);
                }
            }
        }
    }
}
