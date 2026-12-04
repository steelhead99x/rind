//! ECDSA on each curve against RustCrypto's own: the same public key for the
//! same scalar, each verifying the other's signatures in both encodings, the
//! same key from a compressed or compact point, and the malformed scalars,
//! points, and signatures both refuse.

use signature::{MultipartSigner, MultipartVerifier, Signer, Verifier};

struct Xorshift(u64);

impl Xorshift {
    fn vec(&mut self, len: usize) -> Vec<u8> {
        (0..len)
            .map(|_| {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                (self.0 >> 24) as u8
            })
            .collect()
    }
}

/// `n + delta` for a small `delta`, big-endian.
fn add_small(n: &[u8], delta: i8) -> Vec<u8> {
    let mut v = n.to_vec();
    let mut carry = delta as i16;
    for byte in v.iter_mut().rev() {
        let sum = *byte as i16 + carry;
        *byte = sum.rem_euclid(256) as u8;
        carry = sum.div_euclid(256);
        if carry == 0 {
            break;
        }
    }
    v
}

const LENGTHS: &[usize] = &[0, 1, 31, 32, 33, 63, 64, 65, 127, 128, 129, 1000, 10_007];

macro_rules! curve_tests {
    ($mod:ident, $ours:ident, $theirs:ident, $curve:ident, $len:expr) => {
        mod $mod {
            use ::$theirs::ecdsa as rc;
            use rind_signature::$ours::ecdsa as rind;

            use super::*;

            const SCALAR_LEN: usize = $len;

            fn scalar(rng: &mut Xorshift) -> Vec<u8> {
                // A scalar well below the order: a zero top byte.
                let mut s = rng.vec(SCALAR_LEN);
                s[0] = 0;
                if s.iter().all(|b| *b == 0) {
                    s[SCALAR_LEN - 1] = 1;
                }
                s
            }

            #[test]
            fn the_same_public_key_and_signatures_that_verify_both_ways() {
                let mut rng = Xorshift(0x9e37_79b9_7f4a_7c15);
                for _ in 0..8 {
                    let secret = scalar(&mut rng);
                    let ours = rind::SigningKey::from_slice(&secret).unwrap();
                    let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                    assert_eq!(
                        ours.verifying_key().to_sec1_bytes().as_ref(),
                        theirs.verifying_key().to_sec1_point(false).as_bytes()
                    );
                    for &len in LENGTHS {
                        let msg = rng.vec(len);
                        // rind's signature, in both encodings, verifies under RustCrypto's key.
                        let fixed: rind::Signature = ours.try_sign(&msg).unwrap();
                        let der: rind::DerSignature = ours.try_sign(&msg).unwrap();
                        theirs.verifying_key().verify(&msg, &fixed).unwrap();
                        theirs.verifying_key().verify(&msg, &der).unwrap();
                        ours.verifying_key().verify(&msg, &fixed).unwrap();
                        ours.verifying_key().verify(&msg, &der).unwrap();
                        // RustCrypto's, under rind's.
                        let theirs_fixed: rc::Signature = theirs.sign(&msg);
                        let theirs_der: rc::DerSignature = theirs.sign(&msg);
                        ours.verifying_key().verify(&msg, &theirs_fixed).unwrap();
                        ours.verifying_key().verify(&msg, &theirs_der).unwrap();
                        // A multipart message is the whole message.
                        let cut = len / 3;
                        let parts: [&[u8]; 3] = [&msg[..cut], &[], &msg[cut..]];
                        let multi: rind::Signature = ours.try_multipart_sign(&parts).unwrap();
                        ours.verifying_key()
                            .multipart_verify(&parts, &multi)
                            .unwrap();
                        theirs.verifying_key().verify(&msg, &multi).unwrap();
                    }
                }
            }

            #[test]
            fn what_is_altered_is_refused_by_both() {
                let mut rng = Xorshift(0xd1b5_4a32_d192_ed03);
                let secret = scalar(&mut rng);
                let ours = rind::SigningKey::from_slice(&secret).unwrap();
                let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                let msg = rng.vec(100);
                let sig: rind::Signature = ours.try_sign(&msg).unwrap();
                let bytes = sig.to_bytes();
                // Every bit of the fixed signature.
                for byte in 0..bytes.len() {
                    for bit in 0..8 {
                        let mut bad = bytes.to_vec();
                        bad[byte] ^= 1 << bit;
                        // A flip can make a scalar zero or out of range: then the
                        // signature does not even parse, which is a refusal too.
                        if let Ok(bad) = rind::Signature::from_slice(&bad) {
                            assert!(
                                ours.verifying_key().verify(&msg, &bad).is_err(),
                                "byte {byte} bit {bit}"
                            );
                            assert!(
                                theirs.verifying_key().verify(&msg, &bad).is_err(),
                                "byte {byte} bit {bit}"
                            );
                        }
                    }
                }
                // Another message, and another key.
                let mut other = msg.clone();
                other[0] ^= 1;
                assert!(ours.verifying_key().verify(&other, &sig).is_err());
                assert!(theirs.verifying_key().verify(&other, &sig).is_err());
                assert!(
                    ours.verifying_key()
                        .multipart_verify(&[&other], &sig)
                        .is_err()
                );
                let stranger = rind::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                assert!(stranger.verifying_key().verify(&msg, &sig).is_err());
                // A DER signature with its bytes altered or cut.
                let der: rind::DerSignature = ours.try_sign(&msg).unwrap();
                let der_bytes = der.as_bytes().to_vec();
                for at in 0..der_bytes.len() {
                    let mut bad = der_bytes.clone();
                    bad[at] ^= 0x01;
                    if let Ok(bad) = rind::DerSignature::from_bytes(&bad) {
                        assert!(
                            ours.verifying_key().verify(&msg, &bad).is_err(),
                            "der byte {at}"
                        );
                        assert!(
                            theirs.verifying_key().verify(&msg, &bad).is_err(),
                            "der byte {at}"
                        );
                    }
                }
                for cut in [0, 1, 2, der_bytes.len() - 1] {
                    assert!(rind::DerSignature::from_bytes(&der_bytes[..cut]).is_err());
                }
            }

            #[test]
            fn malformed_scalars_are_refused_by_both() {
                use ::$theirs::elliptic_curve::Curve;
                // The order's `Uint` is padded to whole limbs (72 bytes for P-521).
                let wide = <::$theirs::$curve as Curve>::ORDER.to_be_bytes();
                let (pad, order) = wide.as_slice().split_at(wide.len() - SCALAR_LEN);
                assert!(pad.iter().all(|b| *b == 0));
                let order = order.to_vec();
                for (what, bad) in [
                    ("zero", vec![0u8; SCALAR_LEN]),
                    ("n", order.clone()),
                    ("n + 1", add_small(&order, 1)),
                    ("all ones", vec![0xff; SCALAR_LEN]),
                ] {
                    assert!(rind::SigningKey::from_slice(&bad).is_err(), "{what}: ours");
                    assert!(rc::SigningKey::from_slice(&bad).is_err(), "{what}: theirs");
                }
                // n - 1 is the largest valid scalar, for both.
                let largest = add_small(&order, -1);
                let ours = rind::SigningKey::from_slice(&largest).unwrap();
                let theirs = rc::SigningKey::from_slice(&largest).unwrap();
                assert_eq!(
                    ours.verifying_key().to_sec1_bytes().as_ref(),
                    theirs.verifying_key().to_sec1_point(false).as_bytes()
                );
                // A scalar longer than the field, or empty.
                for len in [0usize, SCALAR_LEN + 1, 2 * SCALAR_LEN] {
                    assert!(
                        rind::SigningKey::from_slice(&vec![1u8; len]).is_err(),
                        "{len}"
                    );
                }
                // Both left-pad a shorter scalar from 24 bytes, and refuse 23.
                assert!(rind::SigningKey::from_slice(&[1u8; 23]).is_err());
                assert!(rc::SigningKey::from_slice(&[1u8; 23]).is_err());
                for len in [24, SCALAR_LEN - 1] {
                    let short = vec![0x5au8; len];
                    let ours = rind::SigningKey::from_slice(&short).unwrap();
                    let theirs = rc::SigningKey::from_slice(&short).unwrap();
                    assert_eq!(
                        ours.to_bytes().as_slice(),
                        theirs.to_bytes().as_slice(),
                        "{len}"
                    );
                    assert_eq!(
                        ours.verifying_key().to_sec1_bytes().as_ref(),
                        theirs.verifying_key().to_sec1_point(false).as_bytes(),
                        "{len}"
                    );
                }
            }

            #[test]
            fn malformed_points_are_refused_by_both() {
                let mut rng = Xorshift(0x1234_5678);
                let key = rind::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                let point = key.verifying_key().to_sec1_bytes().to_vec();
                assert!(rind::VerifyingKey::from_sec1_bytes(&point).is_ok());
                assert!(rc::VerifyingKey::from_sec1_bytes(&point).is_ok());
                // Off the curve (y changed), a bad tag, the point at infinity, truncated.
                let mut off_curve = point.clone();
                *off_curve.last_mut().unwrap() ^= 1;
                let mut bad_tag = point.clone();
                bad_tag[0] = 0x05;
                let mut hybrid = point.clone();
                hybrid[0] = 0x06 | (point[point.len() - 1] & 1);
                let mut other_hybrid = hybrid.clone();
                other_hybrid[0] ^= 1;
                for (what, bad) in [
                    ("off the curve", off_curve),
                    ("bad tag", bad_tag),
                    ("hybrid", hybrid),
                    ("hybrid, other parity", other_hybrid),
                    ("infinity", vec![0u8]),
                    ("empty", vec![]),
                    ("truncated", point[..point.len() - 1].to_vec()),
                    ("extended", [point.as_slice(), &[0]].concat()),
                ] {
                    assert!(
                        rind::VerifyingKey::from_sec1_bytes(&bad).is_err(),
                        "{what}: ours"
                    );
                    assert!(
                        rc::VerifyingKey::from_sec1_bytes(&bad).is_err(),
                        "{what}: theirs"
                    );
                }
            }

            /// A compressed SEC1 point loads as RustCrypto's `from_sec1_bytes`
            /// loads it: the same key as its uncompressed form, verifying
            /// RustCrypto's signatures; the other parity is another key, and an
            /// x at or above the field's prime is refused by both.
            #[test]
            fn compressed_points_load_as_rustcrypto_does() {
                let mut rng = Xorshift(0x0bad_cafe);
                for _ in 0..8 {
                    let secret = scalar(&mut rng);
                    let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                    let compressed = theirs.verifying_key().to_sec1_point(true);
                    let compressed = compressed.as_bytes();
                    let uncompressed = theirs.verifying_key().to_sec1_point(false);
                    assert_eq!(compressed.len(), 1 + SCALAR_LEN);
                    let ours = rind::VerifyingKey::from_sec1_bytes(compressed).unwrap();
                    assert_eq!(ours.to_sec1_bytes().as_ref(), uncompressed.as_bytes());
                    assert_eq!(
                        ours,
                        rind::VerifyingKey::from_sec1_bytes(uncompressed.as_bytes()).unwrap()
                    );
                    let msg = rng.vec(100);
                    let fixed: rc::Signature = theirs.sign(&msg);
                    let der: rc::DerSignature = theirs.sign(&msg);
                    ours.verify(&msg, &fixed).unwrap();
                    ours.verify(&msg, &der).unwrap();

                    // The other parity is the negated point: a valid key for
                    // both, which the signature does not verify under.
                    let mut flipped = compressed.to_vec();
                    flipped[0] ^= 1;
                    let other = rind::VerifyingKey::from_sec1_bytes(&flipped).unwrap();
                    assert!(rc::VerifyingKey::from_sec1_bytes(&flipped).is_ok());
                    assert_ne!(other, ours);
                    assert!(other.verify(&msg, &fixed).is_err());
                }
                // x = 2^(8 * len) - 1 is at or above every curve's prime.
                let mut too_big = vec![0xffu8; 1 + SCALAR_LEN];
                too_big[0] = 0x02;
                assert!(rind::VerifyingKey::from_sec1_bytes(&too_big).is_err());
                assert!(rc::VerifyingKey::from_sec1_bytes(&too_big).is_err());
            }

            /// A compact SEC1 point, `0x05 || x`, loads as RustCrypto's
            /// `from_sec1_bytes` loads it: the point at x with the smaller y,
            /// which over these keys is sometimes the key's own point and
            /// sometimes its negation.
            #[test]
            fn compact_points_load_as_rustcrypto_does() {
                let mut rng = Xorshift(0x0c0f_fee5);
                for _ in 0..16 {
                    let theirs = rc::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                    let uncompressed = theirs.verifying_key().to_sec1_point(false);
                    let x = &uncompressed.as_bytes()[1..1 + SCALAR_LEN];
                    let compact = [&[0x05], x].concat();
                    let expected = rc::VerifyingKey::from_sec1_bytes(&compact).unwrap();
                    let ours = rind::VerifyingKey::from_sec1_bytes(&compact).unwrap();
                    assert_eq!(
                        ours.to_sec1_bytes().as_ref(),
                        expected.to_sec1_point(false).as_bytes()
                    );
                }
                let mut too_big = vec![0xffu8; 1 + SCALAR_LEN];
                too_big[0] = 0x05;
                assert!(rind::VerifyingKey::from_sec1_bytes(&too_big).is_err());
                assert!(rc::VerifyingKey::from_sec1_bytes(&too_big).is_err());
            }

            #[test]
            fn a_generic_function_runs_on_rind() {
                fn sign_verify<K, S>(key: &K, verifying: &impl Verifier<S>, msg: &[u8])
                where
                    K: Signer<S>,
                {
                    let signature = key.sign(msg);
                    verifying.verify(msg, &signature).unwrap();
                }
                let mut secret = vec![0x11; SCALAR_LEN];
                secret[0] = 0;
                let key = rind::SigningKey::from_slice(&secret).unwrap();
                sign_verify::<_, rind::Signature>(
                    &key,
                    key.verifying_key(),
                    b"generic over Signer",
                );
                sign_verify::<_, rind::DerSignature>(
                    &key,
                    key.verifying_key(),
                    b"generic over Signer",
                );
            }
        }
    };
}

curve_tests!(p256, p256, p256, NistP256, 32);
curve_tests!(p384, p384, p384, NistP384, 48);
curve_tests!(p521, p521, p521, NistP521, 66);

/// A clone is the same key: equal to the original, with the same scalar and
/// public key, and a different scalar is not equal.
#[test]
fn a_clone_is_the_same_key() {
    use rind_signature::p256::ecdsa::SigningKey;
    let ours = SigningKey::from_slice(&[0x17; 32]).unwrap();
    let clone = ours.clone();
    assert!(clone == ours);
    assert_eq!(clone.to_bytes(), ours.to_bytes());
    assert_eq!(clone.verifying_key(), ours.verifying_key());
    let signature: rind_signature::p256::ecdsa::Signature = clone.sign(b"clone");
    ours.verifying_key().verify(b"clone", &signature).unwrap();
    assert!(SigningKey::from_slice(&[0x18; 32]).unwrap() != ours);
}
