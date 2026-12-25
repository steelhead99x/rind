use std::{hint::black_box, time::Instant};

fn time(name: &str, mut f: impl FnMut()) {
    let t = Instant::now();
    let mut n = 0u32;
    while t.elapsed().as_millis() < 50 { f(); n += 1; }
    let per = (n / 25).max(1); // about 2 ms a sample
    let mut s: Vec<f64> = (0..200).map(|_| { let t = Instant::now(); for _ in 0..per { f(); } t.elapsed().as_nanos() as f64 / per as f64 }).collect();
    s.sort_by(f64::total_cmp);
    println!("{name} {:.0} {:.0}", s[s.len() / 2], s[s.len() / 10]);
}

fn main() {
    let peer: [u8; 32] = *b"\xe6\xdb\x68\x67\x58\x30\x30\xdb\x35\x94\xc1\xa4\x24\xb1\x5f\x7c\x72\x66\x24\xec\x26\xb3\x35\x3b\x10\xa9\x03\xa6\xd0\xab\x1c\x4c";
    let msg = b"Test";
    #[cfg(not(feature = "aws-lc-rs"))]
    {
        use rind::agreement::{PrivateKey, X25519};
        use rind::ed25519::{KeyPair, PublicKey};
        time("x25519-keygen", || { black_box(PrivateKey::generate(&X25519).unwrap().public_key()); });
        time("x25519-ecdh", || { let k = PrivateKey::generate(&X25519).unwrap(); black_box(k.public_key()); black_box(k.agree(&peer).unwrap()); });
        let k = PrivateKey::from_scalar(&X25519, &[1; 32]).unwrap();
        time("x25519-stored", || { black_box(k.agree(black_box(&peer)).unwrap()); });
        time("ed25519-keygen", || { black_box(KeyPair::generate().unwrap().to_pkcs8()); });
        let k = KeyPair::generate().unwrap();
        time("ed25519-sign", || { black_box(k.sign(black_box(msg))); });
        let sig = k.sign(msg);
        let p = PublicKey::new(k.public_key().as_ref()).unwrap();
        time("ed25519-verify", || p.verify(black_box(msg), sig.as_ref()).unwrap());
        time("ed25519-load", || { black_box(PublicKey::new(black_box(k.public_key().as_ref())).unwrap()); });
    }
    #[cfg(feature = "aws-lc-rs")]
    {
        use aws_lc_rs::{agreement::*, rand::SystemRandom, signature::{ED25519, Ed25519KeyPair, KeyPair, ParsedPublicKey}};
        let rng = SystemRandom::new();
        time("x25519-keygen", || { black_box(PrivateKey::generate(&X25519).unwrap().compute_public_key().unwrap()); });
        time("x25519-ecdh", || { let k = EphemeralPrivateKey::generate(&X25519, &rng).unwrap(); black_box(k.compute_public_key().unwrap()); agree_ephemeral(k, UnparsedPublicKey::new(&X25519, &peer), (), |s| { black_box(s); Ok(()) }).unwrap(); });
        time("ed25519-keygen", || { black_box(Ed25519KeyPair::generate_pkcs8(&rng).unwrap()); });
        let k = Ed25519KeyPair::generate().unwrap();
        time("ed25519-sign", || { black_box(k.sign(black_box(msg))); });
        let sig = k.sign(msg);
        let p = ParsedPublicKey::new(&ED25519, k.public_key().as_ref()).unwrap();
        time("ed25519-verify", || p.verify_sig(black_box(msg), sig.as_ref()).unwrap());
    }
}
