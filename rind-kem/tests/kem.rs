//! Every ML-KEM set here against RustCrypto's `ml-kem`: the same keys from a
//! seed, the same ciphertext and secret from the same randomness, each
//! decapsulating the other's ciphertext, the same implicit-rejection secret
//! for an altered ciphertext, whether decapsulation keys compare equal, and
//! refusal of ciphertexts of the wrong length and encapsulation keys that fail
//! FIPS 203's modulus check.

use core::convert::Infallible;
use std::io::{Error, ErrorKind};

use kem::common::rand_core::{CryptoRng, TryCryptoRng, TryRng};
use kem::{
    Ciphertext, Decapsulate, Decapsulator, Encapsulate, Generate, Kem, KeyExport, KeyInit,
    SharedKey, TryKeyInit,
};

/// A deterministic random source whose output depends on each request size.
#[derive(Clone)]
struct Xorshift(u64);

impl TryRng for Xorshift {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.try_next_u64()? as u32)
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        Ok(self.0)
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0 ^= dst.len() as u64;
        for byte in dst {
            *byte = (self.try_next_u64()? >> 24) as u8;
        }
        Ok(())
    }
}

impl TryCryptoRng for Xorshift {}

struct FailingRng;

impl TryRng for FailingRng {
    type Error = Error;

    fn try_next_u32(&mut self) -> Result<u32, Error> {
        Err(ErrorKind::Other.into())
    }

    fn try_next_u64(&mut self) -> Result<u64, Error> {
        Err(ErrorKind::Other.into())
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Error> {
        dst.fill(7);
        Err(ErrorKind::Other.into())
    }
}

impl TryCryptoRng for FailingRng {}

fn compare<Ours, Theirs>(seed: u64)
where
    Ours: Kem,
    Theirs: Kem,
    Ours::DecapsulationKey: KeyInit + KeyExport + Decapsulate,
    Theirs::DecapsulationKey: KeyInit + KeyExport + Decapsulate,
{
    let mut rng = Xorshift(seed);
    for round in 0..8 {
        // The same keys from one seed, and the seed back.
        let mut key_seed = [0u8; 64];
        rng.try_fill_bytes(&mut key_seed).unwrap();
        let ours = Ours::DecapsulationKey::new_from_slice(&key_seed).unwrap();
        let theirs = Theirs::DecapsulationKey::new_from_slice(&key_seed).unwrap();
        assert_eq!(ours.to_bytes().as_slice(), key_seed, "round {round}");
        let ek = ours.encapsulation_key().to_bytes();
        assert_eq!(
            ek.as_slice(),
            theirs.encapsulation_key().to_bytes().as_slice()
        );

        // The same ciphertext and secret from the same 32 random bytes.
        let (ours_c, ours_k) = ours
            .encapsulation_key()
            .encapsulate_with_rng(&mut rng.clone());
        let (theirs_c, theirs_k) = theirs
            .encapsulation_key()
            .encapsulate_with_rng(&mut rng.clone());
        assert_eq!(ours_c.as_slice(), theirs_c.as_slice());
        assert_eq!(ours_k.as_slice(), theirs_k.as_slice());
        rng.try_fill_bytes(&mut [0; 32]).unwrap();

        // Each decapsulates the other's ciphertext.
        let (c, k) = ours.encapsulation_key().encapsulate_with_rng(&mut rng);
        let c_theirs = c.as_slice().try_into().unwrap();
        assert_eq!(theirs.decapsulate(&c_theirs).as_slice(), k.as_slice());
        let (c, k) = theirs.encapsulation_key().encapsulate_with_rng(&mut rng);
        let c_ours = c.as_slice().try_into().unwrap();
        assert_eq!(ours.decapsulate(&c_ours).as_slice(), k.as_slice());

        // Both give FIPS 203's implicit-rejection secret for an altered
        // ciphertext of the right length.
        let mut altered = c.as_slice().to_vec();
        let at = round * 37 % altered.len();
        altered[at] ^= 1 << (round % 8);
        let ours_rejected = ours.decapsulate(&altered.as_slice().try_into().unwrap());
        let theirs_rejected = theirs.decapsulate(&altered.as_slice().try_into().unwrap());
        assert_eq!(ours_rejected.as_slice(), theirs_rejected.as_slice());
        assert_ne!(ours_rejected.as_slice(), k.as_slice());

        // Only a ciphertext of the wrong length is an error, for both.
        for len in [0, c.len() - 1, c.len() + 1] {
            let bytes = vec![0u8; len];
            assert!(ours.decapsulate_slice(&bytes).is_err(), "{len}");
            assert!(theirs.decapsulate_slice(&bytes).is_err(), "{len}");
        }
    }
}

/// An encapsulation key whose first coefficient is `q` or more fails FIPS
/// 203's modulus check, in both crates; the key it came from loads in both.
fn refuse_malformed_key<Ours, Theirs>()
where
    Ours: Kem,
    Theirs: Kem,
    Ours::DecapsulationKey: KeyInit,
{
    let dk = Ours::DecapsulationKey::new_from_slice(&[7; 64]).unwrap();
    let good = dk.encapsulation_key().to_bytes();
    assert!(Ours::EncapsulationKey::new_from_slice(good.as_slice()).is_ok());
    assert!(Theirs::EncapsulationKey::new_from_slice(good.as_slice()).is_ok());
    let mut bad = good.as_slice().to_vec();
    // The first 12-bit coefficient is 0xfff, above q = 3329.
    bad[0] = 0xff;
    bad[1] |= 0x0f;
    assert!(Ours::EncapsulationKey::new_from_slice(&bad).is_err());
    assert!(Theirs::EncapsulationKey::new_from_slice(&bad).is_err());
    // And the wrong length.
    let short = &good.as_slice()[1..];
    assert!(Ours::EncapsulationKey::new_from_slice(short).is_err());
    assert!(Theirs::EncapsulationKey::new_from_slice(short).is_err());
}

/// Match `ml-kem` even when the RNG's output depends on how it is called.
fn generate_draws_the_seed<Ours: Kem, Theirs: Kem>()
where
    Ours::DecapsulationKey: KeyInit + KeyExport,
    Theirs::DecapsulationKey: KeyExport,
{
    assert!(matches!(
        Ours::DecapsulationKey::try_generate_from_rng(&mut FailingRng),
        Err(err) if err.kind() == ErrorKind::Other
    ));
    let rng = Xorshift(99);
    let generated = Ours::DecapsulationKey::generate_from_rng(&mut rng.clone());
    let upstream = Theirs::DecapsulationKey::generate_from_rng(&mut rng.clone());
    let seed = upstream.to_bytes();
    assert_eq!(generated.to_bytes().as_slice(), seed.as_slice());
    assert_eq!(
        generated.encapsulation_key().to_bytes().as_slice(),
        Ours::DecapsulationKey::new_from_slice(seed.as_slice())
            .unwrap()
            .encapsulation_key()
            .to_bytes()
            .as_slice()
    );
}

fn compare_decapsulation_keys<Ours: Kem, Theirs: Kem>()
where
    Ours::DecapsulationKey: KeyInit + PartialEq,
    Theirs::DecapsulationKey: KeyInit + PartialEq,
{
    let seed = [7; 64];
    let ours = Ours::DecapsulationKey::new_from_slice(&seed).unwrap();
    let theirs = Theirs::DecapsulationKey::new_from_slice(&seed).unwrap();
    let mut other_d = seed;
    other_d[0] ^= 1;
    let mut other_z = seed;
    other_z[63] ^= 1;

    for (seed, equal) in [(seed, true), (other_d, false), (other_z, false)] {
        let ours_peer = Ours::DecapsulationKey::new_from_slice(&seed).unwrap();
        let theirs_peer = Theirs::DecapsulationKey::new_from_slice(&seed).unwrap();
        let upstream_equal = theirs == theirs_peer;
        assert_eq!(upstream_equal, equal);
        assert_eq!(ours == ours_peer, upstream_equal);
    }
}

fn encapsulate<E: Encapsulate>(
    key: &E,
    rng: &mut impl CryptoRng,
) -> (Ciphertext<E::Kem>, SharedKey<E::Kem>) {
    key.encapsulate_with_rng(rng)
}

fn decapsulate<D: Decapsulate>(key: &D, ct: &Ciphertext<D::Kem>) -> SharedKey<D::Kem> {
    key.decapsulate(ct)
}

fn generic_roundtrip<K: Kem>()
where
    K::DecapsulationKey: Decapsulate,
{
    let mut rng = Xorshift(5);
    let (dk, ek) = K::generate_keypair_from_rng(&mut rng);
    let (c, k) = encapsulate(&ek, &mut rng);
    assert_eq!(decapsulate(&dk, &c).as_slice(), k.as_slice());
    assert!(dk.encapsulation_key() == &ek);
}

fn compare_system_random<Ours: Kem, Theirs: Kem>()
where
    Ours::DecapsulationKey: KeyExport + Decapsulate,
    Theirs::DecapsulationKey: KeyInit + Decapsulate,
{
    let (ours, ek) = Ours::generate_keypair();
    let theirs = Theirs::DecapsulationKey::new_from_slice(ours.to_bytes().as_slice()).unwrap();
    assert_eq!(
        ek.to_bytes().as_slice(),
        theirs.encapsulation_key().to_bytes().as_slice()
    );

    let (ct, secret) = ek.encapsulate();
    let peer_ct = ct.as_slice().try_into().unwrap();
    assert_eq!(theirs.decapsulate(&peer_ct).as_slice(), secret.as_slice());
    let (ct, secret) = theirs.encapsulation_key().encapsulate();
    let peer_ct = ct.as_slice().try_into().unwrap();
    assert_eq!(ours.decapsulate(&peer_ct).as_slice(), secret.as_slice());
}

#[test]
fn ml_kem_512() {
    compare::<rind_kem::MlKem512, ml_kem::MlKem512>(1);
    compare_system_random::<rind_kem::MlKem512, ml_kem::MlKem512>();
    refuse_malformed_key::<rind_kem::MlKem512, ml_kem::MlKem512>();
    generate_draws_the_seed::<rind_kem::MlKem512, ml_kem::MlKem512>();
    compare_decapsulation_keys::<rind_kem::MlKem512, ml_kem::MlKem512>();
    generic_roundtrip::<rind_kem::MlKem512>();
}

#[test]
fn ml_kem_768() {
    compare::<rind_kem::MlKem768, ml_kem::MlKem768>(2);
    compare_system_random::<rind_kem::MlKem768, ml_kem::MlKem768>();
    refuse_malformed_key::<rind_kem::MlKem768, ml_kem::MlKem768>();
    generate_draws_the_seed::<rind_kem::MlKem768, ml_kem::MlKem768>();
    compare_decapsulation_keys::<rind_kem::MlKem768, ml_kem::MlKem768>();
    generic_roundtrip::<rind_kem::MlKem768>();
}

#[test]
fn ml_kem_1024() {
    compare::<rind_kem::MlKem1024, ml_kem::MlKem1024>(3);
    compare_system_random::<rind_kem::MlKem1024, ml_kem::MlKem1024>();
    refuse_malformed_key::<rind_kem::MlKem1024, ml_kem::MlKem1024>();
    generate_draws_the_seed::<rind_kem::MlKem1024, ml_kem::MlKem1024>();
    compare_decapsulation_keys::<rind_kem::MlKem1024, ml_kem::MlKem1024>();
    generic_roundtrip::<rind_kem::MlKem1024>();
}

/// The aliases name the same types `ml-kem`'s modules do.
#[test]
fn aliases() {
    let dk = rind_kem::ml_kem_768::DecapsulationKey::new_from_slice(&[1; 64]).unwrap();
    let ek: &rind_kem::ml_kem_768::EncapsulationKey = dk.encapsulation_key();
    let (c, _): (rind_kem::ml_kem_768::Ciphertext, _) = ek.encapsulate_with_rng(&mut Xorshift(8));
    assert_eq!(c.len(), 1088);
    assert!(format!("{dk:?}").starts_with("DecapsulationKey"));
    assert!(format!("{ek:?}").starts_with("EncapsulationKey"));
}
