// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! PBKDF2 (Password-Based Key Derivation Function 2).
//!
//! PBKDF2 is standardized in [RFC 8018](https://datatracker.ietf.org/doc/html/rfc8018#section-5.2).

use core::fmt;
use core::num::NonZeroU32;

use super::digest::Digest;
use super::hash::Sha256State;
use super::hmac;
use crate::Error;
use crate::low::{Entry, Sha256Pbkdf2, Zeroable, ZeroableRef, ct, ct_equal, zeroise_value};
use crate::mid::pbkdf2_vg;

/// A PBKDF2 algorithm, chosen by one of this module's constants.
pub struct Algorithm {
    hmac: &'static hmac::Algorithm,
    vg: pbkdf2_vg::Algorithm,
    // The rounds after each block's first on a routine of their own, where
    // the hash has one, reached only from here so a binary that never names
    // the algorithm links none of it.
    rounds: Option<Rounds>,
}

/// `Rind::block`'s rounds after the first, `t` from the first round's `u`,
/// on a routine for one hash, given the proof the CPU runs it; `None` if the
/// key is not for that hash, which `Secret::new` never pairs.
type Rounds = fn(Sha256Pbkdf2, &hmac::Key, &Digest, NonZeroU32) -> Option<Digest>;

// PBKDF2-HMAC-SHA256's rounds on their own routine.
fn sha256_rounds(
    routine: Sha256Pbkdf2,
    key: &hmac::Key,
    u: &Digest,
    rounds: NonZeroU32,
) -> Option<Digest> {
    let (inner, outer) = key.sha256_states()?;
    Some(Sha256State::pbkdf2_rounds(routine, inner, outer, u, rounds))
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Algorithm").field(self.hmac).finish()
    }
}

/// PBKDF2-HMAC-SHA1, for legacy formats only.
///
/// PBKDF2 does not rely on SHA-1's broken collision resistance, and formats
/// such as WPA2 and older PKCS#12 files still require it.
pub static PBKDF2_HMAC_SHA1: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA1,
    vg: pbkdf2_vg::Algorithm::Sha1,
    rounds: None,
};

/// PBKDF2-HMAC-SHA256.
pub static PBKDF2_HMAC_SHA256: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA256,
    vg: pbkdf2_vg::Algorithm::Sha256,
    rounds: Some(sha256_rounds),
};

/// PBKDF2-HMAC-SHA384.
pub static PBKDF2_HMAC_SHA384: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA384,
    vg: pbkdf2_vg::Algorithm::Sha384,
    rounds: None,
};

/// PBKDF2-HMAC-SHA512.
pub static PBKDF2_HMAC_SHA512: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA512,
    vg: pbkdf2_vg::Algorithm::Sha512,
    rounds: None,
};

/// A secret, such as a password, keyed once for every salt it derives with; wiped on drop.
pub struct Secret(Keyed);

// All-zero is the `Rind` variant with an all-zero `hmac::Key`, which that
// type allows, and no rounds routine, as `Vg`'s fields allow.
#[repr(u8)]
enum Keyed {
    // rind's loop over its HMAC, keyed once.
    Rind(Rind),
    // pyca/verified-garbage's routine, where this CPU runs it and it
    // measured faster: see `mid::pbkdf2_vg`. The algorithm is for `Debug`.
    Vg(ZeroableRef<hmac::Algorithm>, pbkdf2_vg::Key),
}

impl Zeroable for Secret {}

// Wipes the keys, the discriminant, and the space a smaller variant leaves
// unused.
impl Drop for Secret {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let algorithm = match &self.0 {
            Keyed::Rind(rind) => rind.key.id(),
            Keyed::Vg(algorithm, _) => algorithm.get().id(),
        };
        f.debug_struct("Secret")
            .field("algorithm", &algorithm)
            .finish_non_exhaustive()
    }
}

impl Secret {
    /// Keys `algorithm` with `secret`, which may be any length.
    pub fn new(algorithm: &'static Algorithm, secret: &[u8]) -> Self {
        Self(match pbkdf2_vg::Key::new(algorithm.vg, secret) {
            Some(key) => Keyed::Vg(ZeroableRef::new(algorithm.hmac), key),
            None => Keyed::Rind(Rind::new(algorithm, secret)),
        })
    }

    /// Fills `out` with the key derived from `salt` over `iterations` rounds.
    ///
    /// Each hash length of `out` costs another `iterations` rounds, which
    /// slows the defender but not an attacker, who needs only the first, so
    /// expand one hash's length with HKDF for more. The cost is linear in
    /// `iterations`, so cap any taken from untrusted input, such as PBES2 or
    /// PKCS#12 parameters.
    ///
    /// Fails with [`Error::WrongLength`], leaving `out` unchanged, if `out`
    /// is empty or longer than PBKDF2 allows.
    pub fn derive(&self, iterations: NonZeroU32, salt: &[u8], out: &mut [u8]) -> Result<(), Error> {
        match &self.0 {
            Keyed::Rind(rind) => rind.derive(iterations, salt, out),
            Keyed::Vg(_, vg) => vg.derive(iterations, salt, out),
        }
    }

    /// Checks in constant time that `previously_derived` is what [`Secret::derive`] makes for `salt` and `iterations`.
    ///
    /// The key derived is as long as `previously_derived`. Fails with
    /// [`Error::WrongLength`] if that is shorter than the HMAC output or
    /// longer than PBKDF2 allows, and with [`Error::BadSignature`] if the keys
    /// differ. A truncated stored value is refused because it is easier to
    /// match.
    pub fn verify(
        &self,
        iterations: NonZeroU32,
        salt: &[u8],
        previously_derived: &[u8],
    ) -> Result<(), Error> {
        match &self.0 {
            Keyed::Rind(rind) => rind.verify(iterations, salt, previously_derived),
            Keyed::Vg(_, vg) => vg.verify(iterations, salt, previously_derived),
        }
    }
}

// rind's loop over its HMAC, keyed once, with the rounds after each block's
// first on the algorithm's own routine where this CPU runs one.
struct Rind {
    key: hmac::Key,
    rounds: Option<(Sha256Pbkdf2, Rounds)>,
}

impl Rind {
    fn new(algorithm: &'static Algorithm, secret: &[u8]) -> Self {
        Self {
            key: hmac::Key::new(algorithm.hmac, secret),
            rounds: Sha256Pbkdf2::new().zip(algorithm.rounds),
        }
    }

    // `Secret::derive`.
    fn derive(&self, iterations: NonZeroU32, salt: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        self.check_len(out.len())?;
        let salted = self.salted(salt);
        let hash_len = self.key.algorithm().tag_len();
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "offset < out.len() from the range, so len <= out.len() - offset and len <= hash_len"
        )]
        for (index, offset) in (1..=u32::MAX).zip((0..out.len()).step_by(hash_len)) {
            let block = self.block(&salted, iterations, index);
            let len = hash_len.min(out.len() - offset);
            out[offset..offset + len].copy_from_slice(&block.as_ref()[..len]);
        }
        Ok(())
    }

    // `Secret::verify`.
    fn verify(
        &self,
        iterations: NonZeroU32,
        salt: &[u8],
        previously_derived: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        if previously_derived.len() < self.key.algorithm().tag_len() {
            return Err(Error::WrongLength);
        }
        self.check_len(previously_derived.len())?;
        // Block by block, so verifying needs no buffer as long as the key.
        let salted = self.salted(salt);
        let hash_len = self.key.algorithm().tag_len();
        let mut equal = true;
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "offset < previously_derived.len() from the range, so len fits both slices"
        )]
        for (index, offset) in (1..=u32::MAX).zip((0..previously_derived.len()).step_by(hash_len)) {
            let block = self.block(&salted, iterations, index);
            let len = hash_len.min(previously_derived.len() - offset);
            equal &= ct_equal(
                &block.as_ref()[..len],
                &previously_derived[offset..offset + len],
            );
        }
        match ct::into_public(equal) {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }

    // RFC 8018 numbers blocks with a 32-bit counter starting at 1.
    fn check_len(&self, len: usize) -> Result<(), Error> {
        let blocks = len.div_ceil(self.key.algorithm().tag_len());
        if blocks == 0 || blocks > u32::MAX as usize {
            Err(Error::WrongLength)
        } else {
            Ok(())
        }
    }

    // The secret's HMAC with the salt absorbed, which begins every block's
    // first message.
    fn salted(&self, salt: &[u8]) -> hmac::Streaming {
        let mut salted = self.key.start();
        salted.update(salt);
        salted
    }

    // RFC 8018's block `index` of the key, `T_index`, from `salted`.
    //
    // A function each caller loops over, rather than one loop handing each
    // block to a closure, which Aeneas mistranslates when it captures `&mut`.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the zip it suggests"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "sum is a digest of the key's hash, u another, so sum.len() = u.len() and i < sum.len()"
    )]
    fn block(&self, salted: &hmac::Streaming, iterations: NonZeroU32, index: u32) -> Digest {
        let mut ctx = salted.clone();
        ctx.update(&index.to_be_bytes());
        let mut u = ctx.finish();
        if let Some(t) = self.rounds(&u, iterations) {
            return t;
        }
        let mut t = u;
        for _ in 1..iterations.get() {
            u = self.key.tag(u.as_ref());
            // Indexes rather than zipping `iter_mut`, which Aeneas cannot
            // translate; slicing `u` to `t`'s length elides the bounds checks.
            let sum = t.as_mut();
            let next = &u.as_ref()[..sum.len()];
            for i in 0..sum.len() {
                sum[i] ^= next[i];
            }
        }
        t
    }
    // `block`'s rounds after the first, `t` from the first round's `u`, on
    // the algorithm's own routine, where it runs and there are any.
    fn rounds(&self, u: &Digest, iterations: NonZeroU32) -> Option<Digest> {
        let (routine, rounds) = self.rounds?;
        let more = NonZeroU32::new(iterations.get().wrapping_sub(1))?;
        rounds(routine, &self.key, u, more)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    const ONE: NonZeroU32 = NonZeroU32::MIN;

    static ALGORITHMS: [&Algorithm; 4] = [
        &PBKDF2_HMAC_SHA1,
        &PBKDF2_HMAC_SHA256,
        &PBKDF2_HMAC_SHA384,
        &PBKDF2_HMAC_SHA512,
    ];

    // `secret` keyed on rind's loop over its HMAC, first, then on
    // PBKDF2-HMAC-SHA256's own rounds and VG's routine where they run.
    fn secrets(algorithm: &'static Algorithm, secret: &[u8]) -> Vec<Secret> {
        let rind = Secret(Keyed::Rind(Rind {
            key: hmac::Key::new(algorithm.hmac, secret),
            rounds: None,
        }));
        let rounds = Rind::new(algorithm, secret);
        let rounds = rounds.rounds.is_some().then(|| Secret(Keyed::Rind(rounds)));
        let vg = pbkdf2_vg::Key::new(algorithm.vg, secret)
            .map(|key| Secret(Keyed::Vg(ZeroableRef::new(algorithm.hmac), key)));
        [Some(rind), rounds, vg].into_iter().flatten().collect()
    }

    // PBKDF2-HMAC-SHA256's own rounds, where they run, against rind's loop
    // over many rounds, one block and a partial second, where `vg_matches_rind`
    // covers the lengths over a few.
    #[test]
    fn sha256_rounds_match_loop() {
        if Sha256Pbkdf2::new().is_none() {
            crate::test::skipped("needs a PBKDF2-HMAC-SHA256 routine");
            return;
        }
        for iterations in [2, 3, 1000, 4097] {
            let iterations = NonZeroU32::new(iterations).unwrap();
            let [rind, rounds, ..] = &secrets(&PBKDF2_HMAC_SHA256, b"password")[..] else {
                unreachable!()
            };
            assert!(matches!(&rounds.0, Keyed::Rind(r) if r.rounds.is_some()));
            let (mut wanted, mut got) = ([0u8; 40], [0u8; 40]);
            rind.derive(iterations, b"salt", &mut wanted).unwrap();
            rounds.derive(iterations, b"salt", &mut got).unwrap();
            assert_eq!(got, wanted, "{iterations} iterations");
            assert_eq!(rounds.verify(iterations, b"salt", &wanted), Ok(()));
        }
    }

    fn check_len(secret: &Secret, len: usize) -> Result<(), Error> {
        match &secret.0 {
            Keyed::Rind(rind) => rind.check_len(len),
            Keyed::Vg(_, vg) => vg.check_len(len),
        }
    }

    #[test]
    fn lengths() {
        for algorithm in ALGORITHMS {
            for secret in secrets(algorithm, b"password") {
                assert_eq!(
                    secret.derive(ONE, b"salt", &mut []),
                    Err(Error::WrongLength)
                );

                // Derive takes any non-empty length, but verify refuses a
                // stored key shorter than the HMAC output, even a true prefix.
                let hash_len = algorithm.hmac.tag_len();
                let mut key = vec![0u8; hash_len + 1];
                secret.derive(ONE, b"salt", &mut key).unwrap();
                assert_eq!(secret.verify(ONE, b"salt", &[]), Err(Error::WrongLength));
                assert_eq!(
                    secret.verify(ONE, b"salt", &key[..hash_len - 1]),
                    Err(Error::WrongLength)
                );
                assert_eq!(secret.verify(ONE, b"salt", &key[..hash_len]), Ok(()));
                assert_eq!(secret.verify(ONE, b"salt", &key), Ok(()));

                // RFC 8018's 32-bit block counter bounds the length, which
                // only the check can reach without allocating it. On a 32-bit
                // target no length reaches it.
                match (u32::MAX as usize).checked_mul(hash_len) {
                    Some(most) => {
                        assert_eq!(check_len(&secret, most), Ok(()));
                        assert_eq!(check_len(&secret, most + 1), Err(Error::WrongLength));
                    }
                    None => assert_eq!(check_len(&secret, usize::MAX), Ok(())),
                }
            }
        }
    }

    #[test]
    fn verify_checks_every_byte() {
        // Two whole SHA-256 blocks and a partial third, so a flip in any
        // block, including the partial one, must be caught.
        let iterations = NonZeroU32::new(3).unwrap();
        for secret in secrets(&PBKDF2_HMAC_SHA256, b"password") {
            let mut key = [0u8; 70];
            secret.derive(iterations, b"salt", &mut key).unwrap();
            assert_eq!(secret.verify(iterations, b"salt", &key), Ok(()));

            for i in 0..key.len() {
                let mut wrong = key;
                wrong[i] ^= 1;
                assert_eq!(
                    secret.verify(iterations, b"salt", &wrong),
                    Err(Error::BadSignature)
                );
            }
            let other = NonZeroU32::new(4).unwrap();
            assert_eq!(
                secret.verify(other, b"salt", &key),
                Err(Error::BadSignature)
            );
            assert_eq!(
                secret.verify(iterations, b"pepper", &key),
                Err(Error::BadSignature)
            );
        }
    }

    #[test]
    fn vg_matches_rind() {
        // VG's routine keys HMAC itself, and PBKDF2-HMAC-SHA256's own rounds
        // take HMAC's keyed states, so this crosses every length of secret
        // around HMAC's block, where rind passes it whole or hashed, with
        // salts and outputs around a block and a hash length.
        for algorithm in ALGORITHMS {
            let block = match algorithm.hmac.tag_len() {
                20 | 32 => 64,
                _ => 128,
            };
            let hash_len = algorithm.hmac.tag_len();
            for secret_len in [0, 1, block - 1, block, block + 1, 3 * block] {
                let secret: Vec<u8> = (0..secret_len).map(|i| i as u8).collect();
                let [rind, rest @ ..] = &secrets(algorithm, &secret)[..] else {
                    unreachable!()
                };
                for salt_len in [0, 1, block - 5, block, 2 * block + 3] {
                    let salt = vec![0xa5; salt_len];
                    for out_len in [1, hash_len - 1, hash_len, hash_len + 1, 3 * hash_len + 5] {
                        for iterations in [1, 2, 7] {
                            let iterations = NonZeroU32::new(iterations).unwrap();
                            let mut wanted = vec![0u8; out_len];
                            rind.derive(iterations, &salt, &mut wanted).unwrap();
                            for vg in rest {
                                let mut got = vec![0u8; out_len];
                                vg.derive(iterations, &salt, &mut got).unwrap();
                                assert_eq!(got, wanted);
                                if out_len >= hash_len {
                                    assert_eq!(vg.verify(iterations, &salt, &wanted), Ok(()));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn secret_password() {
        // Under `admin/ctgrind`, nothing may branch on or index by the
        // password or anything derived from it, until the derived key or
        // verify's answer is declassified. Passwords longer than a block are
        // hashed first.
        let iterations = NonZeroU32::new(3).unwrap();
        for algorithm in ALGORITHMS {
            for password_len in [16, 200] {
                let password = vec![0x5a; password_len];
                let mut wanted = [0u8; 100];
                Secret::new(algorithm, &password)
                    .derive(iterations, b"salt", &mut wanted)
                    .unwrap();

                ct::secret_slice(&password);
                for secret in secrets(algorithm, &password) {
                    let mut got = [0u8; 100];
                    secret.derive(iterations, b"salt", &mut got).unwrap();
                    ct::public_slice(&got);
                    assert_eq!(got, wanted);
                    assert_eq!(secret.verify(iterations, b"salt", &wanted), Ok(()));
                }
            }
        }
    }

    // What valgrind hides, for `admin/ct-sde`: PBKDF2-HMAC-SHA256's own
    // rounds on the SHA extensions, with a password from the seed, short and
    // hashed first, over three iterations, so the loop runs twice, deriving
    // and verifying a key of a block and a partial second. Its name's `hmac`
    // picks Arrow Lake, which has the SHA extensions.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_pbkdf2_hmac_sha256() {
        use crate::low::ct_sde;

        let seed = ct_sde::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let iterations = NonZeroU32::new(3).unwrap();
        for password_len in [16, 200] {
            let password = bytes(password_len);
            let secret = ct_sde::traced(|| Secret::new(&PBKDF2_HMAC_SHA256, &password));
            assert!(
                matches!(&secret.0, Keyed::Rind(rind) if rind.rounds.is_some()),
                "PBKDF2-HMAC-SHA256's own rounds"
            );
            let mut key = [0u8; 40];
            ct_sde::traced(|| secret.derive(iterations, b"salt", &mut key)).unwrap();
            ct_sde::traced(|| secret.verify(iterations, b"salt", &key)).unwrap();
        }
    }

    // What valgrind hides, for `admin/ct-qemu`: PBKDF2-HMAC-SHA384 and
    // PBKDF2-HMAC-SHA512 on VG's routine, which takes aarch64's SHA-512
    // instructions, which rind takes only with SHA3.
    #[cfg(rind_backend = "aarch64")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_pbkdf2() {
        use crate::low::ct_qemu;

        assert!(std::arch::is_aarch64_feature_detected!("sha3"), "SHA3");
        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let iterations = NonZeroU32::new(3).unwrap();
        for algorithm in [&PBKDF2_HMAC_SHA384, &PBKDF2_HMAC_SHA512] {
            for password_len in [16, 200] {
                let password = bytes(password_len);
                let secret = ct_qemu::traced(|| Secret::new(algorithm, &password));
                assert!(matches!(secret.0, Keyed::Vg(..)));
                let mut key = [0u8; 100];
                ct_qemu::traced(|| secret.derive(iterations, b"salt", &mut key)).unwrap();
                ct_qemu::traced(|| secret.verify(iterations, b"salt", &key)).unwrap();
            }
        }
    }
}
