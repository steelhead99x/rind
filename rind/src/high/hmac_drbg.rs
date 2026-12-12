// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::marker::PhantomData;

use super::digest::Digest;
use super::hash::Hash;
use super::hmac::HmacKey;
use crate::Error;
#[cfg(any(test, rind_fips))]
use crate::low::zeroise;
use crate::mid::rng::RandomSource;

/// SP 800-90A's HMAC_DRBG: the FIPS module's random generator.
#[cfg(any(test, rind_fips))]
pub(crate) struct HmacDrbg<H: Hash> {
    state: State<H>,
    reseed_counter: u64,
}

#[cfg(any(test, rind_fips))]
impl<H: Hash> HmacDrbg<H> {
    /// SP 800-90A section 10.1.2.3's instantiate.
    pub(crate) fn new(entropy_input: &[u8], nonce: &[u8], personalization_string: &[u8]) -> Self {
        // 5. reseed_counter = 1.
        Self {
            state: State::instantiate(entropy_input, nonce, personalization_string),
            reseed_counter: 1,
        }
    }

    /// SP 800-90A section 10.1.2.4's reseed.
    pub(crate) fn reseed(&mut self, entropy_input: &[u8], additional_input: &[u8]) {
        // 1. seed_material = entropy_input || additional_input.
        // 2. (Key, V) = HMAC_DRBG_Update (seed_material, Key, V).
        self.state.update(entropy_input, additional_input, &[]);
        // 3. reseed_counter = 1.
        self.reseed_counter = 1;
    }

    /// SP 800-90A section 10.1.2.5's generate, steps 2 to 7: the caller
    /// checks the reseed counter and bounds the request.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "reseed_counter counts calls, far below 2^64"
    )]
    pub(crate) fn generate(&mut self, out: &mut [u8], additional_input: &[u8]) {
        self.state.generate(out, additional_input);
        // 7. reseed_counter = reseed_counter + 1.
        self.reseed_counter += 1;
    }

    /// Wipes K and V, the secret state.
    pub(crate) fn zeroise(&mut self) {
        zeroise(self.state.k.as_mut());
        zeroise(self.state.v.as_mut());
    }
}

/// HMAC_DRBG's `Key` and `V` without its reseed counter, since RFC 6979
/// section 3.2's generator draws without limit. ECVRF's P-256 nonce runs it
/// directly; ECDSA signing runs it through [`Rfc6979`].
///
/// Its update takes the provided data in three pieces rather than a slice of
/// them, which Aeneas cannot translate a loop over, so Lean proves the nonce.
pub(crate) struct State<H: Hash> {
    k: Digest,
    v: Digest,
    _h: PhantomData<H>,
}

impl<H: Hash> State<H> {
    /// SP 800-90A section 10.1.2.3's instantiate, steps 1 to 4, with
    /// `seed_material = entropy_input || nonce || personalization_string`.
    ///
    /// Named apart from [`Rfc6979::new`], which `admin/prove` keeps opaque
    /// by its name, since Charon's patterns cannot tell two impls' `new` apart.
    pub(crate) fn instantiate(
        entropy_input: &[u8],
        nonce: &[u8],
        personalization_string: &[u8],
    ) -> Self {
        // 2. Key = 0x00 00...00. Comment: outlen bits.
        let k = H::zeroed_output();
        // 3. V = 0x01 01...01. Comment: outlen bits.
        let mut v = H::zeroed_output();
        v.as_mut().fill(1u8);

        // 4. (Key, V) = HMAC_DRBG_Update (seed_material, Key, V).
        let mut r = Self {
            k,
            v,
            _h: PhantomData,
        };
        r.update(entropy_input, nonce, personalization_string);
        r
    }

    /// SP 800-90A section 10.1.2.2's `HMAC_DRBG_Update`, with
    /// `provided_data = a || b || c` given: both rounds run even if all three
    /// are empty, as instantiate and reseed always give it. An update with
    /// no provided data is [`State::round`] alone.
    fn update(&mut self, a: &[u8], b: &[u8], c: &[u8]) {
        // 1. K = HMAC (K, V || 0x00 || provided_data).
        // 2. V = HMAC (K, V).
        self.round(0, a, b, c);
        // 4. K = HMAC (K, V || 0x01 || provided_data).
        // 5. V = HMAC (K, V).
        self.round(1, a, b, c);
    }

    /// `K = HMAC (K, V || separator || a || b || c)`, then `V = HMAC (K, V)`:
    /// alone, with no data, the update of no provided data.
    fn round(&mut self, separator: u8, a: &[u8], b: &[u8], c: &[u8]) {
        let mut ctx = HmacKey::<H>::with_key(self.k.as_ref()).start();
        ctx.update(self.v.as_ref());
        ctx.update([separator]);
        ctx.update(a);
        ctx.update(b);
        ctx.update(c);
        self.k = ctx.finish();
        self.v = HmacKey::<H>::with_key(self.k.as_ref()).sign(self.v.as_ref());
    }

    /// SP 800-90A section 10.1.2.5's generate, steps 2 to 6.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "filled < out.len(), and each block takes at most hashlen = v.len() bytes of out"
    )]
    pub(crate) fn generate(&mut self, out: &mut [u8], additional_input: &[u8]) {
        // 2. If additional_input ≠ Null, then (Key, V) =
        //    HMAC_DRBG_Update (additional_input, Key, V).
        if !additional_input.is_empty() {
            self.update(additional_input, &[], &[]);
        }

        // 3. - 5. this is a different formulation, but
        // ends up with all `V` terms being written to `out`.
        let hashlen = self.v.as_ref().len();
        let mut filled = 0;
        while filled < out.len() {
            // V = HMAC (Key, V).
            self.v = HmacKey::<H>::with_key(self.k.as_ref()).sign(self.v.as_ref());
            let left = out.len() - filled;
            let take = if left < hashlen { left } else { hashlen };
            out[filled..filled + take].copy_from_slice(&self.v.as_ref()[..take]);
            filled += take;
        }

        // 6. (Key, V) = HMAC_DRBG_Update (additional_input, Key, V).
        match additional_input.is_empty() {
            // 3. If (provided_data = Null), then return K and V.
            true => self.round(0, &[], &[], &[]),
            false => self.update(additional_input, &[], &[]),
        }
    }
}

/// RFC 6979 section 3.2's generator as ECDSA signing draws its nonces: the
/// output of [`State::generate`] with no additional input, but with each
/// draw's closing update (SP 800-90A section 10.1.2.5 step 6), which signing
/// almost never needs, run at the start of the next draw, under the key that
/// draw's blocks share.
pub(crate) struct Rfc6979<H: Hash> {
    state: State<H>,
    drawn: bool,
}

impl<H: Hash> Rfc6979<H> {
    /// [`State::instantiate`].
    pub(crate) fn new(entropy_input: &[u8], nonce: &[u8], personalization_string: &[u8]) -> Self {
        Self {
            state: State::instantiate(entropy_input, nonce, personalization_string),
            drawn: false,
        }
    }
}

impl<H: Hash> RandomSource for Rfc6979<H> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "filled < out.len(), and each block takes at most hashlen = v.len() bytes of out"
    )]
    fn fill(&mut self, out: &mut [u8]) -> Result<(), Error> {
        let state = &mut self.state;
        if self.drawn {
            // The last draw's update with no provided data.
            state.round(0, &[], &[], &[]);
        }
        let key = HmacKey::<H>::with_key(state.k.as_ref());

        // Steps 3 to 5, as in [`State::generate`].
        let hashlen = state.v.as_ref().len();
        let mut filled = 0;
        while filled < out.len() {
            // V = HMAC (Key, V).
            state.v = key.sign(state.v.as_ref());
            let left = out.len() - filled;
            let take = if left < hashlen { left } else { hashlen };
            out[filled..filled + take].copy_from_slice(&state.v.as_ref()[..take]);
            filled += take;
        }
        self.drawn = true;
        Ok(())
    }
}

#[cfg(any(test, rind_fips))]
impl<H: Hash> RandomSource for HmacDrbg<H> {
    fn fill(&mut self, out: &mut [u8]) -> Result<(), Error> {
        // 1. If reseed_counter > reseed_interval, then
        //    return an indication that a reseed is required.
        // nb. in practice, does not happen in our uses
        assert!(self.reseed_counter < 0x1_0000_0000_0000);

        self.generate(out, &[]);
        Ok(())
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::high::hash::{Sha256, Sha384, Sha512};

    /// CAVP's HMAC_DRBG vectors for the hashes ECDSA's nonces and the FIPS
    /// module use: each instantiates, reseeds, and generates twice, checking
    /// the second output.
    #[test]
    fn cavp() {
        use crate::test::{CavpSink, Value, process_cavp};

        #[derive(Default)]
        struct State {
            hash: String,
            entropy: Vec<u8>,
            nonce: Vec<u8>,
            personalization: Vec<u8>,
            reseed: Vec<u8>,
            additional_reseed: Vec<u8>,
            additional: Vec<Vec<u8>>,
            tests: usize,
        }

        fn second_output<H: Hash>(state: &State, len: usize) -> Vec<u8> {
            let mut drbg = HmacDrbg::<H>::new(&state.entropy, &state.nonce, &state.personalization);
            drbg.reseed(&state.reseed, &state.additional_reseed);
            let mut out = vec![0; len];
            drbg.generate(&mut out, &state.additional[0]);
            drbg.generate(&mut out, &state.additional[1]);
            out
        }

        impl CavpSink for State {
            fn on_meta(&mut self, meta: &str) {
                if !meta.contains(" = ") {
                    self.hash = meta.to_string();
                }
            }

            fn on_value(&mut self, name: &str, value: Value<'_>) {
                match name {
                    "COUNT" => self.additional.clear(),
                    "EntropyInput" => self.entropy = value.bytes(),
                    "Nonce" => self.nonce = value.bytes(),
                    "PersonalizationString" => self.personalization = value.bytes(),
                    "EntropyInputReseed" => self.reseed = value.bytes(),
                    "AdditionalInputReseed" => self.additional_reseed = value.bytes(),
                    "AdditionalInput" => self.additional.push(value.bytes()),
                    "ReturnedBits" => {
                        let expected = value.bytes();
                        let out = match self.hash.as_str() {
                            "SHA-256" => second_output::<Sha256>(self, expected.len()),
                            "SHA-384" => second_output::<Sha384>(self, expected.len()),
                            "SHA-512" => second_output::<Sha512>(self, expected.len()),
                            _ => return,
                        };
                        assert_eq!(out, expected);
                        self.tests += 1;
                    }
                    _ => panic!("unexpected value {name}"),
                }
            }
        }

        let mut state = State::default();
        process_cavp("../thirdparty/vectors/cavp/drbg/HMAC_DRBG.rsp", &mut state);
        // Sixteen groups of 15 per hash.
        assert_eq!(state.tests, 3 * 16 * 15);
    }

    fn draw<H: Hash>(entropy: &[u8], reseed: &[u8]) -> [u8; 100] {
        let mut drbg = HmacDrbg::<H>::new(entropy, &[0xa5; 16], b"");
        drbg.reseed(reseed, b"");
        let mut out = [0u8; 100];
        drbg.generate(&mut out, b"additional");
        out
    }

    #[test]
    fn secret_entropy_and_state() {
        // Check instantiate, reseed, and generate of a partial last block.
        let mut entropy = [0x5a; 32];
        let mut reseed = [0x3c; 32];
        let wanted = draw::<Sha512>(&entropy, &reseed);
        crate::low::ct::secret_slice(&mut entropy);
        crate::low::ct::secret_slice(&mut reseed);
        assert_eq!(
            crate::low::ct::into_public(draw::<Sha512>(&entropy, &reseed)),
            wanted
        );
    }

    /// Two 48-byte draws of signing's generator, so the second runs the
    /// first's deferred update.
    fn nonces<H: Hash>(key: &[u8]) -> [u8; 96] {
        let mut nonces = Rfc6979::<H>::new(key, &[0xa5; 48], b"");
        let mut out = [0u8; 96];
        let (first, second) = out.split_at_mut(48);
        nonces.fill(first).unwrap();
        nonces.fill(second).unwrap();
        out
    }

    #[test]
    fn rfc6979_secret_key() {
        let mut key = [0x5a; 48];
        let wanted = nonces::<Sha384>(&key);
        crate::low::ct::secret_slice(&mut key);
        assert_eq!(crate::low::ct::into_public(nonces::<Sha384>(&key)), wanted);
    }

    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_hmac_drbg_key_fp16() {
        use crate::low::ct_sde;

        assert!(Sha384::hmac_states(b"key").is_some(), "AVX-512 FP16");
        assert!(Sha512::hmac_states(b"key").is_some(), "AVX-512 FP16");
        let seed = ct_sde::seed().to_le_bytes();
        let entropy = [seed; 4];
        let reseed = [seed.map(|byte| !byte); 4];
        let (entropy, reseed) = (entropy.as_flattened(), reseed.as_flattened());
        ct_sde::traced(|| {
            (
                draw::<Sha384>(entropy, reseed),
                draw::<Sha512>(entropy, reseed),
                nonces::<Sha384>(entropy),
                nonces::<Sha512>(entropy),
            )
        });
    }

    #[test]
    fn zeroise_wipes_the_state() {
        let mut drbg = HmacDrbg::<Sha256>::new(&[1; 32], &[2; 16], b"");
        drbg.zeroise();
        let wiped = drbg
            .state
            .k
            .as_ref()
            .iter()
            .chain(drbg.state.v.as_ref())
            .all(|&b| b == 0);
        assert!(wiped);
    }

    /// Signing's generator draws what HmacDrbg does, block by block and
    /// draw by draw, for outputs shorter than, as long as, and longer than a
    /// block.
    #[test]
    fn rfc6979_matches_hmac_drbg() {
        fn check<H: Hash>() {
            for len in [1, 20, 32, 48, 64, 66, 100] {
                let mut drbg = HmacDrbg::<H>::new(&[1; 32], &[2; 48], b"extra");
                let mut nonces = Rfc6979::<H>::new(&[1; 32], &[2; 48], b"extra");
                for _ in 0..4 {
                    let (mut want, mut got) = (vec![0; len], vec![0; len]);
                    drbg.fill(&mut want).unwrap();
                    nonces.fill(&mut got).unwrap();
                    assert_eq!(got, want, "{len}");
                }
            }
        }
        check::<Sha256>();
        check::<Sha384>();
        check::<Sha512>();
    }

    #[test]
    fn rfc6979_example() {
        let x =
            b"\x00\x9A\x4D\x67\x92\x29\x5A\x7F\x73\x0F\xC3\xF2\xB4\x9C\xBC\x0F\x62\xE8\x62\x27\x2F";
        let h1 =
            b"\x01\x79\x5E\xDF\x0D\x54\xDB\x76\x0F\x15\x6D\x0D\xAC\x04\xC0\x32\x2B\x3A\x20\x42\x24";

        let mut ctx = Rfc6979::<Sha256>::new(x, h1, &[]);
        let mut t1 = [0u8; 32];
        ctx.fill(&mut t1).unwrap();
        assert_eq!(&t1, b"\x93\x05\xA4\x6D\xE7\xFF\x8E\xB1\x07\x19\x4D\xEB\xD3\xFD\x48\xAA\x20\xD5\xE7\x65\x6C\xBE\x0E\xA6\x9D\x2A\x8D\x4E\x7C\x67\x31\x4A");

        let mut t2 = [0u8; 32];
        ctx.fill(&mut t2).unwrap();
        assert_eq!(&t2, b"\xC7\x0C\x78\x60\x8A\x3B\x5B\xE9\x28\x9B\xE9\x0E\xF6\xE8\x1A\x9E\x2C\x15\x16\xD5\x75\x1D\x2F\x75\xF5\x00\x33\xE4\x5F\x73\xBD\xEB");
    }
}
