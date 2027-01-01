use std::fmt;

use rind::aead::{Aes128Gcm, Aes256Gcm, Algorithm, Key, Nonce, Tag};
use rind::cipher::{Aes, Aes128, Aes256, AesCtr, CtrNonce};
use str0m::crypto::{
    AeadAes128GcmCipher, AeadAes256GcmCipher, Aes128CmSha1_80Cipher, CryptoError, SrtpProvider,
    SupportedAeadAes128Gcm, SupportedAeadAes256Gcm, SupportedAes128CmSha1_80,
};

const TAG_LEN: usize = 16;

pub(crate) static SRTP: RindSrtp = RindSrtp;

#[derive(Debug)]
pub(crate) struct RindSrtp;

impl SrtpProvider for RindSrtp {
    fn aes_128_cm_sha1_80(&self) -> &'static dyn SupportedAes128CmSha1_80 {
        &RindSrtp
    }

    fn aead_aes_128_gcm(&self) -> &'static dyn SupportedAeadAes128Gcm {
        &RindSrtp
    }

    fn aead_aes_256_gcm(&self) -> &'static dyn SupportedAeadAes256Gcm {
        &RindSrtp
    }

    /// Encrypts one SRTP key derivation block.
    ///
    /// Panics unless `key` is 16 bytes, `input` 16, and `output` at least 16:
    /// the trait returns `()`, so there is no error to report.
    fn srtp_aes_128_ecb_round(&self, key: &[u8], input: &[u8], output: &mut [u8]) {
        ecb_round_128(key, input, output);
    }

    /// Encrypts one SRTP key derivation block.
    ///
    /// Panics unless `key` is 32 bytes, `input` 16, and `output` at least 16:
    /// the trait returns `()`, so there is no error to report.
    fn srtp_aes_256_ecb_round(&self, key: &[u8], input: &[u8], output: &mut [u8]) {
        ecb_round_256(key, input, output);
    }
}

// str0m sizes these from fixed arrays, never from a packet, so a mismatch is a
// str0m bug worth a panic.
#[expect(clippy::expect_used, reason = "str0m passes a 16-byte array")]
fn ecb_round_128(key: &[u8], input: &[u8], output: &mut [u8]) {
    let key: &[u8; 16] = key.try_into().expect("SRTP master key length");
    ecb_round_impl(Aes::<Aes128>::new(key), input, output)
}
#[expect(clippy::expect_used, reason = "str0m passes a 32-byte array")]
fn ecb_round_256(key: &[u8], input: &[u8], output: &mut [u8]) {
    let key: &[u8; 32] = key.try_into().expect("SRTP master key length");
    ecb_round_impl(Aes::<Aes256>::new(key), input, output)
}
#[expect(
    clippy::expect_used,
    reason = "str0m passes a block, and at least a block to fill"
)]
fn ecb_round_impl<A: rind::cipher::Algorithm>(aes: Aes<A>, input: &[u8], output: &mut [u8]) {
    let mut block: [u8; 16] = input.try_into().expect("SRTP key derivation block");
    aes.encrypt_block(&mut block);
    *output
        .first_chunk_mut::<16>()
        .expect("SRTP key derivation output") = block;
}
impl SupportedAes128CmSha1_80 for RindSrtp {
    fn create_cipher(&self, key: [u8; 16], _encrypt: bool) -> Box<dyn Aes128CmSha1_80Cipher> {
        // RFC 3711 counts over the whole block, IV + i mod 2^128, as aws-lc-rs does.
        Box::new(Cm(AesCtr::<Aes128, 128>::new(&key)))
    }
}

impl SupportedAeadAes128Gcm for RindSrtp {
    fn create_cipher(&self, key: [u8; 16], _encrypt: bool) -> Box<dyn AeadAes128GcmCipher> {
        Box::new(Gcm::<Aes128Gcm>(Key::new(&key)))
    }
}

impl SupportedAeadAes256Gcm for RindSrtp {
    fn create_cipher(&self, key: [u8; 32], _encrypt: bool) -> Box<dyn AeadAes256GcmCipher> {
        Box::new(Gcm::<Aes256Gcm>(Key::new(&key)))
    }
}

/// AES counter mode, keyed for one SRTP or SRTCP direction.
struct Cm(AesCtr<Aes128, 128>);

fn apply_ctr_wrapping(
    key: &AesCtr<Aes128, 128>,
    iv: [u8; 16],
    in_out: &mut [u8],
) -> Result<(), CryptoError> {
    let counter = u128::from_be_bytes(iv);
    let blocks = in_out.len().div_ceil(16) as u128;
    if blocks.saturating_sub(1) <= u128::MAX.saturating_sub(counter) {
        return key
            .apply_keystream(CtrNonce::assume_unique_for_key(iv), in_out)
            .map_err(|e| CryptoError::Other(format!("AES-CM failed: {e:?}")));
    }

    let available = counter.wrapping_neg();
    let first_len = in_out
        .len()
        .min(usize::try_from(available.saturating_mul(16)).unwrap_or(usize::MAX));
    let (first, rest) = in_out.split_at_mut(first_len);
    key.apply_keystream(CtrNonce::assume_unique_for_key(iv), first)
        .map_err(|e| CryptoError::Other(format!("AES-CM failed: {e:?}")))?;
    if !rest.is_empty() {
        key.apply_keystream(CtrNonce::assume_unique_for_key([0; 16]), rest)
            .map_err(|e| CryptoError::Other(format!("AES-CM failed: {e:?}")))?;
    }
    Ok(())
}

impl fmt::Debug for Cm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cm").finish_non_exhaustive()
    }
}

impl Cm {
    fn apply(&self, iv: &[u8; 16], input: &[u8], output: &mut [u8]) -> Result<(), CryptoError> {
        let output = output
            .get_mut(..input.len())
            .ok_or_else(|| CryptoError::Other("AES-CM output too short".into()))?;
        output.copy_from_slice(input);
        apply_ctr_wrapping(&self.0, *iv, output)
    }
}

impl Aes128CmSha1_80Cipher for Cm {
    fn encrypt(
        &mut self,
        iv: &[u8; 16],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), CryptoError> {
        self.apply(iv, input, output)
    }

    fn decrypt(
        &mut self,
        iv: &[u8; 16],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), CryptoError> {
        self.apply(iv, input, output)
    }
}

/// AES-GCM, keyed for one SRTP or SRTCP direction.
struct Gcm<A: Algorithm>(Key<A>);

impl<A: Algorithm> fmt::Debug for Gcm<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gcm").finish_non_exhaustive()
    }
}

impl<A: Algorithm> Gcm<A> {
    /// Writes the ciphertext then the tag into `output`.
    fn seal(
        &self,
        iv: &[u8; 12],
        aad: &[u8],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), CryptoError> {
        let output = output
            .get_mut(..input.len().saturating_add(TAG_LEN))
            .ok_or_else(|| CryptoError::Other("AES-GCM output too short".into()))?;
        let (ciphertext, tag_out) = output.split_at_mut(input.len());
        ciphertext.copy_from_slice(input);
        let tag = self
            .0
            .seal_in_place_separate_tag(Nonce::assume_unique_for_key(*iv), &[aad], ciphertext)
            .map_err(|e| CryptoError::Other(format!("AES-GCM failed: {e:?}")))?;
        tag_out.copy_from_slice(tag.as_ref());
        Ok(())
    }

    /// Opens `input`, the ciphertext then the tag, and returns the plaintext length.
    #[expect(clippy::expect_used, reason = "tag is input's last TAG_LEN bytes")]
    fn open(
        &self,
        iv: &[u8; 12],
        aads: &[&[u8]],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<usize, CryptoError> {
        let ciphertext_len = input
            .len()
            .checked_sub(TAG_LEN)
            .ok_or_else(|| CryptoError::Other("AES-GCM input shorter than its tag".into()))?;
        let (ciphertext, tag) = input.split_at(ciphertext_len);
        let tag = Tag::try_from(tag).expect("split at the tag length");
        let plaintext = output
            .get_mut(..ciphertext.len())
            .ok_or_else(|| CryptoError::Other("AES-GCM output too short".into()))?;
        plaintext.copy_from_slice(ciphertext);

        self.0
            .open_in_place_separate_tag(iv, aads, tag, plaintext)
            .map_err(|e| CryptoError::Other(format!("AES-GCM failed: {e:?}")))?;
        Ok(ciphertext.len())
    }
}

impl AeadAes128GcmCipher for Gcm<Aes128Gcm> {
    fn encrypt(
        &mut self,
        iv: &[u8; 12],
        aad: &[u8],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), CryptoError> {
        self.seal(iv, aad, input, output)
    }

    fn decrypt(
        &mut self,
        iv: &[u8; 12],
        aads: &[&[u8]],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<usize, CryptoError> {
        self.open(iv, aads, input, output)
    }
}

impl AeadAes256GcmCipher for Gcm<Aes256Gcm> {
    fn encrypt(
        &mut self,
        iv: &[u8; 12],
        aad: &[u8],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<(), CryptoError> {
        self.seal(iv, aad, input, output)
    }

    fn decrypt(
        &mut self,
        iv: &[u8; 12],
        aads: &[&[u8]],
        input: &[u8],
        output: &mut [u8],
    ) -> Result<usize, CryptoError> {
        self.open(iv, aads, input, output)
    }
}
