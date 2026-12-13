use alloc::boxed::Box;

use rind::{hkdf, hmac};
use rustls::crypto;
use rustls::crypto::tls13::{HkdfExpander, OkmBlock, OutputLengthError};

/// The HMAC behind TLS 1.2's PRF; TLS 1.3's HKDF signs with `rind::hmac` itself.
#[cfg(feature = "tls12")]
pub struct Hmac(&'static hmac::Algorithm);

#[cfg(feature = "tls12")]
pub static SHA256: Hmac = Hmac(&hmac::HMAC_SHA256);

#[cfg(feature = "tls12")]
pub static SHA384: Hmac = Hmac(&hmac::HMAC_SHA384);

/// TLS 1.3's HKDF over SHA-256.
pub static HKDF_SHA256: Hkdf = Hkdf(&hkdf::HKDF_SHA256, &hmac::HMAC_SHA256);

/// TLS 1.3's HKDF over SHA-384.
pub static HKDF_SHA384: Hkdf = Hkdf(&hkdf::HKDF_SHA384, &hmac::HMAC_SHA384);

/// TLS 1.3's HKDF on `rind::hkdf`, an HKDF and the HMAC over the same hash.
///
/// Each pseudorandom key lives only in a [`hkdf::Prk`], wiped on drop; rustls's
/// `HkdfUsingHmac` also leaves a copy in a heap `Vec` it frees unwiped.
pub struct Hkdf(&'static hkdf::Algorithm, &'static hmac::Algorithm);

impl Hkdf {
    /// A hash output of zeros, rustls's absent salt and zero IKM.
    fn zeroes(&self) -> &'static [u8] {
        static ZEROES: [u8; OkmBlock::MAX_LEN] = [0; OkmBlock::MAX_LEN];
        #[expect(
            clippy::indexing_slicing,
            reason = "tag_len is at most 64 = OkmBlock::MAX_LEN = ZEROES.len()"
        )]
        &ZEROES[..self.1.tag_len()]
    }

    /// HKDF-Extract.
    fn extract(&self, salt: Option<&[u8]>, secret: &[u8]) -> Box<dyn HkdfExpander> {
        let salt = salt.unwrap_or(self.zeroes());
        // HKDF-Extract is HMAC keyed with the salt (RFC 5869 section 2.2), as
        // `hkdf::Salt::extract` computes behind a `Result` that never fails.
        let prk = hmac::sign(&hmac::Key::new(self.1, salt), secret);
        self.expander(prk.as_ref())
    }

    fn expander(&self, prk: &[u8]) -> Box<dyn HkdfExpander> {
        Box::new(Expander {
            prk: hkdf::Prk::new(self.0, prk),
            hash_len: self.1.tag_len(),
        })
    }
}

impl crypto::tls13::Hkdf for Hkdf {
    fn extract_from_zero_ikm(&self, salt: Option<&[u8]>) -> Box<dyn HkdfExpander> {
        self.extract(salt, self.zeroes())
    }

    fn extract_from_secret(&self, salt: Option<&[u8]>, secret: &[u8]) -> Box<dyn HkdfExpander> {
        self.extract(salt, secret)
    }

    fn expander_for_okm(&self, okm: &OkmBlock) -> Box<dyn HkdfExpander> {
        self.expander(okm.as_ref())
    }

    fn hmac_sign(&self, key: &OkmBlock, message: &[u8]) -> crypto::hmac::Tag {
        crypto::hmac::Tag::new(hmac::sign(&hmac::Key::new(self.1, key.as_ref()), message).as_ref())
    }
}

struct Expander {
    prk: hkdf::Prk,
    hash_len: usize,
}

impl HkdfExpander for Expander {
    fn expand_slice(&self, info: &[&[u8]], output: &mut [u8]) -> Result<(), OutputLengthError> {
        self.prk.fill(info, output).map_err(|_| OutputLengthError)
    }

    fn expand_block(&self, info: &[&[u8]]) -> OkmBlock {
        let mut buf = [0u8; OkmBlock::MAX_LEN];
        #[expect(
            clippy::indexing_slicing,
            reason = "hash_len is at most 64 = OkmBlock::MAX_LEN = buf.len()"
        )]
        let block = &mut buf[..self.hash_len];
        // `fill` fails only past 255 hash outputs, and this is one.
        let _ = self.prk.fill(info, block);
        OkmBlock::new(block)
    }

    fn hash_len(&self) -> usize {
        self.hash_len
    }
}

#[cfg(feature = "tls12")]
impl crypto::hmac::Hmac for Hmac {
    fn with_key(&self, key: &[u8]) -> Box<dyn crypto::hmac::Key> {
        Box::new(Key(hmac::Key::new(self.0, key)))
    }

    fn hash_output_len(&self) -> usize {
        self.0.tag_len()
    }
}

#[cfg(feature = "tls12")]
struct Key(hmac::Key);

#[cfg(feature = "tls12")]
impl crypto::hmac::Key for Key {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> crypto::hmac::Tag {
        let mut ctx = hmac::Context::with_key(&self.0);
        ctx.update(first);
        for m in middle {
            ctx.update(m);
        }
        ctx.update(last);
        crypto::hmac::Tag::new(ctx.sign().as_ref())
    }

    fn tag_len(&self) -> usize {
        self.0.algorithm().tag_len()
    }
}
