use alloc::boxed::Box;

use rustls::crypto;
#[cfg(feature = "fips")]
use rustls::crypto::tls13::Hkdf as RustlsHkdf;
use rustls::crypto::tls13::{HkdfExpander, OkmBlock, OutputLengthError};

use crate::backend::{hkdf, hmac};

/// The HMAC behind TLS 1.2's PRF; TLS 1.3's HKDF signs with `rind::hmac` itself.
#[cfg(feature = "tls12")]
pub struct Hmac(&'static hmac::Algorithm);

#[cfg(feature = "tls12")]
pub static SHA256: Hmac = Hmac(&hmac::HMAC_SHA256);

#[cfg(feature = "tls12")]
pub static SHA384: Hmac = Hmac(&hmac::HMAC_SHA384);

/// TLS 1.3's HKDF over [`SHA256`] or [`SHA384`]. Under `fips` it runs in the
/// module, which keeps each extracted key inside it, as rustls's aws-lc-rs
/// provider does with AWS-LC. Without `fips` it runs on `rind::hkdf`.
#[cfg(feature = "fips")]
pub struct Hkdf {
    algorithm: &'static hkdf::Algorithm,
    /// rind's HKDF, for the empty `info` the module refuses.
    rind: &'static rind::hkdf::Algorithm,
    hmac: &'static hmac::Algorithm,
}

#[cfg(not(feature = "fips"))]
pub use plain::{HKDF_SHA256, HKDF_SHA384};

/// Without `fips`, TLS 1.3's HKDF on `rind::hkdf`.
#[cfg(not(feature = "fips"))]
mod plain {
    use super::*;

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
            // `hkdf::Salt::extract` computes behind a `Result` only rind-fips fails.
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
            crypto::hmac::Tag::new(
                hmac::sign(&hmac::Key::new(self.1, key.as_ref()), message).as_ref(),
            )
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
}

#[cfg(feature = "fips")]
pub static HKDF_SHA256: Hkdf = Hkdf {
    algorithm: &hkdf::HKDF_SHA256,
    rind: &rind::hkdf::HKDF_SHA256,
    hmac: &hmac::HMAC_SHA256,
};

#[cfg(feature = "fips")]
pub static HKDF_SHA384: Hkdf = Hkdf {
    algorithm: &hkdf::HKDF_SHA384,
    rind: &rind::hkdf::HKDF_SHA384,
    hmac: &hmac::HMAC_SHA384,
};

/// `len` zero bytes, RFC 5869's absent salt and TLS 1.3's zero IKM.
#[cfg(feature = "fips")]
fn zeroes(len: usize) -> &'static [u8] {
    static ZEROES: [u8; OkmBlock::MAX_LEN] = [0; OkmBlock::MAX_LEN];
    ZEROES
        .get(..len)
        .expect("a hash output is at most OkmBlock::MAX_LEN")
}

#[cfg(feature = "fips")]
impl Hkdf {
    /// HKDF-Extract in the module. An absent or empty salt is `HashLen` zero
    /// bytes (RFC 5869 section 2.2), as the trait asks and as aws-lc-rs does;
    /// the module refuses an empty one.
    fn extract(&self, salt: Option<&[u8]>, secret: &[u8]) -> Box<dyn HkdfExpander> {
        let salt = match salt {
            Some(salt) if !salt.is_empty() => salt,
            _ => zeroes(self.hmac.tag_len()),
        };
        let prk = hkdf::Salt::new(self.algorithm, salt)
            .extract(secret)
            .expect("a non-empty salt is approved");
        // The empty-`info` copy is the same extraction in rind.
        let copy = rind::hkdf::Salt::new(self.rind, salt)
            .extract(secret)
            .expect("rind extracts with any salt");
        Box::new(Expander {
            prk,
            copy,
            len: self.hmac.tag_len(),
        })
    }
}

#[cfg(feature = "fips")]
impl RustlsHkdf for Hkdf {
    fn extract_from_zero_ikm(&self, salt: Option<&[u8]>) -> Box<dyn HkdfExpander> {
        self.extract(salt, zeroes(self.hmac.tag_len()))
    }

    fn extract_from_secret(&self, salt: Option<&[u8]>, secret: &[u8]) -> Box<dyn HkdfExpander> {
        self.extract(salt, secret)
    }

    fn expander_for_okm(&self, okm: &OkmBlock) -> Box<dyn HkdfExpander> {
        Box::new(Expander {
            prk: hkdf::Prk::new(self.algorithm, okm.as_ref()),
            copy: rind::hkdf::Prk::new(self.rind, okm.as_ref()),
            len: self.hmac.tag_len(),
        })
    }

    fn hmac_sign(&self, key: &OkmBlock, message: &[u8]) -> crypto::hmac::Tag {
        let key = hmac::Key::new(self.hmac, key.as_ref());
        crypto::hmac::Tag::new(hmac::sign(&key, message).as_ref())
    }

    /// HKDF runs in the module, which holds each key it extracts.
    fn fips(&self) -> bool {
        true
    }
}

/// A pseudorandom key held in the module.
///
/// rustls's aws-lc-rs provider derives an empty `info` too (its
/// `expand_slice(&[], ..)` succeeds), and this follows it. The module refuses an empty
/// `info`, so the key keeps a second copy in rind, wiped on drop, and derives
/// an empty `info` there. That copy means the key is not held only inside the
/// module, and an empty-`info` derivation is not a module service. TLS 1.3's
/// labels are never empty, so the handshake always derives in the module.
#[cfg(feature = "fips")]
struct Expander {
    prk: hkdf::Prk,
    copy: rind::hkdf::Prk,
    len: usize,
}

#[cfg(feature = "fips")]
impl Expander {
    fn fill(&self, info: &[&[u8]], output: &mut [u8]) -> Result<(), OutputLengthError> {
        if info.iter().all(|part| part.is_empty()) {
            self.copy.fill(info, output).map_err(|_| OutputLengthError)
        } else {
            self.prk.fill(info, output).map_err(|_| OutputLengthError)
        }
    }
}

#[cfg(feature = "fips")]
impl HkdfExpander for Expander {
    fn expand_slice(&self, info: &[&[u8]], output: &mut [u8]) -> Result<(), OutputLengthError> {
        self.fill(info, output)
    }

    fn expand_block(&self, info: &[&[u8]]) -> OkmBlock {
        let mut buf = [0u8; OkmBlock::MAX_LEN];
        let output = buf
            .get_mut(..self.len)
            .expect("a hash output is at most OkmBlock::MAX_LEN");
        self.fill(info, output)
            .expect("one block is far under the 255-block limit");
        OkmBlock::new(output)
    }

    fn hash_len(&self) -> usize {
        self.len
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

    /// HMAC runs in the module under `fips`.
    fn fips(&self) -> bool {
        cfg!(feature = "fips")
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
