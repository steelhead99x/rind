//! Key derivation with HKDF (RFC 5869), over any [`hmac`] algorithm.
//!
//! HKDF-Expand is rind's. HKDF-Extract is its HMAC keyed by the salt, as
//! aws-lc-rs's `extract` cannot fail and a [`Salt`] can be made from key
//! material.

use core::fmt;

use crate::wipe::Wiped;
use crate::{digest, error, hmac};

/// An HKDF algorithm, chosen by one of this module's constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Algorithm(hmac::Algorithm);

impl Algorithm {
    /// The HMAC algorithm this HKDF is built on.
    pub fn hmac_algorithm(&self) -> hmac::Algorithm {
        self.0
    }

    /// The module's algorithm, which offers SHA-1 as a legacy one.
    #[cfg(feature = "fips")]
    fn module(&self) -> &'static rind_fips::hkdf::Algorithm {
        use digest::AlgorithmId::*;
        match self.0.digest_algorithm().id {
            SHA1 => &rind_fips::hkdf::legacy::HKDF_SHA1,
            SHA256 => &rind_fips::hkdf::HKDF_SHA256,
            SHA384 => &rind_fips::hkdf::HKDF_SHA384,
            SHA512 => &rind_fips::hkdf::HKDF_SHA512,
            SHA512_256 | SHA3_256 | SHA3_384 | SHA3_512 => {
                unreachable!("only this module's constants make an Algorithm")
            }
        }
    }

    fn rind(&self) -> &'static rind::hkdf::Algorithm {
        use digest::AlgorithmId::*;
        match self.0.digest_algorithm().id {
            SHA1 => &rind::hkdf::legacy::HKDF_SHA1,
            SHA256 => &rind::hkdf::HKDF_SHA256,
            SHA384 => &rind::hkdf::HKDF_SHA384,
            SHA512 => &rind::hkdf::HKDF_SHA512,
            SHA512_256 | SHA3_256 | SHA3_384 | SHA3_512 => {
                unreachable!("only this module's constants make an Algorithm")
            }
        }
    }
}

/// HKDF-SHA1, for legacy protocols only.
pub const HKDF_SHA1_FOR_LEGACY_USE_ONLY: Algorithm = Algorithm(hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY);

/// HKDF-SHA256.
pub const HKDF_SHA256: Algorithm = Algorithm(hmac::HMAC_SHA256);

/// HKDF-SHA384.
pub const HKDF_SHA384: Algorithm = Algorithm(hmac::HMAC_SHA384);

/// HKDF-SHA512.
pub const HKDF_SHA512: Algorithm = Algorithm(hmac::HMAC_SHA512);

/// An HKDF key, such as a [`Salt`] or [`Prk`], is as long as the hash's output.
impl KeyType for Algorithm {
    fn len(&self) -> usize {
        self.0.tag_len()
    }
}

/// A salt, keyed once and reused for every secret it extracts from.
pub struct Salt {
    key: hmac::Key,
    /// With `fips`, the module's salt.
    #[cfg(feature = "fips")]
    module: rind_fips::hkdf::Salt,
}

impl Salt {
    /// Keys `algorithm` with `value`; an empty `value` is RFC 5869's absent salt.
    pub fn new(algorithm: Algorithm, value: &[u8]) -> Self {
        Self {
            key: hmac::Key::new(algorithm.0, value),
            #[cfg(feature = "fips")]
            module: module_salt(algorithm, value),
        }
    }

    /// RFC 5869's absent salt, as [`Salt::new`] with an empty value.
    pub fn none(algorithm: Algorithm) -> Self {
        Self::new(algorithm, &[])
    }

    /// Extracts a pseudorandom key from `secret` (HKDF-Extract).
    pub fn extract(&self, secret: &[u8]) -> Prk {
        // With `fips`, the pseudorandom key is made, and stays, in the module.
        #[cfg(feature = "fips")]
        if let Ok(prk) = self.module.extract(secret) {
            // The empty-`info` copy is the same extraction in rind.
            let copy = hmac::sign(&self.key, secret);
            return Prk {
                inner: Engine::Module(
                    prk,
                    rind::hkdf::Prk::new(self.algorithm().rind(), copy.as_ref()),
                ),
                algorithm: self.algorithm(),
                extracted: Wiped::new(true),
            };
        }
        let prk = hmac::sign(&self.key, secret);
        Prk::with_mode(self.algorithm(), prk.as_ref(), true, false)
    }

    /// The algorithm this salt was made for.
    pub fn algorithm(&self) -> Algorithm {
        Algorithm(self.key.algorithm())
    }
}

impl fmt::Debug for Salt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("hkdf::Salt")
            .field("algorithm", &self.key.algorithm())
            .finish()
    }
}

impl From<Okm<'_, Algorithm>> for Salt {
    fn from(okm: Okm<'_, Algorithm>) -> Self {
        let algorithm = *okm.len();
        let mut buffer = [0u8; digest::MAX_OUTPUT_LEN];
        let value = buffer
            .get_mut(..algorithm.len())
            .expect("every output_len is at most MAX_OUTPUT_LEN");
        okm.fill_exact(value);
        Self::new(algorithm, value)
    }
}

/// The length of what an [`Okm`] becomes.
pub trait KeyType {
    /// The length, in bytes.
    fn len(&self) -> usize;
}

/// A pseudorandom key, from which [`Prk::expand`] derives any number of keys;
/// wiped on drop.
// `extracted` records whether HKDF-Extract made it, which only `Debug` shows,
// as aws-lc-rs's does; it is wiped with the key.
#[derive(Clone)]
pub struct Prk {
    inner: Engine,
    algorithm: Algorithm,
    extracted: Wiped<bool>,
}

/// The module's salt for `value`. RFC 5869's absent salt, an empty `value`,
/// is a hash output of zeros, which HMAC pads a key to anyway and the module,
/// which refuses an empty key, takes.
#[cfg(feature = "fips")]
fn module_salt(algorithm: Algorithm, value: &[u8]) -> rind_fips::hkdf::Salt {
    const ZEROS: [u8; 64] = [0; 64];
    let absent = ZEROS
        .get(..algorithm.0.tag_len())
        .expect("a hash output is at most 64 bytes");
    let value = if value.is_empty() { absent } else { value };
    rind_fips::hkdf::Salt::new(algorithm.module(), value)
}

/// What derives from a [`Prk`]: rind, or with `fips` the module, which holds
/// the key and derives every `info` FIPS 140-3 approves.
///
/// aws-lc's FIPS build derives an empty `info` too, outside its approved
/// services, and this follows it. The
/// module refuses an empty `info`, so a module key keeps a second copy in
/// rind, wiped on drop, for that case alone: the empty `info` is derived in
/// rind, and a key the module holds is no longer the only copy of it.
#[derive(Clone)]
enum Engine {
    Rind(rind::hkdf::Prk),
    #[cfg(feature = "fips")]
    Module(rind_fips::hkdf::Prk, rind::hkdf::Prk),
}

impl Engine {
    /// A key in the module where `in_module`; otherwise it stays in rind,
    /// whose key a caller can expand with any `info`.
    fn new(algorithm: Algorithm, value: &[u8], in_module: bool) -> Self {
        #[cfg(feature = "fips")]
        if in_module {
            return Self::Module(
                rind_fips::hkdf::Prk::new(algorithm.module(), value),
                rind::hkdf::Prk::new(algorithm.rind(), value),
            );
        }
        let _ = in_module;
        Self::Rind(rind::hkdf::Prk::new(algorithm.rind(), value))
    }

    fn fill(&self, info: &[&[u8]], out: &mut [u8]) -> Result<(), error::Unspecified> {
        match self {
            Self::Rind(prk) => prk.fill(info, out).map_err(|_| error::Unspecified),
            #[cfg(feature = "fips")]
            Self::Module(prk, rind) => {
                // Not approved, so not the module's: aws-lc derives it anyway,
                // and this follows it in rind.
                if info.iter().all(|part| part.is_empty()) {
                    rind.fill(info, out).map_err(|_| error::Unspecified)
                } else {
                    prk.fill(info, out).map_err(|_| error::Unspecified)
                }
            }
        }
    }
}

impl Prk {
    /// Takes `value` as the pseudorandom key itself, skipping HKDF-Extract.
    pub fn new_less_safe(algorithm: Algorithm, value: &[u8]) -> Self {
        Self::with_mode(algorithm, value, false, true)
    }

    fn with_mode(algorithm: Algorithm, value: &[u8], extracted: bool, in_module: bool) -> Self {
        Self {
            inner: Engine::new(algorithm, value, in_module),
            algorithm,
            extracted: Wiped::new(extracted),
        }
    }

    /// Derives key material for the concatenation of `info` (HKDF-Expand),
    /// failing if `len` is over 255 hash outputs.
    pub fn expand<'a, L: KeyType>(
        &'a self,
        info: &'a [&'a [u8]],
        len: L,
    ) -> Result<Okm<'a, L>, error::Unspecified> {
        let len_cached = len.len();
        if self
            .algorithm
            .len()
            .checked_mul(255)
            .is_none_or(|max| len_cached > max)
        {
            return Err(error::Unspecified);
        }
        Ok(Okm {
            prk: self,
            info,
            len,
            len_cached,
        })
    }
}

impl fmt::Debug for Prk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("hkdf::Prk")
            .field("algorithm", &self.algorithm.0)
            .field(
                "mode",
                &format_args!(
                    "{} {{ .. }}",
                    if *self.extracted {
                        "ExtractExpand"
                    } else {
                        "Expand"
                    }
                ),
            )
            .finish()
    }
}

impl From<Okm<'_, Algorithm>> for Prk {
    fn from(okm: Okm<'_, Algorithm>) -> Self {
        let algorithm = *okm.len();
        let mut buffer = [0u8; digest::MAX_OUTPUT_LEN];
        let key = buffer
            .get_mut(..algorithm.len())
            .expect("every output_len is at most MAX_OUTPUT_LEN");
        okm.fill_exact(key);
        Self::new_less_safe(algorithm, key)
    }
}

/// Key material from [`Prk::expand`], as long as `L` says, for [`Okm::fill`] or a key's `From`.
pub struct Okm<'a, L: KeyType> {
    prk: &'a Prk,
    info: &'a [&'a [u8]],
    len: L,
    len_cached: usize,
}

impl<L: KeyType> fmt::Debug for Okm<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("hkdf::Okm").field("prk", self.prk).finish()
    }
}

impl<L: KeyType> Okm<'_, L> {
    /// What this key material becomes.
    pub fn len(&self) -> &L {
        &self.len
    }

    /// Fills `out`, failing unless it is exactly the length `L` says.
    pub fn fill(self, out: &mut [u8]) -> Result<(), error::Unspecified> {
        if out.len() != self.len_cached {
            return Err(error::Unspecified);
        }
        self.prk.inner.fill(self.info, out)
    }

    /// Fills `out`, which the caller made exactly the length `L` says.
    pub(crate) fn fill_exact(self, out: &mut [u8]) {
        self.fill(out)
            .expect("`expand` held the length to 255 hash outputs");
    }
}
