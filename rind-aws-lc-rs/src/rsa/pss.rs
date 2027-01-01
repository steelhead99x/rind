//! An RSA public key for RSASSA-PSS alone, whose `SubjectPublicKeyInfo` names
//! it `id-RSASSA-PSS` (RFC 4055), read as AWS-LC reads one. Every byte read
//! here is public.

use super::{PublicEngine, RsaParameters, RsaPssSaltLength, RsaSignaturePadding};
use crate::digest::AlgorithmId;
use crate::error::{KeyRejected, Unspecified};
use crate::refused::{self, Wanted};
use crate::spki::{der, unsigned};

/// 1.2.840.113549.1.1.10, `id-RSASSA-PSS`.
const ID_RSASSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
/// 1.2.840.113549.1.1.8, `id-mgf1`.
const ID_MGF1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08];
/// 1.3.14.3.2.26, `id-sha1`.
const ID_SHA1: &[u8] = &[0x2b, 0x0e, 0x03, 0x02, 0x1a];
/// 2.16.840.1.101.3.4.2, `hashAlgs`, whose last arc names a SHA-2 hash.
const HASH_ALGS: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02];

/// An RSA public key that verifies only PSS signatures.
pub(crate) struct PssOnly {
    key: PublicEngine,
    /// What the key's `RSASSA-PSS-params` ask of a signature, if it has any.
    params: Option<Params>,
}

impl PssOnly {
    /// The key in `input`, or `None` unless that is a `SubjectPublicKeyInfo`
    /// which names it `id-RSASSA-PSS`. A refused key's reason takes the
    /// caller's smallest modulus to be `min_bits`.
    pub(super) fn from_spki(input: &[u8], min_bits: usize) -> Option<Result<Self, KeyRejected>> {
        let (spki, []) = der(0x30, input)? else {
            return None;
        };
        let (algorithm, key) = der(0x30, spki)?;
        let (ID_RSASSA_PSS, params) = der(0x06, algorithm)? else {
            return None;
        };
        let refused = |error| refused::spki(Wanted::Rsa(min_bits), input).because(error);
        Some(Self::new(params, key, refused))
    }

    /// `params` are the bytes after the algorithm's name, and `key` those
    /// after the algorithm. `refused` gives aws-lc-rs's reason for a key rind
    /// refuses.
    fn new(
        params: &[u8],
        key: &[u8],
        refused: impl FnOnce(::rind::Error) -> KeyRejected,
    ) -> Result<Self, KeyRejected> {
        let malformed = KeyRejected::invalid_encoding;
        let params = match params {
            [] => None,
            _ => Some(Params::parse(params).ok_or_else(malformed)?),
        };
        let Some(([0, key @ ..], [])) = der(0x03, key) else {
            return Err(malformed());
        };
        // `PublicEngine` would take another `SubjectPublicKeyInfo` here.
        let rind = ::rind::rsa::PublicKey::from_pkcs1(key).map_err(refused)?;
        let key = PublicEngine { rind };
        Ok(Self { key, params })
    }

    /// The key without its restriction.
    pub(super) fn into_key(self) -> PublicEngine {
        self.key
    }

    /// The key, if it may verify with `algorithm`: PSS, with the hash and
    /// MGF1 hash the key names, and a salt of at least the length it names.
    pub(super) fn for_verifying(
        &self,
        algorithm: &RsaParameters,
    ) -> Result<&PublicEngine, Unspecified> {
        if algorithm.padding != RsaSignaturePadding::PSS {
            return Err(Unspecified);
        }
        let hash = algorithm.digest;
        if let Some(params) = self.params {
            let salt_len = match algorithm.pss_salt_length {
                RsaPssSaltLength::Digest => hash.output_len,
                RsaPssSaltLength::Custom(len) => usize::from(len),
                RsaPssSaltLength::Max => {
                    // One bit less than the modulus, in whole bytes, less the
                    // hash and two bytes of padding.
                    let encoded = usize::try_from(self.key.bits()?)
                        .map_err(|_| Unspecified)?
                        .saturating_sub(1)
                        .div_ceil(8);
                    encoded.saturating_sub(hash.output_len).saturating_sub(2)
                }
            };
            let matches = params.hash == Some(hash.id) && params.mgf1_hash == Some(hash.id);
            if !matches || u64::try_from(salt_len)? < params.min_salt_len {
                return Err(Unspecified);
            }
        }
        Ok(&self.key)
    }
}

/// A key's `RSASSA-PSS-params`. A hash is `None` if no [`RsaParameters`]
/// verifies PSS with it: SHA-1, the default, or SHA-224.
#[derive(Clone, Copy)]
struct Params {
    hash: Option<AlgorithmId>,
    mgf1_hash: Option<AlgorithmId>,
    min_salt_len: u64,
}

impl Params {
    /// As AWS-LC's `RSASSA_PSS_parse_params`, which also takes a field written
    /// out with its default value, though DER omits it.
    fn parse(input: &[u8]) -> Option<Self> {
        let (fields, []) = der(0x30, input)? else {
            return None;
        };
        let (hash_field, fields) = field(0xa0, fields)?;
        let (mgf_field, fields) = field(0xa1, fields)?;
        let (salt_field, fields) = field(0xa2, fields)?;
        let (trailer_field, []) = field(0xa3, fields)? else {
            return None;
        };

        let hash = match hash_field {
            Some(algorithm) => pss_hash(algorithm)?,
            None => None,
        };
        let mgf1_hash = match mgf_field {
            Some(algorithm) => {
                let (algorithm, []) = der(0x30, algorithm)? else {
                    return None;
                };
                let (ID_MGF1, algorithm) = der(0x06, algorithm)? else {
                    return None;
                };
                pss_hash(algorithm)?
            }
            None => None,
        };
        let min_salt_len = match salt_field {
            // AWS-LC reads an `int64_t`, so eight bytes with the sign bit.
            Some(integer) => match der(0x02, integer)? {
                (len, []) if len.len() <= 8 => unsigned(len)?
                    .iter()
                    .fold(0, |len, &byte| (len << 8) | u64::from(byte)),
                _ => return None,
            },
            None => 20,
        };
        // `trailerFieldBC`, the only one there is.
        if !matches!(trailer_field, None | Some([0x02, 1, 1])) {
            return None;
        }
        Some(Self {
            hash,
            mgf1_hash,
            min_salt_len,
        })
    }
}

/// The contents of the optional field tagged `tag` that may start `input`, and
/// the bytes after it.
fn field(tag: u8, input: &[u8]) -> Option<(Option<&[u8]>, &[u8])> {
    match input.first() == Some(&tag) {
        true => der(tag, input).map(|(contents, rest)| (Some(contents), rest)),
        false => Some((None, input)),
    }
}

/// The hash `input`, one `AlgorithmIdentifier`, names, if AWS-LC knows it.
/// Its parameters may be absent or `NULL`.
#[expect(
    clippy::option_option,
    reason = "a hash unknown to AWS-LC is malformed, and one no algorithm uses is not"
)]
fn pss_hash(input: &[u8]) -> Option<Option<AlgorithmId>> {
    let (algorithm, []) = der(0x30, input)? else {
        return None;
    };
    let (oid, [] | [0x05, 0]) = der(0x06, algorithm)? else {
        return None;
    };
    if oid == ID_SHA1 {
        return Some(None);
    }
    match oid.strip_prefix(HASH_ALGS)? {
        [1] => Some(Some(AlgorithmId::SHA256)),
        [2] => Some(Some(AlgorithmId::SHA384)),
        [3] => Some(Some(AlgorithmId::SHA512)),
        [4] => Some(None),
        _ => None,
    }
}
