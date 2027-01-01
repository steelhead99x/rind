// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::Error;
use crate::error::KeyFormatError;
use crate::high::asn1::{self, der};
use crate::high::hash::{self, Hash};
use crate::high::{pkcs1, pkcs8, spki};
use crate::low::{Entry, PosInt, ct};
use crate::mid::rng::SystemRandom;
use crate::mid::rsa_key_size::RsaKeySize;
use crate::mid::{rsa_priv, rsa_pub};

/// The longest PKCS#1 `RSAPublicKey`: the modulus and its DER framing, with
/// room for the exponent.
pub(crate) const MAX_PUBLIC_KEY_LEN: usize = rsa_pub::MAX_PUBLIC_MODULUS_BYTES + 64;

/// The longest `SubjectPublicKeyInfo`: the longest `RSAPublicKey` after
/// `id-RSASSA-PSS` with its parameters, the longest identifier rind writes.
pub(crate) const MAX_SPKI_LEN: usize = MAX_PUBLIC_KEY_LEN + 96;

/// The longest PKCS#8 private key: an `RSAPrivateKey` in an octet string,
/// after its version and algorithm identifier.
pub(crate) const MAX_PKCS8_LEN: usize = SigningKey::MAX_PKCS1_BUFFER_LEN + 64;

/// The algorithms an RSA key's `SubjectPublicKeyInfo` or PKCS#8 may name,
/// all for the same key, as aws-lc takes them: `rsaEncryption`, RFC 4055's
/// `id-RSAES-OAEP`, and X.509's `id-ea-rsa`.
///
/// A macro rather than a `static` or `const`, whose references Aeneas cannot
/// translate, so `proofs/` can prove RSA key loading.
macro_rules! key_algorithms {
    () => {
        [
            &$crate::high::asn1::oid::rsaEncryption,
            &$crate::high::asn1::oid::id_RSAES_OAEP,
            &$crate::high::asn1::oid::id_ea_rsa,
        ]
    };
}
pub(crate) use key_algorithms;

/// Reads a big-endian public exponent for `RsaPublicKey::new` to bound; one
/// too wide for a `u64` is far past that bound.
///
/// By index rather than folding through a closure, which Aeneas cannot
/// translate, so `proofs/` can prove RSA key loading.
#[expect(
    clippy::needless_range_loop,
    reason = "Aeneas cannot translate the iterator it suggests"
)]
#[expect(clippy::indexing_slicing, reason = "i < e.len() from the range")]
fn public_exponent(e: &[u8]) -> Result<u64, Error> {
    if e.len() > 8 {
        return Err(KeyFormatError::RsaExponent.into());
    }
    let mut value = 0;
    for i in 0..e.len() {
        value = (value << 8) | u64::from(e[i]);
    }
    Ok(value)
}

/// [`pkcs1_components`] of the key in `SubjectPublicKeyInfo` DER, whose
/// algorithm must be one of [`key_algorithms!`] with `NULL` parameters, as RFC
/// 3279 section 2.3.1 requires for `rsaEncryption`, or none, which aws-lc
/// also takes.
fn spki_components(bytes: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (algorithm, key) = match spki::parse(bytes) {
        Ok(spki) => spki,
        Err(e) => return Err(KeyFormatError::Asn1(e).into()),
    };
    if !algorithm.oid.is_one_of(&key_algorithms!()) {
        return Err(KeyFormatError::MismatchedSpkiAlgorithm.into());
    }
    // Apart from the algorithm's check, which Aeneas cannot join with this
    // one.
    match algorithm.parameters {
        None | Some(asn1::Any::Null) => {}
        _ => return Err(KeyFormatError::MismatchedSpkiAlgorithm.into()),
    }
    pkcs1_components(key)
}

/// The big-endian modulus and exponent of PKCS#1 `RSAPublicKey` DER, refused
/// if either is negative.
///
/// This format is defined in
/// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#appendix-A.1.1).
fn pkcs1_components(bytes: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (n, e) = match der::read_int_pair(bytes) {
        Ok(key) => key,
        Err(e) => return Err(KeyFormatError::Asn1(e).into()),
    };
    if der::is_negative(n) {
        return Err(KeyFormatError::RsaModulus.into());
    }
    if der::is_negative(e) {
        return Err(KeyFormatError::RsaExponent.into());
    }
    Ok((n, e))
}

/// How long an RSASSA-PSS salt is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PssSalt {
    /// The hash's length.
    Hash,
    /// The longest the modulus allows.
    Max,
    /// This many bytes.
    Len(u16),
}

impl PssSalt {
    /// The salt length for an `em_len`-byte encoded message and an
    /// `h_len`-byte hash, which may not fit it.
    fn len(self, em_len: usize, h_len: usize) -> usize {
        match self {
            Self::Hash => h_len,
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "h_len is a hash length, at most 64"
            )]
            Self::Max => em_len.saturating_sub(h_len + 2),
            Self::Len(len) => len.into(),
        }
    }
}

/// An RSA verification public key.
///
/// Keys supported by this library have public moduli between
/// 1024- and 8192-bits; each verification algorithm may set a higher floor.
#[derive(Clone, Debug)]
pub(crate) struct VerifyingKey(rsa_pub::RsaPublicKey);

impl VerifyingKey {
    /// Loads an RSA public key from its big-endian modulus and exponent.
    ///
    /// A leading zero byte in either is refused, as ring and aws-lc-rs do.
    pub(crate) fn from_components(n: &[u8], e: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_public();
        if n.first() == Some(&0) || e.first() == Some(&0) {
            return Err(KeyFormatError::LeadingZero.into());
        }
        Self::from_unsigned(n, e)
    }

    /// Decodes an RSA public key from `SubjectPublicKeyInfo` DER.
    pub(crate) fn from_spki_der(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_public();
        // A `match` rather than `?` on the borrowed pair, whose translation
        // `proofs/` cannot check. The compiled code is the same.
        match spki_components(bytes) {
            Ok((n, e)) => Self::from_unsigned(n, e),
            Err(err) => Err(err),
        }
    }

    /// Decodes an RSA public verification key from PKCS#1 DER format.
    ///
    /// This format is defined in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#appendix-A.1.1).
    pub(crate) fn from_pkcs1_der(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_public();
        let (n, e) = pkcs1_components(bytes)?;
        Self::from_unsigned(n, e)
    }

    /// The ranges of the normalized public components in the PKCS#1 encoding.
    pub(crate) fn component_ranges(&self, der_len: usize) -> [usize; 4] {
        self.0.component_ranges(der_len)
    }

    /// Loads an RSA public key from its big-endian modulus and exponent,
    /// which may have leading zero bytes, as DER's do when the top bit is set.
    fn from_unsigned(n: &[u8], e: &[u8]) -> Result<Self, Error> {
        Ok(Self(rsa_pub::RsaPublicKey::new(n, public_exponent(e)?)?))
    }

    /// Encodes this RSA verification key in SubjectPublicKeyInfo DER format.
    ///
    /// The `SubjectPublicKeyInfo.algorithm` identifier is `rsaEncryption`.
    ///
    /// `output` is the output buffer, and the encoding is written to the start
    /// of this buffer.  An error is returned if the encoding is larger than
    /// the supplied buffer.  Otherwise, on success, the range containing the
    /// encoding is returned.
    pub(crate) fn to_spki_der<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_public();

        let mut pub_key_buffer = [0u8; MAX_PUBLIC_KEY_LEN];
        let pub_key_buffer = self.to_pkcs1_der(&mut pub_key_buffer)?;

        spki::encode(
            pub_key_buffer,
            &asn1::oid::rsaEncryption,
            Some(asn1::Any::Null),
            output,
        )
    }

    /// Encodes this RSA verification key to PKCS#1 DER format.
    ///
    /// `output` is the output buffer, and the encoding is written to the start
    /// of this buffer.  An error is returned if the encoding is larger than
    /// the supplied buffer.  Otherwise, on success, the range containing the
    /// encoding is returned.
    pub(crate) fn to_pkcs1_der<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_public();

        let mut buffer = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES + 1];
        #[expect(
            clippy::question_mark,
            reason = "Aeneas cannot translate ? on a mutable slice (UPSTREAM.md, \"Aeneas cannot translate several kinds of Rust\")"
        )]
        let public_modulus = match self.0.modulus().to_bytes_asn1(&mut buffer) {
            Ok(bytes) => bytes,
            Err(err) => return Err(err),
        };
        let public_exponent = self.0.e.to_be_bytes();

        let used = match der::write_uint_pair(output, public_modulus, &public_exponent) {
            Ok(used) => used,
            Err(_) => return Err(Error::WrongLength),
        };
        #[expect(
            clippy::indexing_slicing,
            reason = "write_uint_pair returns the bytes it wrote into output, so used <= output.len()"
        )]
        Ok(&output[..used])
    }

    /// Returns the public modulus length, in bits.
    pub(crate) fn modulus_len_bits(&self) -> usize {
        self.0.modulus_len_bits()
    }

    /// Verifies `signature`, using RSASSA-PKCS1-v1_5 with SHA-1.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-1 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pkcs1_sha1(&self, signature: &[u8], message: &[u8]) -> Result<(), Error> {
        let _entry = Entry::new_public();
        let hash = hash::LegacySha1::hash(message);
        self._verify_pkcs1(signature, pkcs1::DIGESTINFO_SHA1, hash.as_ref())
    }

    /// Verifies `signature`, using RSASSA-PKCS1-v1_5 with SHA-256.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-256 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pkcs1_sha256(
        &self,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        let hash = hash::Sha256::hash(message);
        self._verify_pkcs1(signature, pkcs1::DIGESTINFO_SHA256, hash.as_ref())
    }

    /// Verifies `signature`, using RSASSA-PKCS1-v1_5 with SHA-384.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-384 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pkcs1_sha384(
        &self,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        let hash = hash::Sha384::hash(message);
        self._verify_pkcs1(signature, pkcs1::DIGESTINFO_SHA384, hash.as_ref())
    }

    /// Verifies `signature`, using RSASSA-PKCS1-v1_5 with SHA-512.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-512 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pkcs1_sha512(
        &self,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        let hash = hash::Sha512::hash(message);
        self._verify_pkcs1(signature, pkcs1::DIGESTINFO_SHA512, hash.as_ref())
    }

    fn _verify_pkcs1(
        &self,
        signature: &[u8],
        digest_info: &[u8],
        hash: &[u8],
    ) -> Result<(), Error> {
        if signature.len() != self.0.modulus_len_bytes() {
            return Err(Error::BadSignature);
        }
        let mut m_bytes = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "a loaded modulus has at most MAX_PUBLIC_MODULUS_BYTES bytes"
        )]
        let m_bytes = &mut m_bytes[..signature.len()];
        self.0
            .public_op_bytes(signature, m_bytes)
            .map_err(|_| Error::BadSignature)?;

        let mut actual_m = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "a loaded modulus has at most MAX_PUBLIC_MODULUS_BYTES bytes"
        )]
        let actual_m = &mut actual_m[..self.0.modulus_len_bytes()];
        pkcs1::encode_pkcs1_sig(actual_m, digest_info, hash);

        match actual_m == m_bytes {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }

    /// Verifies `signature`, using RSASSA-PSS with SHA-256 and a salt of
    /// `salt`'s length, or any length for `None`.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-256 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    ///
    /// RSASSA-PSS is described in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#section-8.1).
    pub(crate) fn verify_pss_sha256(
        &self,
        salt: Option<PssSalt>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        self._verify_pss::<hash::Sha256>(salt, signature, message)
    }

    /// Verifies `signature`, using RSASSA-PSS with SHA-384 and a salt of
    /// `salt`'s length, or any length for `None`.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-384 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pss_sha384(
        &self,
        salt: Option<PssSalt>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        self._verify_pss::<hash::Sha384>(salt, signature, message)
    }

    /// Verifies `signature`, using RSASSA-PSS with SHA-512 and a salt of
    /// `salt`'s length, or any length for `None`.
    ///
    /// `message` is the (unhashed) signed message.  It is hashed
    /// using SHA-512 by this function.
    ///
    /// [`Error::BadSignature`] is returned if the signature is invalid.
    pub(crate) fn verify_pss_sha512(
        &self,
        salt: Option<PssSalt>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        self._verify_pss::<hash::Sha512>(salt, signature, message)
    }

    fn _verify_pss<H: Hash>(
        &self,
        salt: Option<PssSalt>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        self.verify_pss_digest::<H>(salt, signature, H::hash(message).as_ref())
    }

    /// Verifies `signature` as [`Self::verify_pss_sha256`] and its siblings
    /// do, over a message whose `H` digest is `hash`.
    pub(crate) fn verify_pss_digest<H: Hash>(
        &self,
        salt: Option<PssSalt>,
        signature: &[u8],
        hash: &[u8],
    ) -> Result<(), Error> {
        let k = self.0.modulus_len_bytes();
        if signature.len() != k {
            return Err(Error::BadSignature);
        }
        let mut m = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "a loaded modulus has at most MAX_PUBLIC_MODULUS_BYTES bytes"
        )]
        let m = &mut m[..k];
        self.0
            .public_op_bytes(signature, m)
            .map_err(|_| Error::BadSignature)?;

        // RFC 8017 section 8.1.2: EM is only `ceil(emBits / 8)` octets, one
        // fewer than the modulus when its bit length is one more than a
        // multiple of eight, and `m` must fit them.
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "a loaded modulus has at least 1017 bits"
        )]
        let em_bits = self.0.modulus_len_bits() - 1;
        let em_len = em_bits.div_ceil(8);
        #[expect(clippy::indexing_slicing, reason = "m is k >= 128 bytes")]
        let top = m[0];
        if em_len < k && top != 0 {
            return Err(Error::BadSignature);
        }
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "em_bits < 8 k, so em_len <= k"
        )]
        let em = &mut m[k - em_len..];

        let s_len = salt.map(|salt| salt.len(em.len(), hash.len()));
        pkcs1::verify_pss_sig::<H>(em, em_bits, hash, s_len)
    }

    /// Encrypts `message` with RSAES-OAEP, using `H` and MGF1 with `H`,
    /// into the front of `ciphertext`, as long as the modulus.
    ///
    /// A message longer than [`pkcs1::oaep_max_message_len`] is refused
    /// with [`Error::WrongLength`].
    ///
    /// RSAES-OAEP is described in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#section-7.1.1).
    pub(crate) fn encrypt_oaep<'a, H: Hash>(
        &self,
        ciphertext: &'a mut [u8],
        message: &[u8],
        label: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let k = self.0.modulus_len_bytes();
        let Some(ciphertext) = ciphertext.get_mut(..k) else {
            return Err(Error::WrongLength);
        };

        let mut em = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "k is a loaded modulus length, at most em.len()"
        )]
        let em = &mut em[..k];
        pkcs1::encode_oaep::<H>(em, &mut SystemRandom, message, label)?;

        // `m` is below the modulus, as EM's first octet is zero.
        let m = PosInt::from_secret_bytes(em)?;
        let c = ct::into_public(self.0.public_op(m)?);
        i2osp(&c, ciphertext)?;
        Ok(ciphertext)
    }
}

/// An RSA private key's big-endian integers, as RFC 8017 names them.
pub(crate) struct Components<'a> {
    pub(crate) n: &'a [u8],
    pub(crate) e: &'a [u8],
    pub(crate) d: &'a [u8],
    pub(crate) p: &'a [u8],
    pub(crate) q: &'a [u8],
    pub(crate) dp: &'a [u8],
    pub(crate) dq: &'a [u8],
    pub(crate) qi: &'a [u8],
}

/// The sign bit of a private key's INTEGER, read without branching on it:
/// whether there is a first byte depends only on the public length.
fn sign_bit(x: &[u8]) -> u8 {
    match x.first() {
        Some(&b) => b >> 7,
        None => 0,
    }
}

/// Reads an `RSAPrivateKey`'s integers as two's complement, and whether it
/// is a multi-prime key, whose further primes it does not read.
fn read_private(der: &[u8]) -> Result<(bool, Components<'_>), asn1::Error> {
    let (body, after) = der::read_seq(der)?;
    let (multi, rest) = der::read_version(body)?;
    let (n, rest) = der::read_int(rest)?;
    let (e, rest) = der::read_int(rest)?;
    let (d, rest) = der::read_secret_int(rest)?;
    let (p, rest) = der::read_secret_int(rest)?;
    let (q, rest) = der::read_secret_int(rest)?;
    let (dp, rest) = der::read_secret_int(rest)?;
    let (dq, rest) = der::read_secret_int(rest)?;
    let (qi, rest) = der::read_secret_int(rest)?;
    der::end(rest)?;
    der::end(after)?;
    Ok((
        multi,
        Components {
            n,
            e,
            d,
            p,
            q,
            dp,
            dq,
            qi,
        },
    ))
}

/// Writes a two-prime `RSAPrivateKey`.
fn write_private(c: &Components<'_>, out: &mut [u8]) -> Result<usize, asn1::Error> {
    let len = der::uint_len(&[])
        .saturating_add(der::uint_len(c.n))
        .saturating_add(der::uint_len(c.e))
        .saturating_add(der::uint_len(c.d))
        .saturating_add(der::uint_len(c.p))
        .saturating_add(der::uint_len(c.q))
        .saturating_add(der::uint_len(c.dp))
        .saturating_add(der::uint_len(c.dq))
        .saturating_add(der::uint_len(c.qi));
    let pos = der::write_seq(out, 0, len)?;
    let pos = der::write_uint(out, pos, &[])?;
    let pos = der::write_uint(out, pos, c.n)?;
    let pos = der::write_uint(out, pos, c.e)?;
    let pos = der::write_uint(out, pos, c.d)?;
    let pos = der::write_uint(out, pos, c.p)?;
    let pos = der::write_uint(out, pos, c.q)?;
    let pos = der::write_uint(out, pos, c.dp)?;
    let pos = der::write_uint(out, pos, c.dq)?;
    der::write_uint(out, pos, c.qi)
}

/// The big-endian components of PKCS#1 `RSAPrivateKey` DER, refused unless
/// it is a two-prime key whose integers are all nonnegative.
///
/// This format is defined in
/// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#appendix-A.1.2).
fn private_components(bytes: &[u8]) -> Result<Components<'_>, Error> {
    let (multi, c) = match read_private(bytes) {
        Ok(key) => key,
        Err(e) => return Err(KeyFormatError::Asn1(e).into()),
    };
    if multi {
        return Err(KeyFormatError::MultiPrimeRsa.into());
    }
    if der::is_negative(c.n) {
        return Err(KeyFormatError::RsaModulus.into());
    }
    if der::is_negative(c.e) {
        return Err(KeyFormatError::RsaExponent.into());
    }
    // The private integers are secret: only whether one is negative, as
    // aws-lc refuses, is revealed, as a word rather than a compared bool.
    let primes = sign_bit(c.p) | sign_bit(c.q);
    if ct::into_public(u64::from(primes)) != 0 {
        return Err(KeyFormatError::RsaPrimes.into());
    }
    // One that is negative cannot agree with the others.
    let others = sign_bit(c.d) | sign_bit(c.dp) | sign_bit(c.dq) | sign_bit(c.qi);
    if ct::into_public(u64::from(others)) != 0 {
        return Err(KeyFormatError::MismatchedRsaComponents.into());
    }
    Ok(c)
}

/// [`private_components`] of the `RSAPrivateKey` in PKCS#8 DER, whose
/// algorithm must be one of [`key_algorithms!`] with `NULL` parameters, as
/// aws-lc requires, and which holds no public key.
fn pkcs8_private_components(bytes: &[u8]) -> Result<Components<'_>, Error> {
    let key = pkcs8::Key::decode(bytes, &key_algorithms!(), Some(asn1::Any::Null))?;
    private_components(key.v1_private_key()?)
}

/// An RSA signing private key.
///
/// Keys supported by this library have public moduli between
/// 2047- and 8192-bits.  Only two-prime RSA keys are supported.
pub(crate) struct SigningKey(rsa_priv::RsaPrivateKey);

impl SigningKey {
    /// Generates a new RSA signing key.
    ///
    /// `size` is the desired key size.  This library supports a selection of common key sizes.
    ///
    /// Key generation is a slow process, especially for larger key sizes.  As an indication,
    /// an 2048-bit key takes about 30 milliseconds, while an 8192-bit key may take 15 seconds or more.
    /// The time required is non-deterministic, and does not have an upper bound.
    /// It is constant in the primes, revealing only which candidates are discarded.
    pub(crate) fn generate(size: RsaKeySize) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        Ok(Self(rsa_priv::RsaPrivateKey::generate(
            size,
            &mut SystemRandom,
            &mut SystemRandom,
        )?))
    }

    /// Decodes an RSA signing key from PKCS#1 DER format.
    ///
    /// This format is defined in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#appendix-A.1.2).
    pub(crate) fn from_pkcs1_der(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        Self::from_unsigned(&private_components(bytes)?)
    }

    /// Loads an RSA signing key from its big-endian components.
    ///
    /// A leading zero byte in `n` or `e` is refused, as ring and aws-lc-rs
    /// do. The private components are read at the width of their bytes, so
    /// their leading zero bytes reveal nothing.
    pub(crate) fn from_components(components: &Components<'_>) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        if components.n.first() == Some(&0) || components.e.first() == Some(&0) {
            return Err(KeyFormatError::LeadingZero.into());
        }
        Self::from_unsigned(components)
    }

    /// Loads an RSA signing key from its big-endian components.
    // `match`es rather than `map_err` closures, which `proofs/` cannot
    // translate. The compiled code is the same.
    fn from_unsigned(c: &Components<'_>) -> Result<Self, Error> {
        let n = match PosInt::from_bytes(c.n) {
            Ok(n) => n,
            Err(_) => return Err(KeyFormatError::RsaModulus.into()),
        };
        let e = public_exponent(c.e)?;

        // The private integers are secret: only whether one is too wide for
        // its slot is revealed, read at the width of its bytes.
        fn secret<const N: usize>(
            x: &[u8],
            err: KeyFormatError,
        ) -> Result<PosInt<N>, KeyFormatError> {
            match PosInt::from_secret_bytes(x) {
                Ok(x) => Ok(x),
                Err(_) => Err(err),
            }
        }
        let p = secret(c.p, KeyFormatError::RsaPrimes)?;
        let q = secret(c.q, KeyFormatError::RsaPrimes)?;
        // A component too wide cannot agree with the others.
        let mismatched = KeyFormatError::MismatchedRsaComponents;
        let d = secret(c.d, mismatched)?;
        let dp = secret(c.dp, mismatched)?;
        let dq = secret(c.dq, mismatched)?;
        let iqmp = secret(c.qi, mismatched)?;

        let priv_key = rsa_priv::RsaPrivateKey::new(p, q, d, dp, dq, iqmp, n, e)?;
        Ok(Self(priv_key))
    }

    /// Encodes an RSA signing key to PKCS#1 DER format.
    ///
    /// `output` is the output buffer, and the encoding is written to the start
    /// of this buffer.  An error is returned if the encoding is larger than
    /// the supplied buffer.  Otherwise, on success, the range containing the
    /// encoding is returned.
    pub(crate) fn to_pkcs1_der<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();

        let mut buf = rsa_priv::RsaComponentsBuffer::default();
        let components = self.0.encode_components(&mut buf)?;

        let used = write_private(
            &Components {
                n: components.public_modulus,
                e: components.public_exponent,
                d: components.d,
                p: components.p,
                q: components.q,
                dp: components.dp,
                dq: components.dq,
                qi: components.iqmp,
            },
            output,
        )
        .map_err(|_| Error::WrongLength)?;

        output.get(..used).ok_or(Error::WrongLength)
    }

    // this is an over-estimate
    const MAX_PKCS1_BUFFER_LEN: usize = rsa_priv::RsaComponentsBuffer::LEN + 128;

    /// Encodes an RSA signing key to PKCS#8 DER format.
    ///
    /// `output` is the output buffer, and the encoding is written to the start
    /// of this buffer.  An error is returned if the encoding is larger than
    /// the supplied buffer.  Otherwise, on success, the range containing the
    /// encoding is returned.
    pub(crate) fn to_pkcs8_der<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();

        let mut pkcs1_buffer = [0u8; Self::MAX_PKCS1_BUFFER_LEN];

        let bytes = pkcs8::Key::construct(
            self.to_pkcs1_der(&mut pkcs1_buffer)?,
            None,
            asn1::oid::rsaEncryption.clone(),
            Some(asn1::Any::Null),
        )
        .encode(output)?;
        Ok(bytes)
    }

    /// Decodes an RSA signing key from PKCS#8 DER format.
    ///
    /// This format is defined in
    /// [RFC5208](https://datatracker.ietf.org/doc/html/rfc5208#section-5)
    /// (and earlier standards, including the original PKCS#8 standard).
    ///
    /// `privateKeyAlgorithm` inside this encoding must be one of
    /// [`key_algorithms!`] with `NULL` parameters, as aws-lc requires.
    pub(crate) fn from_pkcs8_der(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        Self::from_unsigned(&pkcs8_private_components(bytes)?)
    }

    /// Returns the matching public key.
    pub(crate) fn public_key(&self) -> VerifyingKey {
        let _entry = Entry::new_public();
        VerifyingKey(self.0.public_key())
    }

    /// Returns the public modulus length, in bytes.
    pub(crate) fn modulus_len_bytes(&self) -> usize {
        let _entry = Entry::new_public();
        self.0.public_key().modulus_len_bytes()
    }

    /// The bit lengths of the primes `p` and `q`.
    pub(crate) fn prime_bits(&self) -> [usize; 2] {
        let _entry = Entry::new_public();
        self.0.prime_bits()
    }

    /// Signs `message`, using RSASSA-PKCS1-v1_5 with SHA-256.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    ///
    /// RSASSA-PKCS1-v1_5 is described in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#section-8.2).
    pub(crate) fn sign_pkcs1_sha256<'a>(
        &self,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let hash = hash::Sha256::hash(message);
        self._sign_pkcs1(signature, pkcs1::DIGESTINFO_SHA256, hash.as_ref())
    }

    /// Signs `message`, using RSASSA-PKCS1-v1_5 with SHA-384.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    pub(crate) fn sign_pkcs1_sha384<'a>(
        &self,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let hash = hash::Sha384::hash(message);
        self._sign_pkcs1(signature, pkcs1::DIGESTINFO_SHA384, hash.as_ref())
    }

    /// Signs `message`, using RSASSA-PKCS1-v1_5 with SHA-512.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    pub(crate) fn sign_pkcs1_sha512<'a>(
        &self,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let hash = hash::Sha512::hash(message);
        self._sign_pkcs1(signature, pkcs1::DIGESTINFO_SHA512, hash.as_ref())
    }

    /// Signs `message`, using RSASSA-PSS with SHA-256 and a salt of `salt`'s
    /// length, refusing the key if its modulus is too short for it.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    ///
    /// RSASSA-PSS is described in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#section-8.1).
    pub(crate) fn sign_pss_sha256<'a>(
        &self,
        salt: PssSalt,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        self._sign_pss::<hash::Sha256>(salt, signature, message)
    }

    /// Signs `message`, using RSASSA-PSS with SHA-384 and a salt of `salt`'s
    /// length, refusing the key if its modulus is too short for it.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    pub(crate) fn sign_pss_sha384<'a>(
        &self,
        salt: PssSalt,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        self._sign_pss::<hash::Sha384>(salt, signature, message)
    }

    /// Signs `message`, using RSASSA-PSS with SHA-512 and a salt of `salt`'s
    /// length, refusing the key if its modulus is too short for it.
    ///
    /// The signature is written to the front of `signature`, is
    /// precisely [`Self::modulus_len_bytes()`] in length, and
    /// then the written-to slice is returned.
    pub(crate) fn sign_pss_sha512<'a>(
        &self,
        salt: PssSalt,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        self._sign_pss::<hash::Sha512>(salt, signature, message)
    }

    fn _sign_pkcs1<'a>(
        &self,
        signature: &'a mut [u8],
        digest_info: &[u8],
        hash: &[u8],
    ) -> Result<&'a [u8], Error> {
        if signature.len() < self.0.modulus_len_bytes() {
            return Err(Error::WrongLength);
        }

        let mut m = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "a loaded modulus has at most MAX_PUBLIC_MODULUS_BYTES bytes"
        )]
        let m = &mut m[..self.0.modulus_len_bytes()];
        pkcs1::encode_pkcs1_sig(m, digest_info, hash);

        let m = PosInt::from_bytes(m)?;
        let c = ct::into_public(self.0.private_op(&m)?);
        self.to_signature(&c, signature)
    }

    fn _sign_pss<'a, H: Hash>(
        &self,
        salt: PssSalt,
        signature: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        if signature.len() < self.0.modulus_len_bytes() {
            return Err(Error::WrongLength);
        }

        let hash = H::hash(message);

        // RFC 8017 section 8.1.1: EM is only `ceil(emBits / 8)` octets, one
        // fewer than the modulus when its bit length is one more than a
        // multiple of eight.
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "a loaded modulus has at least 1017 bits"
        )]
        let em_bits = self.0.modulus_len_bits() - 1;
        let mut em = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "a loaded modulus has at most 8192 bits, so ceil(em_bits / 8) <= em.len()"
        )]
        let em = &mut em[..em_bits.div_ceil(8)];

        let s_len = salt.len(em.len(), hash.as_ref().len());
        pkcs1::encode_pss_sig::<H>(em, em_bits, &mut SystemRandom, hash.as_ref(), s_len)?;
        // The salt is random, but the encoding is public: the public key
        // recovers it, salt included, from the signature.
        ct::public_slice(em);
        let m = PosInt::from_bytes(em)?;
        let c = ct::into_public(self.0.private_op(&m)?);
        self.to_signature(&c, signature)
    }

    /// Decrypts `ciphertext` with RSAES-OAEP, using `H` and MGF1 with `H`,
    /// into the front of `plaintext`, which must hold
    /// [`pkcs1::oaep_max_message_len`] bytes.
    ///
    /// Every failure but [`Error::Fault`] is [`Error::DecryptFailed`],
    /// which reveals nothing of the decrypted value.
    ///
    /// RSAES-OAEP is described in
    /// [RFC8017](https://datatracker.ietf.org/doc/html/rfc8017#section-7.1.2).
    pub(crate) fn decrypt_oaep<'a, H: Hash>(
        &self,
        plaintext: &'a mut [u8],
        ciphertext: &[u8],
        label: &[u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        // 1b.  If the length of the ciphertext C is not k octets, output
        //      "decryption error" and stop.
        let k = self.0.modulus_len_bytes();
        if ciphertext.len() != k {
            return Err(Error::DecryptFailed);
        }

        // 2a.  Convert the ciphertext C to an integer ciphertext
        //      representative c.
        // 2b.  Apply the RSADP decryption primitive, which refuses a c not
        //      below the modulus.
        let c = PosInt::from_bytes(ciphertext).map_err(|_| Error::DecryptFailed)?;
        let m = self.0.private_op(&c).map_err(|e| match e {
            Error::Fault => Error::Fault,
            _ => Error::DecryptFailed,
        })?;

        // 2c.  Convert the message representative m to an encoded message
        //      EM of length k octets, which `m` below the modulus fits.
        let mut em = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
        #[expect(
            clippy::indexing_slicing,
            reason = "k is a loaded modulus length, at most em.len()"
        )]
        let em = &mut em[..k];
        i2osp(&m, em)?;

        pkcs1::decode_oaep::<H>(em, label, plaintext)
    }

    /// Writes `c` to the front of `signature` in exactly the modulus length.
    fn to_signature<'a, const N: usize>(
        &self,
        c: &PosInt<N>,
        signature: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let Some(signature) = signature.get_mut(..self.0.modulus_len_bytes()) else {
            return Err(Error::WrongLength);
        };
        i2osp(c, signature)?;
        Ok(signature)
    }
}

/// This is I2OSP: writes `x` to all of `out`, big-endian, however many of its
/// leading bytes are zero, and refuses an `x` that does not fit.
///
/// Constant time in `x`, apart from whether it fits.
///
/// Its excess is read by index rather than folded through a closure, and it
/// returns nothing borrowed, which Aeneas cannot translate past a `?`, so
/// `proofs/` can prove RSA verification.
#[expect(
    clippy::needless_range_loop,
    reason = "Aeneas cannot translate the iterator it suggests"
)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < excess.len() from the range, and the split leaves bytes.len() <= out.len()"
)]
fn i2osp<const N: usize>(x: &PosInt<N>, out: &mut [u8]) -> Result<(), Error> {
    let mut bytes = [0u8; rsa_pub::MAX_PUBLIC_MODULUS_BYTES];
    let bytes = x.to_bytes(&mut bytes)?;
    let (excess, bytes) = bytes.split_at(bytes.len().saturating_sub(out.len()));
    let mut any = 0;
    for i in 0..excess.len() {
        any |= excess[i];
    }
    if ct::into_public(any) != 0 {
        return Err(Error::WrongLength);
    }

    let (zeroes, value) = out.split_at_mut(out.len() - bytes.len());
    zeroes.fill(0);
    value.copy_from_slice(bytes);
    Ok(())
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;

    use super::*;
    use crate::high::asn1::test::{rsa_private, tlv};
    use crate::high::hmac_drbg::HmacDrbg;
    use crate::mid::rng::SliceRandomSource;
    use crate::test::{Acvp, acvp};

    /// Verifies each test's signature under its group's key, returning
    /// `None` for a group whose public exponent rind refuses: above 33 bits,
    /// as aws-lc refuses.
    fn acvp_verify(group: &serde_json::Value, test: &serde_json::Value) -> Option<bool> {
        let e = group.hex("e");
        let key = VerifyingKey::from_components(&group.hex("n"), &e);
        if e.len() * 8 - e[0].leading_zeros() as usize > 33 {
            assert_eq!(key.err(), Some(KeyFormatError::RsaExponent.into()));
            return None;
        }
        let key = key.unwrap();
        let (signature, message) = (test.hex("signature"), test.hex("message"));
        let salt = Some(PssSalt::Len(u16::try_from(group.int("saltLen")).unwrap()));
        let result = match (group.str("sigType"), group.str("hashAlg")) {
            ("pkcs1v1.5", "SHA2-256") => key.verify_pkcs1_sha256(&signature, &message),
            ("pkcs1v1.5", "SHA2-384") => key.verify_pkcs1_sha384(&signature, &message),
            ("pkcs1v1.5", "SHA2-512") => key.verify_pkcs1_sha512(&signature, &message),
            ("pss", "SHA2-256") => key.verify_pss_sha256(salt, &signature, &message),
            ("pss", "SHA2-384") => key.verify_pss_sha384(salt, &signature, &message),
            ("pss", "SHA2-512") => key.verify_pss_sha512(salt, &signature, &message),
            other => panic!("unexpected signature type {other:?}"),
        };
        if group.str("sigType") == "pss" {
            assert_eq!(group.str("maskFunction"), "mgf1");
        }
        Some(result.is_ok())
    }

    #[test]
    fn acvp_sig_ver() {
        for group in acvp("RSA-SigVer-FIPS186-5") {
            for test in group.tests() {
                if let Some(valid) = acvp_verify(&group, test) {
                    assert_eq!(valid, test.flag("testPassed"), "{}", test.str("reason"));
                }
            }
        }
    }

    /// ACVP's signing answers come from keys it does not publish, so they
    /// are checked as a validator checks a signer's: they must verify.
    #[test]
    fn acvp_sig_gen() {
        for group in acvp("RSA-SigGen-FIPS186-5") {
            for test in group.tests() {
                assert_ne!(acvp_verify(&group, test), Some(false));
            }
        }
    }

    // Where the CPU runs pyca/verified-garbage's IFMA routines, they agree
    // with rind's own arithmetic on every fixture key, each size and shape
    // of prime, for edge and random inputs, and the public operation for
    // exponents of each size it takes.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    fn ifma_matches_rind() {
        let keys = [
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2048.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2048-q-above-p.der")),
            SigningKey::from_pkcs8_der(include_bytes!("rsa/rsa2049.pkcs8.der")),
            SigningKey::from_pkcs8_der(include_bytes!("rsa/rsa2050.pkcs8.der")),
            SigningKey::from_pkcs8_der(include_bytes!("rsa/rsa2056.pkcs8.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2086-unbalanced.der")),
            SigningKey::from_pkcs8_der(include_bytes!("rsa/rsa2560.pkcs8.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa3072.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa4096.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa6144.der")),
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa8192.der")),
        ];
        let mut drbg = HmacDrbg::<hash::Sha256>::new(b"ifma_matches_rind", b"", b"");
        let (mut public_ran, mut crt_ran) = (0, 0);
        let mut cpu = false;
        for key in keys {
            let key = key.unwrap();
            let n = key.0.public_key().modulus();
            let k = n.len_bytes();
            cpu |= crate::low::RsaIfma::check(k, 65537).is_some();
            let mut n_bytes = vec![0; k];
            n.to_bytes_fixed(&mut n_bytes);
            let n_1 = n.sub(&PosInt::one());
            let mut inputs = vec![PosInt::zero(), PosInt::one(), n_1];
            for _ in 0..8 {
                let mut bytes = vec![0; k - 1];
                drbg.generate(&mut bytes, b"");
                inputs.push(PosInt::from_secret_bytes(&bytes).unwrap());
            }
            for e in [3, 65537, (1 << 33) - 1, 0x1_2345_6789 | 1] {
                let public = {
                    let _entry = Entry::new_secret();
                    rsa_pub::RsaPublicKey::new(&n_bytes, e).unwrap()
                };
                for c in &inputs {
                    let Some([got, want]) = public.public_op_both(c) else {
                        continue;
                    };
                    assert!(got.pub_equals(&want), "{k}-byte modulus, e = {e}");
                    public_ran += 1;
                }
            }
            for c in &inputs {
                let Some([got, want]) = key.0.crt_both(c) else {
                    continue;
                };
                assert!(got.pub_equals(&want), "{k}-byte modulus");
                crt_ran += 1;
            }
        }
        if cpu {
            // The 2048-, 3072-, and 4096-bit keys, and the 2048-bit one whose
            // q is above p, each with e = 65537 alone, for the public
            // operation; for the CRT too.
            assert_eq!(public_ran, 4 * 11);
            assert_eq!(crt_ran, 4 * 11);
        }
    }

    fn check_all_algs(buf: &mut [u8], private: &SigningKey, public: &VerifyingKey) {
        let sig = private.sign_pkcs1_sha256(buf, b"hello").unwrap();
        public.verify_pkcs1_sha256(sig, b"hello").unwrap();

        let sig = private.sign_pkcs1_sha384(buf, b"hello").unwrap();
        public.verify_pkcs1_sha384(sig, b"hello").unwrap();

        let sig = private.sign_pkcs1_sha512(buf, b"hello").unwrap();
        public.verify_pkcs1_sha512(sig, b"hello").unwrap();

        for salt in [
            PssSalt::Hash,
            PssSalt::Max,
            PssSalt::Len(0),
            PssSalt::Len(1),
        ] {
            let sig = private.sign_pss_sha256(salt, buf, b"hello").unwrap();
            public.verify_pss_sha256(Some(salt), sig, b"hello").unwrap();
            public.verify_pss_sha256(None, sig, b"hello").unwrap();

            let sig = private.sign_pss_sha384(salt, buf, b"hello").unwrap();
            public.verify_pss_sha384(Some(salt), sig, b"hello").unwrap();
            public.verify_pss_sha384(None, sig, b"hello").unwrap();

            let sig = private.sign_pss_sha512(salt, buf, b"hello").unwrap();
            public.verify_pss_sha512(Some(salt), sig, b"hello").unwrap();
            public.verify_pss_sha512(None, sig, b"hello").unwrap();
        }
    }

    #[test]
    fn pss_salt_must_fit_modulus() {
        let private_key = SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2048.der")).unwrap();
        let public_key = private_key.public_key();
        let mut buf = [0u8; 256];

        // A 2048-bit modulus leaves 256 - 32 - 2 bytes for a SHA-256 salt.
        let max = PssSalt::Len(222);
        let sig = private_key
            .sign_pss_sha256(max, &mut buf, b"hello")
            .unwrap();
        public_key
            .verify_pss_sha256(Some(PssSalt::Max), sig, b"hello")
            .unwrap();
        public_key.verify_pss_sha256(None, sig, b"hello").unwrap();
        assert_eq!(
            public_key.verify_pss_sha256(Some(PssSalt::Len(221)), sig, b"hello"),
            Err(Error::BadSignature)
        );
        assert_eq!(
            public_key.verify_pss_sha256(Some(PssSalt::Hash), sig, b"hello"),
            Err(Error::BadSignature)
        );

        let too_long = PssSalt::Len(223);
        assert_eq!(
            public_key.verify_pss_sha256(Some(too_long), sig, b"hello"),
            Err(Error::BadSignature)
        );
        assert_eq!(
            private_key
                .sign_pss_sha256(too_long, &mut buf, b"hello")
                .map(|_| ()),
            Err(KeyFormatError::RsaModulus.into())
        );
    }

    #[test]
    fn verify_rejects_signature_not_modulus_length() {
        // RFC 8017 requires a signature of exactly k octets.  A zero byte
        // added to or removed from the front keeps its integer value, so
        // only the length check rejects these.
        type Sign = fn(&SigningKey, &mut [u8], &[u8]) -> Result<(), Error>;
        type Verify = fn(&VerifyingKey, &[u8], &[u8]) -> Result<(), Error>;
        let schemes: [(Sign, Verify); 2] = [
            (
                |k, s, m| k.sign_pkcs1_sha256(s, m).map(|_| ()),
                VerifyingKey::verify_pkcs1_sha256,
            ),
            (
                |k, s, m| k.sign_pss_sha256(PssSalt::Hash, s, m).map(|_| ()),
                |k, s, m| k.verify_pss_sha256(Some(PssSalt::Hash), s, m),
            ),
        ];

        let private_key = SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2048.der")).unwrap();
        let public_key = private_key.public_key();

        for (sign, verify) in schemes {
            let mut signature = [0u8; 257];
            for i in 0u32.. {
                let message = i.to_be_bytes();
                sign(&private_key, &mut signature[1..], &message).unwrap();
                assert_eq!(
                    verify(&public_key, &signature, &message),
                    Err(Error::BadSignature)
                );

                // About one signature in 256 starts with a zero byte.
                if signature[1] == 0 {
                    verify(&public_key, &signature[1..], &message).unwrap();
                    assert_eq!(
                        verify(&public_key, &signature[2..], &message),
                        Err(Error::BadSignature)
                    );
                    break;
                }
            }
        }
    }

    #[test]
    fn i2osp_refuses_what_does_not_fit() {
        let x = PosInt::<1>::from_bytes(&[1, 1, 0, 0]).unwrap();
        assert_eq!(i2osp(&x, &mut [0; 2]), Err(Error::WrongLength));
        let mut out = [0xff; 5];
        i2osp(&x, &mut out).unwrap();
        assert_eq!(out, [0, 1, 1, 0, 0]);
    }

    /// Moduli that are not a whole number of words: 2049 bits makes PSS's
    /// encoded message a byte shorter than the modulus, 2050 bits masks seven
    /// of its top bits, and 2056 bits is a whole number of bytes.
    const ODD_SIZE_KEYS: [&[u8]; 3] = [
        include_bytes!("rsa/rsa2049.pkcs8.der"),
        include_bytes!("rsa/rsa2050.pkcs8.der"),
        include_bytes!("rsa/rsa2056.pkcs8.der"),
    ];

    #[test]
    fn pairwise_odd_size_sign_verify() {
        for der in ODD_SIZE_KEYS {
            let private_key = SigningKey::from_pkcs8_der(der).unwrap();

            check_all_algs(&mut [0u8; 257], &private_key, &private_key.public_key());
        }
    }

    /// ctgrind, which marks a loaded key secret, signs at these sizes only here.
    #[test]
    fn signs_with_larger_keys() {
        for der in [
            &include_bytes!("rsa/rsa2560.pkcs8.der")[..],
            include_bytes!("rsa/rsa6144.pkcs8.der"),
            include_bytes!("rsa/rsa8192.pkcs8.der"),
        ] {
            let key = SigningKey::from_pkcs8_der(der).unwrap();
            let mut buf = [0u8; 1024];
            let sig = key.sign_pkcs1_sha256(&mut buf, b"hello").unwrap();
            key.public_key().verify_pkcs1_sha256(sig, b"hello").unwrap();
        }
    }

    #[test]
    fn pairwise_key_formatting() {
        check_pkcs1(include_bytes!("rsa/rsa2048.der"));
        check_pkcs1(include_bytes!("rsa/rsa3072.der"));
        check_pkcs1(include_bytes!("rsa/rsa4096.der"));
        check_pkcs1(include_bytes!("rsa/rsa6144.der"));
        check_pkcs1(include_bytes!("rsa/rsa8192.der"));

        check_pkcs8(include_bytes!("rsa/rsa2048.pkcs8.der"));
        check_pkcs8(include_bytes!("rsa/rsa2560.pkcs8.der"));
        check_pkcs8(include_bytes!("rsa/rsa3072.pkcs8.der"));
        check_pkcs8(include_bytes!("rsa/rsa4096.pkcs8.der"));
        check_pkcs8(include_bytes!("rsa/rsa6144.pkcs8.der"));
        check_pkcs8(include_bytes!("rsa/rsa8192.pkcs8.der"));
        for der in ODD_SIZE_KEYS {
            check_pkcs8(der);
        }
    }

    fn check_pkcs1(pkcs1_der: &[u8]) {
        let decoded = SigningKey::from_pkcs1_der(pkcs1_der).unwrap();
        let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
        let encoded = decoded.to_pkcs1_der(&mut buffer).unwrap();
        assert_eq!(encoded, pkcs1_der);
        assert_eq!(
            decoded.to_pkcs1_der(&mut buffer[..pkcs1_der.len() - 1]),
            Err(Error::WrongLength)
        );
        let public_key = decoded.public_key();
        assert_eq!(
            public_key.to_pkcs1_der(&mut [0u8; 8]),
            Err(Error::WrongLength)
        );
        assert_eq!(
            public_key.to_spki_der(&mut [0u8; 8]),
            Err(Error::WrongLength)
        );
    }

    fn check_pkcs8(pkcs8_der: &[u8]) {
        let decoded = SigningKey::from_pkcs8_der(pkcs8_der).unwrap();
        let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
        let encoded = decoded.to_pkcs8_der(&mut buffer).unwrap();
        assert_eq!(encoded, pkcs8_der);
        assert_eq!(
            decoded.to_pkcs8_der(&mut buffer[..pkcs8_der.len() - 1]),
            Err(Error::WrongLength)
        );
    }

    /// Every backend makes the same decisions from the same random input,
    /// so generates the same key.
    #[test]
    fn key_generation_known_answer() {
        // Collected and joined rather than `flat_map`ped: on s390x, which
        // has no conditional move at its baseline, `FlatMap`'s size hint
        // branches on its empty slot's uninitialised length, which memcheck
        // flags (UPSTREAM.md, "Memcheck flags `FlatMap`'s size hint on
        // s390x").
        let candidates = include_str!("../testdata/rsa.bench.2048.txt")
            .split_whitespace()
            .map(|line| hex::decode(line).unwrap())
            .collect::<Vec<_>>()
            .concat();
        let key = SigningKey(
            rsa_priv::RsaPrivateKey::generate(
                RsaKeySize::Rsa2048,
                &mut SliceRandomSource(&candidates),
                &mut HmacDrbg::<hash::Sha256>::new(b"", b"", b""),
            )
            .unwrap(),
        );
        let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
        let der = key.to_pkcs1_der(&mut buffer).unwrap();
        assert_eq!(
            hex::encode(hash::Sha256::hash(der)),
            "5f6fd81f730c06fe0d50c356ec15df941cc89e4ad2289de9b9f2fc27a65148ca"
        );
    }

    /// Given aws-lc-rs's primes, rind derives the same key as aws-lc-rs, with
    /// `d` reduced mod lcm(p - 1, q - 1). The primes are secret, so under
    /// `admin/ctgrind` this also checks Miller-Rabin on them and the
    /// derivation are constant time.
    #[test]
    #[cfg(not(any(miri, target_family = "wasm")))]
    fn key_generation_matches_aws_lc() {
        use aws_lc_rs::encoding::AsDer;
        use aws_lc_rs::rsa::{KeyPair, KeySize};

        // rind sets each candidate's top two bits, so only primes with both
        // set come out unchanged.
        let theirs = core::iter::repeat_with(|| {
            let pkcs8 = KeyPair::generate(KeySize::Rsa2048)
                .unwrap()
                .as_der()
                .unwrap();
            let key = SigningKey::from_pkcs8_der(pkcs8.as_ref()).unwrap();
            let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
            key.to_pkcs1_der(&mut buffer).unwrap().to_vec()
        })
        .find(|der| {
            let key = Pkcs1::decode(der);
            key.p[0] >= 0xc0 && key.q[0] >= 0xc0
        })
        .unwrap();

        let key = Pkcs1::decode(&theirs);
        let ours = SigningKey(
            rsa_priv::RsaPrivateKey::generate(
                RsaKeySize::Rsa2048,
                &mut SliceRandomSource(&[key.p, key.q].concat()),
                &mut HmacDrbg::<hash::Sha256>::new(b"", b"", b""),
            )
            .unwrap(),
        );
        let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
        assert_eq!(ours.to_pkcs1_der(&mut buffer).unwrap(), &theirs[..]);
    }

    /// A PKCS#1 private key's integers, as big-endian magnitudes.
    #[derive(Clone)]
    struct Pkcs1 {
        n: Vec<u8>,
        e: Vec<u8>,
        d: Vec<u8>,
        p: Vec<u8>,
        q: Vec<u8>,
        dp: Vec<u8>,
        dq: Vec<u8>,
        iqmp: Vec<u8>,
    }

    impl Pkcs1 {
        fn decode(der: &[u8]) -> Self {
            let (_, ints) = rsa_private(der).unwrap();
            let [n, e, d, p, q, dp, dq, iqmp] = ints.map(|x| trim(x).to_vec());
            Self {
                n,
                e,
                d,
                p,
                q,
                dp,
                dq,
                iqmp,
            }
        }

        fn encode(&self) -> Vec<u8> {
            let signed = |x: &[u8]| [&[0][..], x].concat();
            Self::encode_signed(
                [
                    &self.n, &self.e, &self.d, &self.p, &self.q, &self.dp, &self.dq, &self.iqmp,
                ]
                .map(|x| signed(x)),
            )
        }

        /// Encodes two's complement `n`, `e`, `d`, `p`, `q`, `dp`, `dq`, and
        /// `iqmp`.
        fn encode_signed(ints: [Vec<u8>; 8]) -> Vec<u8> {
            let ints = ints.map(|x| {
                let x = BigInt::from_signed_bytes_be(&x).to_signed_bytes_be();
                tlv(2, &[&x])
            });
            tlv(0x30, &[&[2, 1, 0], &ints.concat()])
        }
    }

    fn trim(x: &[u8]) -> &[u8] {
        let start = x.iter().position(|b| *b != 0).unwrap_or(x.len());
        &x[start..]
    }

    /// `a + b`, or `a - b` if `negate`, big-endian.
    fn add_sub(a: &[u8], b: &[u8], negate: bool) -> Vec<u8> {
        let len = a.len().max(b.len()) + 1;
        let at = |x: &[u8], i: usize| x.len().checked_sub(i + 1).map_or(0, |j| i32::from(x[j]));
        let mut out = vec![0u8; len];
        let mut carry = 0;
        for i in 0..len {
            let b = if negate { -at(b, i) } else { at(b, i) };
            let sum = at(a, i) + b + carry;
            out[len - 1 - i] = sum.rem_euclid(256) as u8;
            carry = sum.div_euclid(256);
        }
        assert_eq!(carry, 0);
        trim(&out).to_vec()
    }

    fn add(a: &[u8], b: &[u8]) -> Vec<u8> {
        add_sub(a, b, false)
    }

    fn sub(a: &[u8], b: &[u8]) -> Vec<u8> {
        add_sub(a, b, true)
    }

    /// `a * b`, big-endian.
    fn mul(a: &[u8], b: &[u8]) -> Vec<u8> {
        let mut out = vec![0u8; a.len() + b.len()];
        for (i, x) in a.iter().rev().enumerate() {
            let mut carry = 0;
            for (j, y) in b.iter().rev().enumerate() {
                let at = out.len() - 1 - i - j;
                let sum = u32::from(out[at]) + u32::from(*x) * u32::from(*y) + carry;
                out[at] = sum as u8;
                carry = sum >> 8;
            }
            out[a.len() - 1 - i] = carry as u8;
        }
        trim(&out).to_vec()
    }

    /// Each key breaks one relation between its components, which rind and
    /// aws-lc-rs both refuse. Those that stay congruent but are unreduced
    /// are caught only by a range check.
    #[test]
    fn refuses_mismatched_private_key() {
        let key = Pkcs1::decode(include_bytes!("rsa/rsa2048.der"));
        let p_1 = sub(&key.p, &[1]);
        let q_1 = sub(&key.q, &[1]);
        let mutants = [
            (
                "n + 2",
                Pkcs1 {
                    n: add(&key.n, &[2]),
                    ..key.clone()
                },
            ),
            (
                "e = 3",
                Pkcs1 {
                    e: vec![3],
                    ..key.clone()
                },
            ),
            (
                "d + 2",
                Pkcs1 {
                    d: add(&key.d, &[2]),
                    ..key.clone()
                },
            ),
            // Still right mod p - 1, so only the check mod q - 1 refuses it.
            (
                "d + p - 1",
                Pkcs1 {
                    d: add(&key.d, &p_1),
                    ..key.clone()
                },
            ),
            (
                "d + q - 1",
                Pkcs1 {
                    d: add(&key.d, &q_1),
                    ..key.clone()
                },
            ),
            (
                "dp + 2",
                Pkcs1 {
                    dp: add(&key.dp, &[2]),
                    ..key.clone()
                },
            ),
            (
                "dp - 2",
                Pkcs1 {
                    dp: sub(&key.dp, &[2]),
                    ..key.clone()
                },
            ),
            (
                "dp + p - 1",
                Pkcs1 {
                    dp: add(&key.dp, &p_1),
                    ..key.clone()
                },
            ),
            (
                "dq + q - 1",
                Pkcs1 {
                    dq: add(&key.dq, &q_1),
                    ..key.clone()
                },
            ),
            (
                "dp = 0",
                Pkcs1 {
                    dp: vec![],
                    ..key.clone()
                },
            ),
            (
                "iqmp + 1",
                Pkcs1 {
                    iqmp: add(&key.iqmp, &[1]),
                    ..key.clone()
                },
            ),
            (
                "iqmp + p",
                Pkcs1 {
                    iqmp: add(&key.iqmp, &key.p),
                    ..key.clone()
                },
            ),
            (
                "iqmp = 0",
                Pkcs1 {
                    iqmp: vec![],
                    ..key.clone()
                },
            ),
            // Swapping the primes with their exponents leaves only iqmp wrong.
            (
                "p and q swapped",
                Pkcs1 {
                    p: key.q.clone(),
                    q: key.p.clone(),
                    dp: key.dq.clone(),
                    dq: key.dp.clone(),
                    ..key.clone()
                },
            ),
            (
                "n from another key",
                Pkcs1 {
                    n: Pkcs1::decode(include_bytes!("rsa/rsa3072.der")).n,
                    ..key.clone()
                },
            ),
        ];

        for (name, mutant) in mutants {
            let der = mutant.encode();
            assert!(
                matches!(SigningKey::from_pkcs1_der(&der), Err(Error::KeyRejected(_))),
                "{name}"
            );
            #[cfg(not(any(miri, target_family = "wasm")))]
            assert!(aws_lc_rs::rsa::KeyPair::from_der(&der).is_err(), "{name}");
        }

        // d + (p - 1)(q - 1) still inverts e mod p - 1 and q - 1, which is
        // all d must do.
        let phi = sub(&add(&key.n, &[1]), &add(&key.p, &key.q));
        let der = Pkcs1 {
            d: add(&key.d, &phi),
            ..key.clone()
        }
        .encode();
        #[cfg(not(any(miri, target_family = "wasm")))]
        aws_lc_rs::rsa::KeyPair::from_der(&der).unwrap();
        let private_key = SigningKey::from_pkcs1_der(&der).unwrap();
        check_all_algs(&mut [0u8; 256], &private_key, &private_key.public_key());
    }

    /// A signature from a faulted CRT would reveal a prime, so it is
    /// refused rather than returned.
    #[test]
    fn refuses_a_faulty_signature() {
        let mut key = SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2048.der")).unwrap();
        key.0.swap_crt_exponents();
        assert_eq!(
            key.sign_pkcs1_sha256(&mut [0u8; 256], b"message").err(),
            Some(Error::Fault)
        );
    }

    /// PKCS#1 does not order the primes, and aws-lc-rs loads either order.
    #[test]
    fn loads_q_above_p() {
        let der = include_bytes!("rsa/rsa2048-q-above-p.der");
        let key = Pkcs1::decode(der);
        assert!(key.q.len() == key.p.len() && key.q > key.p);
        #[cfg(not(any(miri, target_family = "wasm")))]
        aws_lc_rs::rsa::KeyPair::from_der(der).unwrap();
        let private_key = SigningKey::from_pkcs1_der(der).unwrap();
        check_all_algs(&mut [0u8; 256], &private_key, &private_key.public_key());
    }

    /// Primes of 1028 and 1058 bits: both fill 17 words, but only q's top
    /// 32 bits are nonzero, so q is wider than p's 32-bit width.
    #[test]
    fn loads_unbalanced_primes() {
        let der = include_bytes!("rsa/rsa2086-unbalanced.der");
        let key = Pkcs1::decode(der);
        assert!(key.q.len() > key.p.len());
        #[cfg(not(any(miri, target_family = "wasm")))]
        aws_lc_rs::rsa::KeyPair::from_der(der).unwrap();
        let private_key = SigningKey::from_pkcs1_der(der).unwrap();
        check_all_algs(&mut [0u8; 261], &private_key, &private_key.public_key());
    }

    /// Each prime's length is as the key's encoding gives it, and a modulus
    /// below 2047 bits is refused, the one bit below its floor.
    #[test]
    fn reports_prime_lengths() {
        for (der, bits) in [
            (&include_bytes!("rsa/rsa2047.der")[..], [1024, 1024]),
            (include_bytes!("rsa/rsa2048.der"), [1024, 1024]),
            (include_bytes!("rsa/rsa2048-q-above-p.der"), [1024, 1024]),
            (include_bytes!("rsa/rsa2086-unbalanced.der"), [1028, 1058]),
            (include_bytes!("rsa/rsa4096.der"), [2048, 2048]),
            (include_bytes!("rsa/rsa8192.der"), [4096, 4096]),
        ] {
            let key = SigningKey::from_pkcs1_der(der).unwrap();
            assert_eq!(key.prime_bits(), bits);
        }
        assert_eq!(
            SigningKey::from_pkcs1_der(include_bytes!("rsa/rsa2046.der")).err(),
            Some(KeyFormatError::RsaModulus.into())
        );
    }

    /// A private integer read as negative is refused, as aws-lc-rs does,
    /// though without its sign byte the bytes alone are the right magnitude.
    #[test]
    fn refuses_negative_private_integers() {
        let key = Pkcs1::decode(include_bytes!("rsa/rsa2048.der"));
        let signed = |x: &[u8]| [&[0][..], x].concat();
        // The magnitude without its sign byte, or under an 0xff one.
        let negative = |x: &[u8]| match x[0] & 0x80 {
            0 => [&[0xff][..], x].concat(),
            _ => x.to_vec(),
        };
        let ints = [
            &key.n, &key.e, &key.d, &key.p, &key.q, &key.dp, &key.dq, &key.iqmp,
        ];
        // p and q fill their top byte, so they test a dropped sign byte.
        assert!(key.p[0] & key.q[0] & 0x80 != 0);
        for (i, want) in [
            (2, KeyFormatError::MismatchedRsaComponents),
            (3, KeyFormatError::RsaPrimes),
            (4, KeyFormatError::RsaPrimes),
            (5, KeyFormatError::MismatchedRsaComponents),
            (6, KeyFormatError::MismatchedRsaComponents),
            (7, KeyFormatError::MismatchedRsaComponents),
        ] {
            let der = Pkcs1::encode_signed(core::array::from_fn(|j| match j == i {
                true => negative(ints[j]),
                false => signed(ints[j]),
            }));
            assert_eq!(
                SigningKey::from_pkcs1_der(&der).err(),
                Some(want.into()),
                "{i}"
            );
            #[cfg(not(any(miri, target_family = "wasm")))]
            assert!(aws_lc_rs::rsa::KeyPair::from_der(&der).is_err(), "{i}");
        }
    }

    /// Loads keys with every byte of their private integers secret, sign
    /// bytes included, so under `admin/ctgrind` this checks that decoding
    /// and checking them branches on and indexes by none.
    #[test]
    fn loads_secret_integers_in_constant_time() {
        /// Marks secret the private integers of the PKCS#1 key `pkcs1`.
        fn mark(pkcs1: &mut [u8]) {
            let (_, [_, _, private @ ..]) = rsa_private(pkcs1).unwrap();
            let ranges = private.map(|bytes| {
                let start = bytes.as_ptr().addr() - pkcs1.as_ptr().addr();
                start..start + bytes.len()
            });
            for range in ranges {
                ct::secret_slice(&mut pkcs1[range]);
            }
        }

        for pkcs1 in [
            &include_bytes!("rsa/rsa2048.der")[..],
            include_bytes!("rsa/rsa2047.der"),
            include_bytes!("rsa/rsa2048-q-above-p.der"),
            include_bytes!("rsa/rsa2086-unbalanced.der"),
            include_bytes!("rsa/rsa4096.der"),
            include_bytes!("rsa/rsa6144.der"),
            // Its primes take every word, so their sign bytes lie above.
            include_bytes!("rsa/rsa8192.der"),
        ] {
            let mut der = pkcs1.to_vec();
            mark(&mut der);
            let key = SigningKey::from_pkcs1_der(&der).unwrap();
            let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN];
            assert_eq!(key.to_pkcs1_der(&mut buffer).unwrap(), pkcs1);

            // The same integers given apart, each private one without DER's
            // sign byte and behind zero bytes, which may reach past its slot.
            let (_, [n, e, private @ ..]) = rsa_private(pkcs1).unwrap();
            let unsigned = |x: &[u8]| x.strip_prefix(&[0]).unwrap_or(x).to_vec();
            for pad in [0, 1, 2, 9] {
                let mut private = private.map(|x| [vec![0; pad], unsigned(x)].concat());
                for x in &mut private {
                    ct::secret_slice(x);
                }
                let [d, p, q, dp, dq, qi] = &private;
                let key = SigningKey::from_components(&Components {
                    n: &unsigned(n),
                    e: &unsigned(e),
                    d,
                    p,
                    q,
                    dp,
                    dq,
                    qi,
                })
                .unwrap();
                assert_eq!(key.to_pkcs1_der(&mut buffer).unwrap(), pkcs1);
            }
        }

        let pkcs8 = include_bytes!("rsa/rsa2048.pkcs8.der");
        let inner = pkcs8::Key::decode(pkcs8, &key_algorithms!(), Some(asn1::Any::Null))
            .unwrap()
            .into_parts()
            .0;
        let start = inner.as_ptr().addr() - pkcs8.as_ptr().addr();
        let mut der = pkcs8.to_vec();
        mark(&mut der[start..start + inner.len()]);
        let key = SigningKey::from_pkcs8_der(&der).unwrap();
        let mut buffer = [0u8; SigningKey::MAX_PKCS1_BUFFER_LEN + 32];
        assert_eq!(key.to_pkcs8_der(&mut buffer).unwrap(), pkcs8);
    }

    /// With q above p, `s mod q` can exceed `p + s mod p`, which a random
    /// message reaches about once in a thousand signatures with this key.
    /// `s = q * iqmp - 1` is 0 mod p and q - 1 mod q, the widest gap.
    #[test]
    fn signs_with_crt_half_above_p() {
        let der = include_bytes!("rsa/rsa2048-q-above-p.der");
        let key = Pkcs1::decode(der);
        let private_key = SigningKey::from_pkcs1_der(der).unwrap();
        let s = sub(&mul(&key.q, &key.iqmp), &[1]);
        let m = PosInt::from_bytes(&s).unwrap();
        let m = private_key.0.public_key().public_op(m).unwrap();
        let signature = ct::into_public(private_key.0.private_op(&m).unwrap());
        let mut out = [0u8; 256];
        i2osp(&signature, &mut out).unwrap();
        assert_eq!(trim(&out), s);
    }

    /// A `d` above lcm(p - 1, q - 1), as other generators reduce it mod
    /// (p - 1)(q - 1), still loads, as in aws-lc-rs.
    #[test]
    fn loads_d_above_lcm() {
        let key = Pkcs1::decode(include_bytes!("rsa/rsa2048.der"));
        // This key's p - 1 and q - 1 share only a factor of two, so their
        // lcm is (p - 1)(q - 1) / 2 = (n - p - q + 1) / 2.
        let phi = sub(&add(&key.n, &[1]), &add(&key.p, &key.q));
        let mut carry = 0;
        let lcm = phi
            .iter()
            .map(|b| {
                let half = (carry << 7) | (b >> 1);
                carry = b & 1;
                half
            })
            .collect::<Vec<_>>();
        let der = Pkcs1 {
            d: add(&key.d, &lcm),
            ..key
        }
        .encode();
        #[cfg(not(any(miri, target_family = "wasm")))]
        aws_lc_rs::rsa::KeyPair::from_der(&der).unwrap();
        let private_key = SigningKey::from_pkcs1_der(&der).unwrap();
        check_all_algs(&mut [0u8; 256], &private_key, &private_key.public_key());
    }

    /// e must be odd, above one, and at most 33 bits, as in aws-lc-rs, for
    /// public keys as components or DER, and for private keys.
    #[test]
    fn refuses_even_unit_or_wide_exponent() {
        let key = Pkcs1::decode(include_bytes!("rsa/rsa2048.der"));
        let n = [&[0][..], &key.n].concat();
        for (e, ok) in [
            (&[1][..], false),
            (&[2], false),
            (&[4], false),
            (&[1, 0, 0], false),
            (&[3], true),
            (&[1, 0, 1], true),
            (&[0x80, 0, 0, 1], true),
            (&[1, 0, 0, 0, 1], true),
            (&[1, 0xff, 0xff, 0xff, 0xff], true),
            (&[2, 0, 0, 0, 1], false),
            // Too wide for a `u64`, where a wrapping read would give 3.
            (&[1, 0, 0, 0, 0, 0, 0, 0, 3], false),
        ] {
            let mut der = [0u8; 512];
            let len = der::write_uint_pair(&mut der, &key.n, e).unwrap();
            let der = &der[..len];
            let want = match ok {
                true => Ok(()),
                false => Err(KeyFormatError::RsaExponent.into()),
            };
            match VerifyingKey::from_pkcs1_der(der) {
                // It encodes as it was read, whatever its top bit.
                Ok(key) => assert_eq!(key.to_pkcs1_der(&mut [0; 512]), Ok(der), "{e:?}"),
                Err(err) => assert_eq!(Err(err), want, "{e:?}"),
            }
            assert_eq!(
                VerifyingKey::from_components(&key.n, e).map(|_| ()),
                want,
                "{e:?}"
            );

            // Only the original exponent agrees with d.
            let der = Pkcs1 {
                e: e.to_vec(),
                ..key.clone()
            }
            .encode();
            let ours = SigningKey::from_pkcs1_der(&der).map(|_| ()).err();
            #[cfg(not(any(miri, target_family = "wasm")))]
            assert!(
                aws_lc_rs::rsa::KeyPair::from_der(&der).is_ok() == (e == [1, 0, 1]),
                "{e:?}"
            );
            match e {
                [1, 0, 1] => assert_eq!(ours, None),
                _ if ok => assert_eq!(ours, Some(KeyFormatError::MismatchedRsaComponents.into())),
                _ => assert_eq!(ours, Some(KeyFormatError::RsaExponent.into()), "{e:?}"),
            }
        }

        // A negative exponent, whose bytes alone would read as 129.
        let der = tlv(0x30, &[&tlv(2, &[&n]), &tlv(2, &[&[0x81]])]);
        assert_eq!(
            VerifyingKey::from_pkcs1_der(&der).map(|_| ()),
            Err(KeyFormatError::RsaExponent.into())
        );

        // With e = 1 a signature is its own encoded message, so anyone could
        // forge one.
        let mut em = [0u8; 256];
        pkcs1::encode_pkcs1_sig(
            &mut em,
            pkcs1::DIGESTINFO_SHA256,
            hash::Sha256::hash(b"hello").as_ref(),
        );
        #[cfg(not(any(miri, target_family = "wasm")))]
        assert!(
            aws_lc_rs::signature::RsaPublicKeyComponents {
                n: &key.n[..],
                e: &[1][..]
            }
            .verify(
                &aws_lc_rs::signature::RSA_PKCS1_2048_8192_SHA256,
                b"hello",
                &em
            )
            .is_err()
        );
    }

    /// `d + times * (p - 1)(q - 1)`, as good a private exponent as `d`, in `N`
    /// bytes: a key's `d` is the same whichever prime comes first.
    #[cfg(rind_backend = "portable")]
    fn equivalent_d<const N: usize>(c: &Components<'_>, times: i32) -> [u8; N] {
        let byte = |x: &[u8], i: usize| i32::from(x.iter().rev().nth(i).copied().unwrap_or(0));
        // (p - 1)(q - 1) = n - p - q + 1, a byte at a time.
        let mut carry = times;
        let mut out = [0; N];
        for (i, out) in out.iter_mut().rev().enumerate() {
            carry += byte(c.d, i) + times * (byte(c.n, i) - byte(c.p, i) - byte(c.q, i));
            *out = carry.rem_euclid(256) as u8;
            carry = carry.div_euclid(256);
        }
        assert_eq!(carry, 0);
        out
    }

    // The portable backend's RSA, for `admin/ct-qemu`: loading a key's
    // components, which checks them, then signing with PKCS #1 v1.5 and PSS
    // and decrypting OAEP. A key's public modulus takes `pub_` paths, whose
    // time may depend on it, so both runs load one RSA-2048 key, whose primes
    // the extreme run swaps: q above p rather than below, with each CRT
    // exponent and the coefficient changed with them, and `d` for another as
    // good. Its private integers are padded to one width each, as their
    // encodings' lengths are public but may differ.
    // `test::qemu::ct_qemu_bignum` runs the Montgomery products on extreme
    // operands.
    #[cfg(rind_backend = "portable")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_rsa() {
        use crate::low::ct_qemu;

        // Without the sign byte an encoding may lead with.
        fn pad<const N: usize>(x: &[u8]) -> [u8; N] {
            let x = &x[x.iter().take_while(|&&b| b == 0).count()..];
            let mut out = [0; N];
            out[N - x.len()..].copy_from_slice(x);
            out
        }

        let der: &[u8] = match ct_qemu::extreme() {
            true => include_bytes!("rsa/rsa2048-q-above-p.der"),
            false => include_bytes!("rsa/rsa2048.der"),
        };
        let c = private_components(der).unwrap();
        let (d, dp, dq, qi) = (
            equivalent_d::<257>(&c, i32::from(ct_qemu::extreme())),
            pad::<128>(c.dp),
            pad::<128>(c.dq),
            pad::<128>(c.qi),
        );
        let (p, q) = (pad::<128>(c.p), pad::<128>(c.q));
        // Copies of the public ones too, so each run reads them from the
        // same addresses.
        let (n, e) = (pad::<256>(c.n), pad::<3>(c.e));
        let components = Components {
            n: &n,
            e: &e,
            d: &d,
            p: &p,
            q: &q,
            dp: &dp,
            dq: &dq,
            qi: &qi,
        };
        let key = ct_qemu::traced(|| SigningKey::from_components(&components).unwrap());
        assert_eq!(key.prime_bits(), [1024, 1024]);

        // A random salt would differ between the runs, and its encoding's
        // leading zeros take public paths, as the ciphertext's do, so the PSS
        // salt is empty and the ciphertext has none. What it decrypts to
        // differs throughout.
        let (seed, message) = (ct_qemu::bytes::<32>(), ct_qemu::bytes::<40>());
        let mut em = [0; 256];
        pkcs1::encode_oaep::<hash::Sha256>(
            &mut em,
            &mut SliceRandomSource(&seed),
            &message,
            b"label",
        )
        .unwrap();
        let m = PosInt::from_secret_bytes(&em).unwrap();
        let c = key.public_key().0.public_op(m).unwrap();
        let mut ciphertext = [0; 256];
        i2osp(&ct::into_public(c), &mut ciphertext).unwrap();
        assert_ne!(ciphertext[0], 0);
        let mut out = [0; 256];
        ct_qemu::traced(|| {
            key.sign_pkcs1_sha256(&mut out, b"message").unwrap();
            key.sign_pss_sha256(PssSalt::Len(0), &mut out, b"message")
                .unwrap();
            key.sign_pkcs1_sha384(&mut out, b"message").unwrap();
            key.sign_pkcs1_sha512(&mut out, b"message").unwrap();
            key.sign_pss_sha384(PssSalt::Len(0), &mut out, b"message")
                .unwrap();
            key.sign_pss_sha512(PssSalt::Len(0), &mut out, b"message")
                .unwrap();
            key.decrypt_oaep::<hash::Sha256>(&mut out, &ciphertext, b"label")
                .unwrap()
                .len()
        });
    }

    // The same swap at RSA-3072, through each encoding of the key, on one
    // whose swapped integers all encode to the lengths they had, and with
    // another `d`: DER's are public. `pkcs1::ct_qemu_oaep` traces each hash's decoding.
    #[cfg(rind_backend = "portable")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_rsa_der() {
        use crate::low::ct_qemu;

        let c = private_components(include_bytes!("rsa/rsa3072-other.der")).unwrap();
        // The swapped key's coefficient, p^-1 mod q. Built in both runs.
        let mut qi = [0; 192];
        let p = PosInt::<24>::from_bytes(c.p).unwrap();
        let q = PosInt::<24>::from_bytes(c.q).unwrap();
        i2osp(&ct::into_public(p.mod_inverse(&q)), &mut qi).unwrap();
        let swapped = Components {
            p: c.q,
            q: c.p,
            dp: c.dq,
            dq: c.dp,
            qi: &qi,
            ..c
        };
        // Both of one length, a byte longer than `d`.
        let d = equivalent_d::<385>(&c, 1 + i32::from(ct_qemu::extreme()));
        let mut components = match ct_qemu::extreme() {
            true => swapped,
            false => c,
        };
        components.d = &d;
        let key = SigningKey::from_unsigned(&components).unwrap();

        let (mut pkcs1, mut pkcs8) = ([0; 4096], [0; 4096]);
        ct_qemu::traced(|| {
            let pkcs1 = key.to_pkcs1_der(&mut pkcs1).unwrap();
            let pkcs8 = key.to_pkcs8_der(&mut pkcs8).unwrap();
            core::hint::black_box(SigningKey::from_pkcs1_der(pkcs1).unwrap());
            let key = SigningKey::from_pkcs8_der(pkcs8).unwrap();
            let mut out = [0; 384];
            key.sign_pkcs1_sha256(&mut out, b"message").unwrap();
            core::hint::black_box(out);
        });
    }
}

#[cfg(test)]
mod test;
