//! ECDSA on P-256, P-384, and P-521 as `signature`'s `Signer` and `Verifier`,
//! under the module paths RustCrypto's curve crates use (`p256::ecdsa` and so
//! on) and with their `Signature` and `DerSignature` types.
//!
//! Each key signs with its curve's own hash (SHA-256, SHA-384, SHA-512), as
//! RustCrypto's does. rind signs with a random nonce where `ecdsa`'s `Signer`
//! uses RFC 6979's, so a signature differs from RustCrypto's for the same key
//! and message, and verifies under it.

macro_rules! curve {
    ($module:ident, $curve:ty, $field:ty, $algorithm:ident, $digest:ident, $ecdh:ident) => {
        /// ECDSA on this curve.
        pub mod $module {
            /// The module path RustCrypto's curve crate puts its ECDSA types in.
            pub mod ecdsa {
                use alloc::boxed::Box;
                use core::fmt;

                pub use ::signature::{self, Error};
                use ::signature::{
                    KeypairRef, MultipartSigner, MultipartVerifier, Signer, Verifier,
                };

                /// The parts of a message hashed in turn with the curve's hash,
                /// as the signature's whole message would be.
                fn digest(parts: &[&[u8]]) -> ::rind::digest::Digest {
                    let mut context = ::rind::digest::Context::new(&::rind::digest::$digest);
                    for part in parts {
                        context.update(part);
                    }
                    context.finish()
                }

                /// A fixed-size signature, `r || s`.
                pub type Signature = ::ecdsa::Signature<$curve>;
                /// An ASN.1 DER signature.
                pub type DerSignature = ::ecdsa::der::Signature<$curve>;

                /// A public key.
                #[derive(Clone)]
                #[repr(transparent)]
                pub struct VerifyingKey {
                    key: ::rind::ecdsa::PublicKey,
                }

                impl VerifyingKey {
                    /// A public key from its SEC1 encoding, uncompressed, compressed,
                    /// or compact, refused as rind refuses one that is not a point
                    /// on the curve.
                    ///
                    /// rind's ECDSA key takes only the uncompressed point, so a
                    /// compressed one is decompressed by rind's key agreement public
                    /// key on the same curve, which checks it is on the curve. A
                    /// compact one, `0x05 || x`, which `sec1` parses and RustCrypto's
                    /// curves load, is the point at x whose y is the smaller of its
                    /// two roots.
                    pub fn from_sec1_bytes(bytes: &[u8]) -> Result<Self, Error> {
                        // RustCrypto refuses a hybrid point, which rind's
                        // key agreement public key takes.
                        if matches!(bytes.first(), Some(0x06 | 0x07)) {
                            return Err(Error::new());
                        }
                        let decode = |bytes: &[u8]| {
                            ::rind::agreement::PublicKey::new(&::rind::agreement::$ecdh, bytes)
                                .map_err(|_| Error::new())
                        };
                        let point = match bytes {
                            [0x05, x @ ..] => {
                                if x.len() != core::mem::size_of::<$field>() {
                                    return Err(Error::new());
                                }
                                let root = |tag: u8| {
                                    let bytes: Box<[u8]> =
                                        core::iter::once(tag).chain(x.iter().copied()).collect();
                                    decode(&bytes)
                                };
                                // Both are `0x04 || x || y` with the same x, so the
                                // smaller encoding has the smaller y.
                                let (even, odd) = (root(0x02)?, root(0x03)?);
                                if even.as_ref() <= odd.as_ref() {
                                    even
                                } else {
                                    odd
                                }
                            }
                            _ => decode(bytes)?,
                        };
                        ::rind::ecdsa::PublicKey::new(
                            &::rind::ecdsa::verify::$algorithm,
                            point.as_ref(),
                        )
                        .map(|key| Self { key })
                        .map_err(|_| Error::new())
                    }

                    /// rind's public key as this wrapper, borrowed rather than
                    /// copied, so a signing key's public key is the one inside rind's
                    /// key pair, which that pair wipes on drop.
                    fn from_rind(key: &::rind::ecdsa::PublicKey) -> &Self {
                        // SAFETY: `VerifyingKey` is `repr(transparent)` over rind's
                        // public key, so the two share a layout and the borrow's
                        // lifetime carries over.
                        unsafe { &*(key as *const ::rind::ecdsa::PublicKey).cast::<Self>() }
                    }

                    /// The uncompressed SEC1 encoding.
                    pub fn to_sec1_bytes(&self) -> Box<[u8]> {
                        self.key.as_ref().into()
                    }
                }

                impl TryFrom<&[u8]> for VerifyingKey {
                    type Error = Error;

                    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                        Self::from_sec1_bytes(bytes)
                    }
                }

                impl PartialEq for VerifyingKey {
                    fn eq(&self, other: &Self) -> bool {
                        self.key.as_ref() == other.key.as_ref()
                    }
                }

                impl Eq for VerifyingKey {}

                impl fmt::Debug for VerifyingKey {
                    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        write!(f, "VerifyingKey({:02x?})", self.key.as_ref())
                    }
                }

                impl Verifier<Signature> for VerifyingKey {
                    fn verify(&self, msg: &[u8], signature: &Signature) -> Result<(), Error> {
                        self.key
                            .verify(msg, &signature.to_bytes())
                            .map_err(|_| Error::new())
                    }
                }

                impl MultipartVerifier<Signature> for VerifyingKey {
                    fn multipart_verify(
                        &self,
                        msg: &[&[u8]],
                        signature: &Signature,
                    ) -> Result<(), Error> {
                        self.key
                            .verify_digest(&digest(msg), &signature.to_bytes())
                            .map_err(|_| Error::new())
                    }
                }

                impl Verifier<DerSignature> for VerifyingKey {
                    fn verify(&self, msg: &[u8], signature: &DerSignature) -> Result<(), Error> {
                        let fixed = Signature::from_der(signature.as_bytes())?;
                        self.verify(msg, &fixed)
                    }
                }

                impl MultipartVerifier<DerSignature> for VerifyingKey {
                    fn multipart_verify(
                        &self,
                        msg: &[&[u8]],
                        signature: &DerSignature,
                    ) -> Result<(), Error> {
                        let fixed = Signature::from_der(signature.as_bytes())?;
                        self.multipart_verify(msg, &fixed)
                    }
                }

                /// A signing key: rind's key pair, which wipes its whole value,
                /// public key included, on drop. The wrapper is only that pair: it
                /// holds no other copy of the scalar or the public key.
                #[repr(transparent)]
                pub struct SigningKey {
                    pair: ::rind::ecdsa::KeyPair,
                }

                impl SigningKey {
                    /// The key a big-endian scalar makes, refused if it is zero or not
                    /// below the curve's order.
                    pub fn from_bytes(bytes: &$field) -> Result<Self, Error> {
                        Self::from_slice(bytes.as_slice())
                    }

                    /// As [`Self::from_bytes`], for a slice of the scalar's length, or
                    /// a shorter one of at least 24 bytes, left-padded with zeros, as
                    /// `elliptic_curve::SecretKey::from_slice` takes.
                    pub fn from_slice(bytes: &[u8]) -> Result<Self, Error> {
                        // The length is public, so padding on it leaks nothing. The
                        // padded copy is a stack temporary, which rind does not wipe.
                        let mut padded = <$field>::default();
                        if bytes.len() < 24 {
                            return Err(Error::new());
                        }
                        let Some(tail) = padded
                            .len()
                            .checked_sub(bytes.len())
                            .and_then(|start| padded.get_mut(start..))
                        else {
                            return Err(Error::new());
                        };
                        tail.copy_from_slice(bytes);
                        // rind derives the public point from the scalar through its
                        // key agreement key, which wipes itself on drop.
                        let private = ::rind::agreement::PrivateKey::from_scalar(
                            &::rind::agreement::$ecdh,
                            &padded,
                        )
                        .map_err(|_| Error::new())?;
                        let pair = ::rind::ecdsa::KeyPair::from_scalar_and_public_key(
                            &::rind::ecdsa::sign::$algorithm,
                            &padded,
                            private.public_key().as_ref(),
                        )
                        .map_err(|_| Error::new())?;
                        Ok(Self { pair })
                    }

                    /// The big-endian scalar, the bytes [`Self::from_bytes`] takes.
                    pub fn to_bytes(&self) -> $field {
                        <$field>::try_from(self.pair.to_scalar().as_ref())
                            .expect("rind's scalar is the field's length")
                    }

                    /// The public key.
                    pub fn verifying_key(&self) -> &VerifyingKey {
                        VerifyingKey::from_rind(self.pair.public_key())
                    }
                }

                // rind's key pair is not `Clone`, so a clone is the key remade
                // from its scalar, which wipes itself on drop.
                impl Clone for SigningKey {
                    fn clone(&self) -> Self {
                        Self::from_slice(self.pair.to_scalar().as_ref())
                            .expect("a key's own scalar makes it again")
                    }
                }

                // Compares the scalars in constant time, as `ecdsa`'s does.
                impl PartialEq for SigningKey {
                    fn eq(&self, other: &Self) -> bool {
                        ::rind::constant_time::verify(
                            self.pair.to_scalar().as_ref(),
                            other.pair.to_scalar().as_ref(),
                        )
                        .is_ok()
                    }
                }

                impl Eq for SigningKey {}

                impl TryFrom<&[u8]> for SigningKey {
                    type Error = Error;

                    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                        Self::from_slice(bytes)
                    }
                }

                impl fmt::Debug for SigningKey {
                    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.debug_struct("SigningKey")
                            .field("verifying_key", self.verifying_key())
                            .finish_non_exhaustive()
                    }
                }

                impl AsRef<VerifyingKey> for SigningKey {
                    fn as_ref(&self) -> &VerifyingKey {
                        self.verifying_key()
                    }
                }

                impl KeypairRef for SigningKey {
                    type VerifyingKey = VerifyingKey;
                }

                impl Signer<Signature> for SigningKey {
                    fn try_sign(&self, msg: &[u8]) -> Result<Signature, Error> {
                        let signature = self.pair.sign(msg).map_err(|_| Error::new())?;
                        Signature::from_slice(signature.as_ref())
                    }
                }

                impl MultipartSigner<Signature> for SigningKey {
                    fn try_multipart_sign(&self, msg: &[&[u8]]) -> Result<Signature, Error> {
                        let signature = self
                            .pair
                            .sign_digest(&digest(msg))
                            .map_err(|_| Error::new())?;
                        Signature::from_slice(signature.as_ref())
                    }
                }

                impl Signer<DerSignature> for SigningKey {
                    fn try_sign(&self, msg: &[u8]) -> Result<DerSignature, Error> {
                        let fixed: Signature = self.try_sign(msg)?;
                        Ok(fixed.to_der())
                    }
                }

                impl MultipartSigner<DerSignature> for SigningKey {
                    fn try_multipart_sign(&self, msg: &[&[u8]]) -> Result<DerSignature, Error> {
                        let fixed: Signature = self.try_multipart_sign(msg)?;
                        Ok(fixed.to_der())
                    }
                }
            }
        }
    };
}

#[cfg(feature = "p256")]
curve!(
    p256,
    ::p256::NistP256,
    ::p256::FieldBytes,
    P256_SHA256_FIXED,
    SHA256,
    ECDH_P256
);
#[cfg(feature = "p384")]
curve!(
    p384,
    ::p384::NistP384,
    ::p384::FieldBytes,
    P384_SHA384_FIXED,
    SHA384,
    ECDH_P384
);
#[cfg(feature = "p521")]
curve!(
    p521,
    ::p521::NistP521,
    ::p521::FieldBytes,
    P521_SHA512_FIXED,
    SHA512,
    ECDH_P521
);
