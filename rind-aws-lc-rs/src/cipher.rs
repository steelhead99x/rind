//! Unauthenticated AES encryption in CBC and CTR modes.
//!
//! Not offered, as rind lacks them: ECB, CFB, and OFB modes, ISO 10126
//! padding, DES, and the streaming keys. Pair these modes with a MAC, or use
//! [`crate::aead`].

use core::fmt;

use rind::cipher::{Aes128, Aes192, Aes256, CtrNonce};

use crate::error::Unspecified;
use crate::hkdf;
use crate::iv::{FixedLength, IV_LEN_128_BIT};
use crate::wipe::Wiped;

/// The length of an AES-128 key, in bytes.
pub const AES_128_KEY_LEN: usize = 16;

/// The length of an AES-192 key, in bytes.
pub const AES_192_KEY_LEN: usize = 24;

/// The length of an AES-256 key, in bytes.
pub const AES_256_KEY_LEN: usize = 32;

/// The length of an AES-CBC IV, in bytes.
pub const AES_CBC_IV_LEN: usize = 16;

/// The length of an AES-CTR IV, the first counter block, in bytes.
pub const AES_CTR_IV_LEN: usize = 16;

const AES_BLOCK_LEN: usize = 16;

/// A block cipher mode of operation.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperatingMode {
    /// Cipher block chaining.
    CBC,
    /// Counter mode, counting over the whole 128-bit block.
    CTR,
}

/// The block cipher an [`Algorithm`] names.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlgorithmId {
    /// AES with a 128-bit key.
    Aes128,
    /// AES with a 256-bit key.
    Aes256,
    /// AES with a 192-bit key.
    Aes192,
}

/// A block cipher, chosen by one of this module's constants.
#[derive(PartialEq, Eq)]
pub struct Algorithm {
    id: AlgorithmId,
    key_len: usize,
}

impl Algorithm {
    /// The length of a block, in bytes.
    pub const fn block_len(&self) -> usize {
        AES_BLOCK_LEN
    }
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Algorithm")
            .field("id", &self.id)
            .field("key_len", &self.key_len)
            .field("block_len", &self.block_len())
            .finish()
    }
}

/// AES with a 128-bit key.
pub const AES_128: Algorithm = Algorithm {
    id: AlgorithmId::Aes128,
    key_len: AES_128_KEY_LEN,
};

/// AES with a 192-bit key.
pub const AES_192: Algorithm = Algorithm {
    id: AlgorithmId::Aes192,
    key_len: AES_192_KEY_LEN,
};

/// AES with a 256-bit key.
pub const AES_256: Algorithm = Algorithm {
    id: AlgorithmId::Aes256,
    key_len: AES_256_KEY_LEN,
};

/// A cipher key is the algorithm's key length.
impl hkdf::KeyType for &'static Algorithm {
    fn len(&self) -> usize {
        self.key_len
    }
}

macro_rules! cipher_context {
    ($name:ident, $other:ident, $doc:expr) => {
        #[doc = $doc]
        #[non_exhaustive]
        pub enum $name {
            /// A 128-bit IV.
            Iv128(FixedLength<IV_LEN_128_BIT>),
            /// No IV.
            None,
        }

        /// The IV's bytes, failing for `None`.
        impl<'a> TryFrom<&'a $name> for &'a [u8] {
            type Error = Unspecified;

            fn try_from(value: &'a $name) -> Result<Self, Unspecified> {
                match value {
                    $name::Iv128(iv) => Ok(iv.as_ref()),
                    $name::None => Err(Unspecified),
                }
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    Self::Iv128(_) => f.write_str("Iv128"),
                    Self::None => f.write_str("None"),
                }
            }
        }

        impl From<$other> for $name {
            fn from(value: $other) -> Self {
                match value {
                    $other::Iv128(iv) => Self::Iv128(iv),
                    $other::None => Self::None,
                }
            }
        }
    };
}

cipher_context!(
    EncryptionContext,
    DecryptionContext,
    "What encrypting takes besides the key: the IV."
);
cipher_context!(
    DecryptionContext,
    EncryptionContext,
    "What decrypting takes besides the key: the IV encrypting used."
);

impl EncryptionContext {
    fn iv(&self) -> Result<&[u8; IV_LEN_128_BIT], Unspecified> {
        match self {
            Self::Iv128(iv) => Ok(iv.as_ref()),
            Self::None => Err(Unspecified),
        }
    }
}

impl DecryptionContext {
    fn iv(&self) -> Result<&[u8; IV_LEN_128_BIT], Unspecified> {
        match self {
            Self::Iv128(iv) => Ok(iv.as_ref()),
            Self::None => Err(Unspecified),
        }
    }
}

/// A key not yet given a mode; wiped on drop.
pub struct UnboundCipherKey {
    algorithm: &'static Algorithm,
    key: Key,
}

// The key bytes, kept until a mode expands them.
type Key = Wiped<[u8; AES_256_KEY_LEN]>;

impl UnboundCipherKey {
    /// Takes `key_bytes` for `algorithm`, failing unless it is the algorithm's key length.
    pub fn new(algorithm: &'static Algorithm, key_bytes: &[u8]) -> Result<Self, Unspecified> {
        if key_bytes.len() != algorithm.key_len {
            return Err(Unspecified);
        }
        let mut key = Key::new([0; AES_256_KEY_LEN]);
        key.get_mut(..key_bytes.len())
            .ok_or(Unspecified)?
            .copy_from_slice(key_bytes);
        Ok(Self { algorithm, key })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }

    #[expect(
        clippy::expect_used,
        reason = "every key_len is at most AES_256_KEY_LEN"
    )]
    fn bytes(&self) -> &[u8] {
        self.key
            .get(..self.algorithm.key_len)
            .expect("every key_len is at most AES_256_KEY_LEN")
    }
}

impl fmt::Debug for UnboundCipherKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnboundCipherKey")
            .field("algorithm", &self.algorithm)
            .finish()
    }
}

impl From<hkdf::Okm<'_, &'static Algorithm>> for UnboundCipherKey {
    #[expect(
        clippy::expect_used,
        reason = "every key_len is at most AES_256_KEY_LEN"
    )]
    fn from(okm: hkdf::Okm<'_, &'static Algorithm>) -> Self {
        let algorithm = *okm.len();
        let mut key = Key::new([0; AES_256_KEY_LEN]);
        okm.fill_exact(
            key.get_mut(..algorithm.key_len)
                .expect("every key_len is at most AES_256_KEY_LEN"),
        );
        Self { algorithm, key }
    }
}

mod private {
    /// What aws-lc-rs's `TryInto` turns an [`super::UnboundCipherKey`] into:
    /// callers can hold one but name no use for it.
    pub struct SymmetricCipherKey(
        #[allow(
            clippy::allow_attributes,
            dead_code,
            reason = "held, never read, as aws-lc-rs's is to its callers"
        )]
        pub(super) super::UnboundCipherKey,
    );
}

impl TryInto<private::SymmetricCipherKey> for UnboundCipherKey {
    type Error = crate::error::KeyRejected;

    // `new` and `From<Okm>` already fix the key's length, so this cannot fail.
    fn try_into(self) -> Result<private::SymmetricCipherKey, Self::Error> {
        Ok(private::SymmetricCipherKey(self))
    }
}

enum CbcEncrypting {
    Aes128(rind::cipher::AesCbcEncryptingKey<Aes128>),
    Aes192(rind::cipher::AesCbcEncryptingKey<Aes192>),
    Aes256(rind::cipher::AesCbcEncryptingKey<Aes256>),
}
impl CbcEncrypting {
    fn padded_encrypt<InOut>(
        &self,
        iv: rind::cipher::CbcIv,
        in_out: &mut InOut,
    ) -> Result<(), rind::Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        match self {
            Self::Aes128(k) => k.encrypt(iv, in_out),
            Self::Aes192(k) => k.encrypt(iv, in_out),
            Self::Aes256(k) => k.encrypt(iv, in_out),
        }
    }
    fn encrypt(&self, iv: [u8; 16], in_out: &mut [u8]) -> Result<(), rind::Error> {
        match self {
            Self::Aes128(k) => {
                k.encrypt_blocks(rind::cipher::CbcIv::assume_unpredictable(iv), in_out)
            }
            Self::Aes192(k) => {
                k.encrypt_blocks(rind::cipher::CbcIv::assume_unpredictable(iv), in_out)
            }
            Self::Aes256(k) => {
                k.encrypt_blocks(rind::cipher::CbcIv::assume_unpredictable(iv), in_out)
            }
        }
    }
}
enum CtrEncrypting {
    Aes128(rind::cipher::AesCtr<Aes128, 128>),
    Aes192(rind::cipher::AesCtr<Aes192, 128>),
    Aes256(rind::cipher::AesCtr<Aes256, 128>),
}

fn apply_ctr_wrapping<A: rind::cipher::Algorithm>(
    key: &rind::cipher::AesCtr<A, 128>,
    iv: [u8; 16],
    in_out: &mut [u8],
) -> Result<(), rind::Error> {
    let counter = u128::from_be_bytes(iv);
    let blocks = in_out.len().div_ceil(16) as u128;
    if blocks.saturating_sub(1) <= u128::MAX.saturating_sub(counter) {
        return key.apply_keystream(CtrNonce::assume_unique_for_key(iv), in_out);
    }
    let available = counter.wrapping_neg();
    let first_len = in_out
        .len()
        .min(usize::try_from(available.saturating_mul(16)).unwrap_or(usize::MAX));
    let (first, rest) = in_out.split_at_mut(first_len);
    key.apply_keystream(CtrNonce::assume_unique_for_key(iv), first)?;
    if !rest.is_empty() {
        key.apply_keystream(CtrNonce::assume_unique_for_key([0; 16]), rest)?;
    }
    Ok(())
}

impl CtrEncrypting {
    fn apply(&self, iv: [u8; 16], in_out: &mut [u8]) -> Result<(), rind::Error> {
        match self {
            Self::Aes128(k) => apply_ctr_wrapping(k, iv, in_out),
            Self::Aes192(k) => apply_ctr_wrapping(k, iv, in_out),
            Self::Aes256(k) => apply_ctr_wrapping(k, iv, in_out),
        }
    }
}

enum CbcDecrypting {
    Aes128(rind::cipher::AesCbcDecryptingKey<Aes128>),
    Aes192(rind::cipher::AesCbcDecryptingKey<Aes192>),
    Aes256(rind::cipher::AesCbcDecryptingKey<Aes256>),
}
impl CbcDecrypting {
    fn padded_decrypt<'a>(
        &self,
        iv: &[u8; 16],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], rind::Error> {
        match self {
            Self::Aes128(k) => k.decrypt(iv, in_out),
            Self::Aes192(k) => k.decrypt(iv, in_out),
            Self::Aes256(k) => k.decrypt(iv, in_out),
        }
    }
    fn decrypt(&self, iv: &[u8; 16], in_out: &mut [u8]) -> Result<(), rind::Error> {
        match self {
            Self::Aes128(k) => k.decrypt_blocks(iv, in_out),
            Self::Aes192(k) => k.decrypt_blocks(iv, in_out),
            Self::Aes256(k) => k.decrypt_blocks(iv, in_out),
        }
    }
}
enum CtrDecrypting {
    Aes128(rind::cipher::AesCtr<Aes128, 128>),
    Aes192(rind::cipher::AesCtr<Aes192, 128>),
    Aes256(rind::cipher::AesCtr<Aes256, 128>),
}
impl CtrDecrypting {
    fn apply(&self, iv: [u8; 16], in_out: &mut [u8]) -> Result<(), rind::Error> {
        match self {
            Self::Aes128(k) => apply_ctr_wrapping(k, iv, in_out),
            Self::Aes192(k) => apply_ctr_wrapping(k, iv, in_out),
            Self::Aes256(k) => apply_ctr_wrapping(k, iv, in_out),
        }
    }
}

#[expect(
    clippy::expect_used,
    reason = "the key holds the bytes its own algorithm's key_len says"
)]
fn cbc_encrypting(key: &UnboundCipherKey) -> CbcEncrypting {
    match key.algorithm.id {
        AlgorithmId::Aes128 => CbcEncrypting::Aes128(rind::cipher::AesCbcEncryptingKey::new(
            key.bytes().try_into().expect("validated AES-128 key"),
        )),
        AlgorithmId::Aes192 => CbcEncrypting::Aes192(rind::cipher::AesCbcEncryptingKey::new(
            key.bytes().try_into().expect("validated AES-192 key"),
        )),
        AlgorithmId::Aes256 => CbcEncrypting::Aes256(rind::cipher::AesCbcEncryptingKey::new(
            key.bytes().try_into().expect("validated AES-256 key"),
        )),
    }
}
#[expect(
    clippy::expect_used,
    reason = "the key holds the bytes its own algorithm's key_len says"
)]
fn ctr_encrypting(key: &UnboundCipherKey) -> CtrEncrypting {
    match key.algorithm.id {
        AlgorithmId::Aes128 => CtrEncrypting::Aes128(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-128 key"),
        )),
        AlgorithmId::Aes192 => CtrEncrypting::Aes192(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-192 key"),
        )),
        AlgorithmId::Aes256 => CtrEncrypting::Aes256(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-256 key"),
        )),
    }
}
#[expect(
    clippy::expect_used,
    reason = "the key holds the bytes its own algorithm's key_len says"
)]
fn cbc_decrypting(key: &UnboundCipherKey) -> CbcDecrypting {
    match key.algorithm.id {
        AlgorithmId::Aes128 => CbcDecrypting::Aes128(rind::cipher::AesCbcDecryptingKey::new(
            key.bytes().try_into().expect("validated AES-128 key"),
        )),
        AlgorithmId::Aes192 => CbcDecrypting::Aes192(rind::cipher::AesCbcDecryptingKey::new(
            key.bytes().try_into().expect("validated AES-192 key"),
        )),
        AlgorithmId::Aes256 => CbcDecrypting::Aes256(rind::cipher::AesCbcDecryptingKey::new(
            key.bytes().try_into().expect("validated AES-256 key"),
        )),
    }
}
#[expect(
    clippy::expect_used,
    reason = "the key holds the bytes its own algorithm's key_len says"
)]
fn ctr_decrypting(key: &UnboundCipherKey) -> CtrDecrypting {
    match key.algorithm.id {
        AlgorithmId::Aes128 => CtrDecrypting::Aes128(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-128 key"),
        )),
        AlgorithmId::Aes192 => CtrDecrypting::Aes192(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-192 key"),
        )),
        AlgorithmId::Aes256 => CtrDecrypting::Aes256(rind::cipher::AesCtr::new(
            key.bytes().try_into().expect("validated AES-256 key"),
        )),
    }
}

enum Encrypting {
    Cbc(CbcEncrypting),
    Ctr(CtrEncrypting),
}

impl Encrypting {
    fn new(key: &UnboundCipherKey, mode: OperatingMode) -> Result<Self, Unspecified> {
        Ok(match mode {
            OperatingMode::CBC => Self::Cbc(cbc_encrypting(key)),
            OperatingMode::CTR => Self::Ctr(ctr_encrypting(key)),
        })
    }

    fn mode(&self) -> OperatingMode {
        match self {
            Self::Cbc(_) => OperatingMode::CBC,
            Self::Ctr(_) => OperatingMode::CTR,
        }
    }
}

/// A key that encrypts in CBC, without padding, or CTR mode; wiped on drop.
pub struct EncryptingKey {
    algorithm: &'static Algorithm,
    key: Encrypting,
}

impl EncryptingKey {
    /// A CTR key.
    pub fn ctr(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Self::new(key, OperatingMode::CTR)
    }

    /// A CBC key, without padding: it encrypts only whole blocks.
    pub fn cbc(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Self::new(key, OperatingMode::CBC)
    }

    fn new(key: UnboundCipherKey, mode: OperatingMode) -> Result<Self, Unspecified> {
        Ok(Self {
            algorithm: key.algorithm,
            key: Encrypting::new(&key, mode)?,
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &Algorithm {
        self.algorithm
    }

    /// The mode this key encrypts in.
    pub fn mode(&self) -> OperatingMode {
        self.key.mode()
    }

    /// Encrypts `in_out` in place under a random IV, and returns it.
    pub fn encrypt(&self, in_out: &mut [u8]) -> Result<DecryptionContext, Unspecified> {
        self.less_safe_encrypt(in_out, EncryptionContext::Iv128(FixedLength::new()?))
    }

    /// Encrypts `in_out` in place under the caller's IV, which must never
    /// repeat under this key, and returns it.
    pub fn less_safe_encrypt(
        &self,
        in_out: &mut [u8],
        context: EncryptionContext,
    ) -> Result<DecryptionContext, Unspecified> {
        let iv = context.iv()?;
        match &self.key {
            Encrypting::Cbc(key) => key
                .encrypt(*iv, in_out)
                .map_err(crate::error::unspecified)?,
            Encrypting::Ctr(key) => key.apply(*iv, in_out).map_err(crate::error::unspecified)?,
        }
        Ok(context.into())
    }
}

impl fmt::Debug for EncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EncryptingKey")
            .field("algorithm", self.algorithm)
            .field("mode", &self.mode())
            .finish_non_exhaustive()
    }
}

enum Decrypting {
    Cbc(CbcDecrypting),
    Ctr(CtrDecrypting),
}

impl Decrypting {
    fn new(key: &UnboundCipherKey, mode: OperatingMode) -> Result<Self, Unspecified> {
        Ok(match mode {
            OperatingMode::CBC => Self::Cbc(cbc_decrypting(key)),
            OperatingMode::CTR => Self::Ctr(ctr_decrypting(key)),
        })
    }

    fn mode(&self) -> OperatingMode {
        match self {
            Self::Cbc(_) => OperatingMode::CBC,
            Self::Ctr(_) => OperatingMode::CTR,
        }
    }
}

/// A key that decrypts in CBC, without padding, or CTR mode; wiped on drop.
pub struct DecryptingKey {
    algorithm: &'static Algorithm,
    key: Decrypting,
}

impl DecryptingKey {
    /// A CTR key.
    pub fn ctr(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Self::new(key, OperatingMode::CTR)
    }

    /// A CBC key, without padding: it decrypts only whole blocks.
    pub fn cbc(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Self::new(key, OperatingMode::CBC)
    }

    fn new(key: UnboundCipherKey, mode: OperatingMode) -> Result<Self, Unspecified> {
        Ok(Self {
            algorithm: key.algorithm,
            key: Decrypting::new(&key, mode)?,
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &Algorithm {
        self.algorithm
    }

    /// The mode this key decrypts in.
    pub fn mode(&self) -> OperatingMode {
        self.key.mode()
    }

    /// Decrypts `in_out` in place under the IV encrypting used, and returns it.
    pub fn decrypt<'in_out>(
        &self,
        in_out: &'in_out mut [u8],
        context: DecryptionContext,
    ) -> Result<&'in_out mut [u8], Unspecified> {
        let iv = context.iv()?;
        match &self.key {
            Decrypting::Cbc(key) => key.decrypt(iv, in_out).map_err(crate::error::unspecified)?,
            Decrypting::Ctr(key) => key.apply(*iv, in_out).map_err(crate::error::unspecified)?,
        }
        Ok(in_out)
    }
}

impl fmt::Debug for DecryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DecryptingKey")
            .field("algorithm", self.algorithm)
            .field("mode", &self.mode())
            .finish_non_exhaustive()
    }
}

/// A key that pads with PKCS#7 and encrypts in CBC mode; wiped on drop.
pub struct PaddedBlockEncryptingKey {
    algorithm: &'static Algorithm,
    key: CbcEncrypting,
}

impl PaddedBlockEncryptingKey {
    /// A CBC key that pads with PKCS#7.
    pub fn cbc_pkcs7(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Ok(Self {
            algorithm: key.algorithm,
            key: cbc_encrypting(&key),
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &Algorithm {
        self.algorithm
    }

    /// The mode this key encrypts in, always CBC.
    pub fn mode(&self) -> OperatingMode {
        OperatingMode::CBC
    }

    /// Pads `in_out` and encrypts it in place under a random IV, and returns it.
    pub fn encrypt<InOut>(&self, in_out: &mut InOut) -> Result<DecryptionContext, Unspecified>
    where
        InOut: AsMut<[u8]> + for<'in_out> Extend<&'in_out u8>,
    {
        let iv = rind::cipher::CbcIv::random().map_err(crate::error::unspecified)?;
        let context = EncryptionContext::Iv128((*iv.as_bytes()).into());
        self.key
            .padded_encrypt(iv, in_out)
            .map_err(crate::error::unspecified)?;
        Ok(context.into())
    }

    /// Pads `in_out` and encrypts it in place under the caller's IV, which
    /// must be unpredictable, and returns it.
    pub fn less_safe_encrypt<InOut>(
        &self,
        in_out: &mut InOut,
        context: EncryptionContext,
    ) -> Result<DecryptionContext, Unspecified>
    where
        InOut: AsMut<[u8]> + for<'in_out> Extend<&'in_out u8>,
    {
        self.key
            .padded_encrypt(
                rind::cipher::CbcIv::assume_unpredictable(*context.iv()?),
                in_out,
            )
            .map_err(crate::error::unspecified)?;
        Ok(context.into())
    }
}

impl fmt::Debug for PaddedBlockEncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PaddedBlockEncryptingKey")
            .field("algorithm", self.algorithm)
            .field("mode", &self.mode())
            .field("padding", &format_args!("PKCS7"))
            .finish_non_exhaustive()
    }
}

/// A key that decrypts in CBC mode and removes PKCS#7 padding; wiped on drop.
pub struct PaddedBlockDecryptingKey {
    algorithm: &'static Algorithm,
    key: CbcDecrypting,
}

impl PaddedBlockDecryptingKey {
    /// A CBC key that removes PKCS#7 padding.
    pub fn cbc_pkcs7(key: UnboundCipherKey) -> Result<Self, Unspecified> {
        Ok(Self {
            algorithm: key.algorithm,
            key: cbc_decrypting(&key),
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &Algorithm {
        self.algorithm
    }

    /// The mode this key decrypts in, always CBC.
    pub fn mode(&self) -> OperatingMode {
        OperatingMode::CBC
    }

    /// Decrypts `in_out` in place, checks and removes its padding in
    /// constant time, and returns the plaintext at its front.
    pub fn decrypt<'in_out>(
        &self,
        in_out: &'in_out mut [u8],
        context: DecryptionContext,
    ) -> Result<&'in_out mut [u8], Unspecified> {
        self.key
            .padded_decrypt(context.iv()?, in_out)
            .map_err(crate::error::unspecified)
    }
}

impl fmt::Debug for PaddedBlockDecryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PaddedBlockDecryptingKey")
            .field("algorithm", self.algorithm)
            .field("mode", &self.mode())
            .field("padding", &format_args!("PKCS7"))
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only this crate can name the key aws-lc-rs's `TryInto` gives, so only
    /// it can call the conversion, which keeps the key.
    #[test]
    fn unbound_keys_convert_to_the_held_key() {
        let key = UnboundCipherKey::new(&AES_128, &[7; 16]).unwrap();
        let held: private::SymmetricCipherKey = key.try_into().unwrap();
        assert_eq!(held.0.algorithm(), &AES_128);
    }
}
