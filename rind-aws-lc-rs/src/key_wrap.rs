//! Key wrap (RFC 3394) and key wrap with padding (RFC 5649) with AES.

use core::fmt;

use rind::cipher::{Aes128, Aes256};
use rind::key_wrap::{AesKek as RindAesKek, Kw, Kwp};

use crate::error::{Unspecified, unspecified};
use crate::sealed::Sealed;
use crate::wipe::Wiped;

/// A block cipher's identity.
#[non_exhaustive]
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum BlockCipherId {
    /// AES with a 128-bit key.
    Aes128,
    /// AES with a 256-bit key.
    Aes256,
}

/// A block cipher a key encryption key can use.
pub trait BlockCipher: 'static + fmt::Debug + Sealed {
    /// The cipher's identity.
    fn id(&self) -> BlockCipherId;

    /// The cipher's key length in bytes.
    fn key_len(&self) -> usize;
}

/// AES as a key wrap block cipher.
pub struct AesBlockCipher {
    id: BlockCipherId,
    key_len: usize,
}

impl BlockCipher for AesBlockCipher {
    fn id(&self) -> BlockCipherId {
        self.id
    }

    fn key_len(&self) -> usize {
        self.key_len
    }
}

impl Sealed for AesBlockCipher {}

impl fmt::Debug for AesBlockCipher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.id, f)
    }
}

/// AES with a 128-bit key.
pub const AES_128: AesBlockCipher = AesBlockCipher {
    id: BlockCipherId::Aes128,
    key_len: 16,
};

/// AES with a 256-bit key.
pub const AES_256: AesBlockCipher = AesBlockCipher {
    id: BlockCipherId::Aes256,
    key_len: 32,
};

/// Key wrap (RFC 3394).
pub trait KeyWrap: Sealed {
    /// Wraps `plaintext`, a multiple of 8 bytes from 16, into the start of
    /// `output`, which must be at least 8 bytes longer, returning the wrapped
    /// key.
    fn wrap<'output>(
        self,
        plaintext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified>;

    /// Unwraps `ciphertext` into the start of `output`, which must be at
    /// least 8 bytes shorter, returning the unwrapped key.
    fn unwrap<'output>(
        self,
        ciphertext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified>;
}

/// Key wrap with padding (RFC 5649).
pub trait KeyWrapPadded: Sealed {
    /// Wraps `plaintext`, of any length from 1 byte, into the start of
    /// `output`, which must hold it padded to 8 bytes plus 8, returning the
    /// wrapped key.
    fn wrap_with_padding<'output>(
        self,
        plaintext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified>;

    /// Unwraps `ciphertext` into the start of `output`, which must be at
    /// least 8 bytes shorter, returning the unwrapped key.
    fn unwrap_with_padding<'output>(
        self,
        ciphertext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified>;
}

/// An AES key encryption key.
pub type AesKek = KeyEncryptionKey<AesBlockCipher>;

/// A key encryption key, which wraps other keys.
pub struct KeyEncryptionKey<Cipher: BlockCipher> {
    cipher: &'static Cipher,
    key: Wiped<[u8; 32]>,
}

impl<Cipher: BlockCipher> KeyEncryptionKey<Cipher> {
    /// Makes a key encryption key from `key`, which must be `cipher`'s key
    /// length.
    #[expect(
        clippy::indexing_slicing,
        reason = "the checked cipher key length is at most the fixed 32-byte storage"
    )]
    pub fn new(cipher: &'static Cipher, key: &[u8]) -> Result<Self, Unspecified> {
        if key.len() != cipher.key_len() {
            return Err(Unspecified);
        }
        let mut copy = [0u8; 32];
        copy[..key.len()].copy_from_slice(key);
        Ok(Self {
            cipher,
            key: Wiped::new(copy),
        })
    }

    /// The block cipher's identity.
    pub fn block_cipher_id(&self) -> BlockCipherId {
        self.cipher.id()
    }
}

impl<Cipher: BlockCipher> Sealed for KeyEncryptionKey<Cipher> {}

impl KeyEncryptionKey<AesBlockCipher> {
    /// The key's bytes for AES-128, in place, since a copy would not be wiped.
    fn aes128(&self) -> &[u8; 16] {
        self.key.first_chunk().expect("16 is at most 32")
    }
}

impl KeyWrap for KeyEncryptionKey<AesBlockCipher> {
    #[expect(
        clippy::expect_used,
        reason = "self.key is a 32-byte array, as long as the longer slice"
    )]
    fn wrap<'output>(
        self,
        plaintext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified> {
        let len = plaintext.len().checked_add(8).ok_or(Unspecified)?;
        let output = output.get_mut(..len).ok_or(Unspecified)?;
        match self.cipher.id() {
            BlockCipherId::Aes128 => {
                RindAesKek::<Aes128, Kw>::new(self.aes128()).wrap_key(plaintext, output)
            }
            BlockCipherId::Aes256 => {
                RindAesKek::<Aes256, Kw>::new(&self.key).wrap_key(plaintext, output)
            }
        }
        .map_err(unspecified)?;
        Ok(output)
    }

    #[expect(
        clippy::expect_used,
        reason = "self.key is a 32-byte array, as long as the longer slice"
    )]
    fn unwrap<'output>(
        self,
        ciphertext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified> {
        let len = ciphertext.len().checked_sub(8).ok_or(Unspecified)?;
        let output = output.get_mut(..len).ok_or(Unspecified)?;
        match self.cipher.id() {
            BlockCipherId::Aes128 => {
                RindAesKek::<Aes128, Kw>::new(self.aes128()).unwrap_key(ciphertext, output)
            }
            BlockCipherId::Aes256 => {
                RindAesKek::<Aes256, Kw>::new(&self.key).unwrap_key(ciphertext, output)
            }
        }
        .map_err(unspecified)
    }
}

impl KeyWrapPadded for KeyEncryptionKey<AesBlockCipher> {
    #[expect(
        clippy::expect_used,
        reason = "self.key is a 32-byte array, as long as the longer slice"
    )]
    fn wrap_with_padding<'output>(
        self,
        plaintext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified> {
        let len = plaintext
            .len()
            .checked_next_multiple_of(8)
            .and_then(|len| len.checked_add(8))
            .ok_or(Unspecified)?;
        let output = output.get_mut(..len).ok_or(Unspecified)?;
        match self.cipher.id() {
            BlockCipherId::Aes128 => {
                RindAesKek::<Aes128, Kwp>::new(self.aes128()).wrap_key(plaintext, output)
            }
            BlockCipherId::Aes256 => {
                RindAesKek::<Aes256, Kwp>::new(&self.key).wrap_key(plaintext, output)
            }
        }
        .map_err(unspecified)?;
        Ok(output)
    }

    #[expect(
        clippy::expect_used,
        reason = "self.key is a 32-byte array, as long as the longer slice"
    )]
    fn unwrap_with_padding<'output>(
        self,
        ciphertext: &[u8],
        output: &'output mut [u8],
    ) -> Result<&'output mut [u8], Unspecified> {
        let len = ciphertext.len().checked_sub(8).ok_or(Unspecified)?;
        let output = output.get_mut(..len).ok_or(Unspecified)?;
        match self.cipher.id() {
            BlockCipherId::Aes128 => {
                RindAesKek::<Aes128, Kwp>::new(self.aes128()).unwrap_key(ciphertext, output)
            }
            BlockCipherId::Aes256 => {
                RindAesKek::<Aes256, Kwp>::new(&self.key).unwrap_key(ciphertext, output)
            }
        }
        .map_err(unspecified)
    }
}

impl<Cipher: BlockCipher> fmt::Debug for KeyEncryptionKey<Cipher> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyEncryptionKey")
            .field("cipher", self.cipher)
            .finish_non_exhaustive()
    }
}
