// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;

use crate::Error;
use crate::low::{self, Entry, zeroise_value};

/// A ChaCha20 key, for the bare stream cipher with a 96-bit nonce and a 32-bit block counter.
///
/// ChaCha20 provides no authentication. Pair it with a MAC or use [`crate::aead`].
pub struct ChaCha20 {
    key: [u8; 32],
}

/// A nonce for one ChaCha20 operation. It is consumed and cannot be copied.
#[must_use = "a ChaCha20 nonce must be used for one operation"]
pub struct ChaChaNonce {
    nonce: [u8; 12],
    counter: u32,
}

impl ChaChaNonce {
    /// Reserve a unique nonce for the entire message under this key. A
    /// different starting counter alone does not prevent overlap.
    ///
    /// ```compile_fail
    /// use rind::cipher::{ChaCha20, ChaChaNonce};
    /// let key = ChaCha20::new(&[0; 32]);
    /// let nonce = ChaChaNonce::assume_unique_for_key([0; 12], 0);
    /// let _ = key.stream(nonce);
    /// let _ = key.stream(nonce);
    /// ```
    pub fn assume_unique_for_key(nonce: [u8; 12], counter: u32) -> Self {
        Self { nonce, counter }
    }
}

impl fmt::Debug for ChaChaNonce {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChaChaNonce").finish_non_exhaustive()
    }
}

impl ChaCha20 {
    /// Makes a key from 32 bytes of key material.
    pub fn new(key: &[u8; 32]) -> Self {
        Self {
            key: low::ct::into_secret(*key),
        }
    }

    /// XORs one message with the keystream. If the counter would wrap,
    /// returns [`Error::WrongLength`] without changing `inout`. Use
    /// [`Self::stream`] for adjacent chunks of one message.
    pub fn apply_keystream(&self, nonce: ChaChaNonce, inout: &mut [u8]) -> Result<(), Error> {
        check_counter(nonce.counter, inout.len())?;
        let _entry = Entry::new_secret();
        low::ct::secret_slice(inout);
        let mut counter_nonce = [0u8; 16];
        counter_nonce[..4].copy_from_slice(&nonce.counter.to_le_bytes());
        counter_nonce[4..].copy_from_slice(&nonce.nonce);
        low::chacha20::ChaCha20::new(&self.key, &counter_nonce).cipher(inout);
        low::ct::public_slice(inout);
        Ok(())
    }

    /// Starts a cursor over a unique counter stream.
    pub fn stream(&self, nonce: ChaChaNonce) -> ChaCha20Stream<'_> {
        ChaCha20Stream {
            cipher: Some(self),
            nonce: nonce.nonce,
            counter: nonce.counter,
            offset: 64,
            block: [0; 64],
            exhausted: false,
        }
    }

    /// The QUIC header-protection mask for `sample` (RFC 9001 section 5.4.4).
    pub(crate) fn header_protection_mask(&self, sample: &[u8; 16]) -> [u8; 5] {
        let _entry = Entry::new_secret();
        let block = low::chacha20_block(&self.key, sample);
        let mut mask = [block[0], block[1], block[2], block[3], block[4]];
        low::ct::public_slice(&mut mask);
        mask
    }
}

impl fmt::Debug for ChaCha20 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChaCha20").finish_non_exhaustive()
    }
}

impl core::panic::UnwindSafe for ChaCha20 {}
impl core::panic::RefUnwindSafe for ChaCha20 {}

impl Drop for ChaCha20 {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}
low::zeroable!(unsafe impl Zeroable for ChaCha20);

/// A stateful ChaCha20 cursor.
pub struct ChaCha20Stream<'a> {
    cipher: Option<&'a ChaCha20>,
    nonce: [u8; 12],
    counter: u32,
    offset: usize,
    block: [u8; 64],
    exhausted: bool,
}

// SAFETY: a zero reference option is None, and the other fields are integers,
// byte arrays and a boolean.
low::zeroable!(unsafe impl Zeroable for ChaCha20Stream<'_>);

impl ChaCha20Stream<'_> {
    /// XORs the next part of the stream into `inout`. If it would pass the
    /// final block, returns [`Error::WrongLength`] with both arguments unchanged.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "offset <= 64, head fits the unused suffix, and check_counter bounds every new block by u32::MAX"
    )]
    pub fn apply_keystream(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        let Some(cipher) = self.cipher else {
            return Err(Error::WrongLength);
        };
        let head_len = inout.len().min(64 - self.offset);
        let fresh = inout.len() - head_len;
        if self.exhausted && fresh != 0 {
            return Err(Error::WrongLength);
        }
        check_counter(self.counter, fresh)?;
        let _entry = Entry::new_secret();
        let (head, rest) = inout.split_at_mut(head_len);
        low::ct::secret_slice(head);
        super::util::xor_keystream(head, &self.block[self.offset..]);
        low::ct::public_slice(head);
        self.offset += head_len;
        if fresh == 0 {
            return Ok(());
        }

        let (whole, tail) = rest.split_at_mut(fresh - fresh % 64);
        let first = self.counter;
        if !tail.is_empty() {
            let last = first + (fresh / 64) as u32;
            let mut counter_nonce = [0; 16];
            counter_nonce[..4].copy_from_slice(&last.to_le_bytes());
            counter_nonce[4..].copy_from_slice(&self.nonce);
            self.block = low::chacha20_block(&cipher.key, &counter_nonce);
            low::ct::secret_slice(tail);
            super::util::xor_keystream(tail, &self.block);
            low::ct::public_slice(tail);
            self.offset = tail.len();
        }
        self.counter = first.wrapping_add(fresh.div_ceil(64) as u32);
        self.exhausted = self.counter == 0;
        if whole.is_empty() {
            return Ok(());
        }
        // The check above covers these blocks, so this cannot fail.
        let nonce = ChaChaNonce {
            nonce: self.nonce,
            counter: first,
        };
        cipher.apply_keystream(nonce, whole)
    }
}

impl core::panic::UnwindSafe for ChaCha20Stream<'_> {}
impl core::panic::RefUnwindSafe for ChaCha20Stream<'_> {}

impl Drop for ChaCha20Stream<'_> {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}

/// Checks that a message does not wrap ChaCha20's 32-bit block counter.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "the byte count divided by 64 fits in u64"
)]
pub(super) fn check_counter(counter: u32, len: usize) -> Result<(), Error> {
    if u64::from(counter) + len.div_ceil(64) as u64 > 1 << 32 {
        Err(Error::WrongLength)
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc8439() {
        let key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let nonce = hex::decode("000000000000004a00000000").unwrap();
        let mut buf = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.".to_vec();
        ChaCha20::new(&key)
            .apply_keystream(
                ChaChaNonce::assume_unique_for_key(nonce.try_into().unwrap(), 1),
                &mut buf,
            )
            .unwrap();
        assert_eq!(
            hex::encode(&buf),
            "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b\
             f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8\
             07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736\
             5af90bbf74a35be6b40b8eedf2785e42874d"
        );
    }

    #[test]
    fn stream_split() {
        let key = ChaCha20::new(&[7; 32]);
        let nonce = [9; 12];
        let mut a = vec![0; 71];
        key.apply_keystream(ChaChaNonce::assume_unique_for_key(nonce, 1), &mut a)
            .unwrap();
        let mut b = vec![0; 71];
        let mut stream = key.stream(ChaChaNonce::assume_unique_for_key(nonce, 1));
        stream.apply_keystream(&mut b[..3]).unwrap();
        stream.apply_keystream(&mut b[3..]).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn stream_refuses_after_last_block() {
        let key = ChaCha20::new(&[7; 32]);
        let mut last = [0u8; 64];
        let mut stream = key.stream(ChaChaNonce::assume_unique_for_key([9; 12], u32::MAX));
        stream.apply_keystream(&mut last).unwrap();
        let mut past = [0x5au8; 1];
        assert_eq!(stream.apply_keystream(&mut past), Err(Error::WrongLength));
        assert_eq!(past, [0x5a]);
    }

    #[test]
    fn stream_drains_a_partial_last_block() {
        let key = ChaCha20::new(&[7; 32]);
        let nonce = || ChaChaNonce::assume_unique_for_key([9; 12], u32::MAX);
        let mut whole = [0x5au8; 64];
        key.apply_keystream(nonce(), &mut whole).unwrap();

        let mut stream = key.stream(nonce());
        let mut split = [0x5au8; 65];
        stream.apply_keystream(&mut split[..5]).unwrap();
        // One byte past the block is refused, and takes none of its keystream.
        assert_eq!(
            stream.apply_keystream(&mut split[5..]),
            Err(Error::WrongLength)
        );
        assert_eq!(split[5..], [0x5a; 60]);
        stream.apply_keystream(&mut split[5..64]).unwrap();
        assert_eq!(split[..64], whole);
        assert_eq!(
            stream.apply_keystream(&mut split[64..]),
            Err(Error::WrongLength)
        );
        assert_eq!(split[64], 0x5a);
    }

    #[test]
    fn counter_end() {
        let key = ChaCha20::new(&[7; 32]);
        let nonce = [9; 12];
        let start = u32::MAX - 9;
        let msg: Vec<u8> = (0..641).map(|i| i as u8).collect();
        let mut want = msg[..640].to_vec();
        for (i, block) in want.chunks_mut(64).enumerate() {
            key.apply_keystream(
                ChaChaNonce::assume_unique_for_key(nonce, start + i as u32),
                block,
            )
            .unwrap();
        }
        let mut got = msg[..640].to_vec();
        key.apply_keystream(ChaChaNonce::assume_unique_for_key(nonce, start), &mut got)
            .unwrap();
        assert_eq!(got, want);
        let mut past = msg.clone();
        assert_eq!(
            key.apply_keystream(ChaChaNonce::assume_unique_for_key(nonce, start), &mut past),
            Err(Error::WrongLength)
        );
        assert_eq!(past, msg);
    }

    #[test]
    fn counter_limits() {
        assert_eq!(check_counter(u32::MAX, 64), Ok(()));
        assert_eq!(check_counter(u32::MAX, 65), Err(Error::WrongLength));
        #[cfg(target_pointer_width = "64")]
        {
            let max_aead = ((1 << 32) - 1) * 64;
            assert_eq!(check_counter(1, max_aead), Ok(()));
            assert_eq!(check_counter(1, max_aead + 1), Err(Error::WrongLength));
        }
    }
}
