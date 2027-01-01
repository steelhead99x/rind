// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::marker::PhantomData;

use crate::Error;
use crate::cipher::Algorithm;
use crate::low::{self, AesDecKey, AesKey, Entry};

/// An AES key that encrypts single blocks.
///
/// Use the bare block cipher only where a protocol specifies it, such as
/// DTLS record number protection. QUIC has [`crate::aead::quic`].
pub struct Aes<A: Algorithm> {
    key: AesKey,
    _algorithm: PhantomData<A>,
}

impl<A: Algorithm> Aes<A> {
    /// Expands an AES key.
    pub fn new(key: &A::KeyBytes) -> Self {
        let _entry = Entry::new_secret();
        Self {
            key: expand_key(key.as_ref()),
            _algorithm: PhantomData,
        }
    }

    /// Expands `key`, which the caller has checked is [`Algorithm::KEY_LEN`]
    /// bytes.
    pub(crate) fn expand(key: &[u8]) -> Self {
        let _entry = Entry::new_secret();
        Self {
            key: expand_key(key),
            _algorithm: PhantomData,
        }
    }

    /// Encrypts one block in place.
    pub fn encrypt_block(&self, block: &mut [u8; 16]) {
        let _entry = Entry::new_secret();
        low::ct::secret_slice(block);
        *block = self.key.encrypt_block(block);
        low::ct::public_slice(block);
    }

    // Inlined up through `HeaderProtectionKey::mask`: the AES-NI kernel is a call,
    // and a second around it cost AES-128's mask up to 1.6 times on a Xeon 6973P-C.
    #[inline(always)]
    pub(crate) fn header_protection_mask(&self, sample: &[u8; 16]) -> [u8; 5] {
        let _entry = Entry::new_secret();
        let block = self.key.encrypt_block(sample);
        let mut mask = [block[0], block[1], block[2], block[3], block[4]];
        low::ct::public_slice(&mut mask);
        mask
    }
}

impl<A: Algorithm> fmt::Debug for Aes<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Aes")
            .field("algorithm", &core::any::type_name::<A>())
            .finish_non_exhaustive()
    }
}

impl<A: Algorithm> core::panic::UnwindSafe for Aes<A> {}
impl<A: Algorithm> core::panic::RefUnwindSafe for Aes<A> {}

/// A nonce for one AES-CTR operation. It is consumed by [`AesCtr::apply_keystream`]
/// and cannot be copied for reuse.
#[must_use = "a CTR nonce must be used for one operation"]
pub struct CtrNonce([u8; 16]);

impl CtrNonce {
    /// The caller must reserve every counter block the operation uses under
    /// this key. Distinct starting blocks alone can yield overlapping ranges.
    ///
    /// ```compile_fail
    /// use rind::cipher::{Aes128, AesCtr, CtrNonce};
    /// let key = AesCtr::<Aes128>::new(&[0; 16]);
    /// let nonce = CtrNonce::assume_unique_for_key([0; 16]);
    /// let _ = key.stream(nonce);
    /// let _ = key.stream(nonce);
    /// ```
    pub fn assume_unique_for_key(counter_block: [u8; 16]) -> Self {
        Self(counter_block)
    }
}

impl fmt::Debug for CtrNonce {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("CtrNonce").finish_non_exhaustive()
    }
}

/// An AES-CTR key with a big-endian counter in the rightmost `COUNTER_BITS`
/// bits. RFC 3686 uses 32 bits and aws-lc-rs uses 128. CTR provides no
/// authentication. Pair it with a MAC or use [`crate::aead`].
pub struct AesCtr<A: Algorithm, const COUNTER_BITS: u8 = 32> {
    key: AesKey,
    _algorithm: PhantomData<A>,
}

impl<A: Algorithm, const COUNTER_BITS: u8> AesCtr<A, COUNTER_BITS> {
    const MASK: u128 = {
        assert!(COUNTER_BITS >= 1 && COUNTER_BITS <= 128);
        u128::MAX >> (128 - COUNTER_BITS)
    };

    /// Expands an AES-CTR key. `COUNTER_BITS` is the width of the rightmost
    /// counter field in each 16-byte counter block. It must be 1 to 128.
    ///
    /// ```compile_fail
    /// use rind::cipher::{Aes128, AesCtr};
    /// let _ = AesCtr::<Aes128, 0>::new(&[0; 16]);
    /// ```
    pub fn new(key: &A::KeyBytes) -> Self {
        let _ = Self::MASK;
        let _entry = Entry::new_secret();
        Self {
            key: expand_key(key.as_ref()),
            _algorithm: PhantomData,
        }
    }

    /// XORs one message with the keystream. A request that would cycle the
    /// counter field and repeat keystream returns [`Error::WrongLength`]
    /// without writing.
    /// For adjacent parts of a message, use [`Self::stream`].
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::unwrap_used,
        reason = "word_mask < 2^32, so segment_blocks <= 2^32 and segment_blocks * 16 fit in u64, and a 16-byte block splits into 12 and 4 bytes"
    )]
    pub fn apply_keystream(&self, nonce: CtrNonce, inout: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        let blocks = inout.len().div_ceil(16) as u128;
        let block = u128::from_be_bytes(nonce.0);
        let counter = block & Self::MASK;
        if blocks.saturating_sub(1) > Self::MASK
            || counter > Self::MASK.saturating_sub(blocks.saturating_sub(1))
        {
            return Err(Error::WrongLength);
        }
        low::ct::secret_slice(inout);

        // Backends advance only the low 32 bits. Split wherever that word
        // or the selected field would wrap, whichever comes first.
        let counter_mask = Self::MASK;
        let word_mask = counter_mask & u128::from(u32::MAX);
        let mut block = block;
        let mut rest = &mut *inout;
        while !rest.is_empty() {
            let segment_blocks = (word_mask - (block & word_mask) + 1) as u64;
            let len = match usize::try_from(segment_blocks * 16) {
                Ok(len) if len < rest.len() => len,
                _ => rest.len(),
            };
            let (segment, next) = rest.split_at_mut(len);
            let bytes = block.to_be_bytes();
            let (nonce, counter) = bytes.split_at(12);
            let counter = u32::from_be_bytes(counter.try_into().unwrap());
            low::aes_ctr::apply(&self.key, nonce.try_into().unwrap(), counter, segment);

            let counter = block.wrapping_add(segment_blocks.into());
            block = (block & !counter_mask) | (counter & counter_mask);
            rest = next;
        }
        low::ct::public_slice(inout);
        Ok(())
    }

    /// Starts a cursor over a unique counter stream. The cursor can be used to
    /// process adjacent chunks without reusing a partial block. A cursor
    /// stops at the end of the counter field, even for a nonzero start.
    pub fn stream(&self, nonce: CtrNonce) -> AesCtrStream<'_, A, COUNTER_BITS> {
        AesCtrStream {
            cipher: Some(self),
            counter: u128::from_be_bytes(nonce.0),
            offset: 16,
            block: [0; 16],
            exhausted: false,
        }
    }
}

impl<A: Algorithm, const COUNTER_BITS: u8> fmt::Debug for AesCtr<A, COUNTER_BITS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AesCtr").finish_non_exhaustive()
    }
}

impl<A: Algorithm, const B: u8> core::panic::UnwindSafe for AesCtr<A, B> {}
impl<A: Algorithm, const B: u8> core::panic::RefUnwindSafe for AesCtr<A, B> {}

/// A stateful AES-CTR cursor.
pub struct AesCtrStream<'a, A: Algorithm, const COUNTER_BITS: u8 = 32> {
    cipher: Option<&'a AesCtr<A, COUNTER_BITS>>,
    counter: u128,
    offset: usize,
    block: [u8; 16],
    exhausted: bool,
}

#[expect(
    unsafe_code,
    reason = "the cursor's all-zero state is valid for its drop wipe"
)]
// SAFETY: `None`, zero integers, and zero arrays are valid stream state.
unsafe impl<A: Algorithm, const COUNTER_BITS: u8> low::Zeroable
    for AesCtrStream<'_, A, COUNTER_BITS>
{
}

impl<A: Algorithm, const B: u8> core::panic::UnwindSafe for AesCtrStream<'_, A, B> {}
impl<A: Algorithm, const B: u8> core::panic::RefUnwindSafe for AesCtrStream<'_, A, B> {}

impl<A: Algorithm, const B: u8> AesCtrStream<'_, A, B> {
    /// XORs the next part of the stream into `inout`. If it would pass the
    /// final counter block, returns [`Error::WrongLength`] without changing
    /// the cursor or the buffer. A partial final block can still be drained.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "offset <= 16, head fits the unused suffix, and the masked counter is at most mask"
    )]
    pub fn apply_keystream(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        let Some(cipher) = self.cipher else {
            return Err(Error::WrongLength);
        };
        let head_len = inout.len().min(16 - self.offset);
        let fresh = inout.len() - head_len;
        let blocks = fresh.div_ceil(16) as u128;
        let mask = AesCtr::<A, B>::MASK;
        let remaining = mask - (self.counter & mask);
        if fresh != 0 && (self.exhausted || blocks - 1 > remaining) {
            return Err(Error::WrongLength);
        }
        let _entry = Entry::new_secret();
        let (head, rest) = inout.split_at_mut(head_len);
        low::ct::secret_slice(head);
        super::util::xor_keystream(head, &self.block[self.offset..]);
        low::ct::public_slice(head);
        self.offset += head_len;
        if fresh == 0 {
            return Ok(());
        }

        let (whole, tail) = rest.split_at_mut(fresh - fresh % 16);
        let first = self.counter;
        if !tail.is_empty() {
            self.block = cipher
                .key
                .encrypt_block(&(first + (blocks - 1)).to_be_bytes());
            low::ct::secret_slice(tail);
            super::util::xor_keystream(tail, &self.block);
            low::ct::public_slice(tail);
            self.offset = tail.len();
        }
        self.exhausted = blocks - 1 == remaining;
        self.counter = first.wrapping_add(blocks);
        if whole.is_empty() {
            return Ok(());
        }
        // The check above covers these blocks, so this cannot fail.
        cipher.apply_keystream(CtrNonce(first.to_be_bytes()), whole)
    }
}

impl<A: Algorithm, const COUNTER_BITS: u8> Drop for AesCtrStream<'_, A, COUNTER_BITS> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

/// Fails with [`Error::WrongLength`] if `len` bytes need more blocks than
/// remain from block `counter` before the 32-bit counter wraps.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a u32 plus a byte count / 16, under 2^60, fits in u64"
)]
fn check_counter(counter: u32, len: usize) -> Result<(), Error> {
    if u64::from(counter) + len.div_ceil(16) as u64 > 1 << 32 {
        return Err(Error::WrongLength);
    }
    Ok(())
}

/// Fails with [`Error::WrongLength`] if an AES-GCM message is past its limits.
///
/// Its counter blocks start at 2, after the tag's, and the AAD's bit length
/// must fit in 64 bits.
pub(super) fn check_gcm_lengths(aad: usize, msg: usize) -> Result<(), Error> {
    if aad as u64 >= 1 << 61 {
        return Err(Error::WrongLength);
    }
    check_counter(2, msg)
}

/// Fails with [`Error::WrongLength`] unless `iv` is an AES-GCM IV: not
/// empty, and with a bit length that fits in 64 bits.
pub(crate) fn check_gcm_iv(iv: &[u8]) -> Result<(), Error> {
    if iv.is_empty() || iv.len() as u64 >= 1 << 61 {
        return Err(Error::WrongLength);
    }
    Ok(())
}

/// Expands `key`, which the caller has checked is 16, 24, or 32 bytes.
pub(super) fn expand_key(key: &[u8]) -> AesKey {
    match key.len() {
        16 => expand_copy::<16>(key),
        24 => expand_copy::<24>(key),
        _ => expand_copy::<32>(key),
    }
}

/// Expands a copy of `key`, which is `N` bytes.
///
/// `N` is a constant so the copy is a few fixed-size moves. A variable-length
/// one calls `memcpy`, which stores 24 bytes as two overlapping 16-byte
/// halves, and the AES-192 expansion's first 16-byte load then reads across
/// both, which store forwarding cannot serve: about 10 ns of a 100 ns key.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "N is 16, 24, or 32, within the 32-byte copy"
)]
fn expand_copy<const N: usize>(key: &[u8]) -> AesKey {
    // Mark a copy: the caller's buffer may be shared, or a promoted constant.
    let mut copy = [0u8; 32];
    let copy_key = &mut copy[..N];
    copy_key.copy_from_slice(key);
    low::ct::secret_slice(copy_key);
    AesKey::new(copy_key)
}

/// Expands `key` for decryption, which the caller has checked is 16, 24, or
/// 32 bytes.
#[cfg_attr(rind_backend = "aarch64", inline(always))]
pub(super) fn expand_dec_key(key: &[u8]) -> AesDecKey {
    // Share the expansion across lengths so AArch64 expands into the returned
    // key without moving a schedule out of each match arm.
    let mut copy = [0u8; 32];
    let copy_key = match key.len() {
        16 => copy_dec_key::<16>(key, &mut copy),
        24 => copy_dec_key::<24>(key, &mut copy),
        _ => copy_dec_key::<32>(key, &mut copy),
    };
    low::ct::secret_slice(copy_key);
    AesDecKey::new(copy_key)
}

/// Copy each key with fixed-size moves, as in [`expand_copy`].
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "N is 16, 24, or 32, within the 32-byte copy"
)]
fn copy_dec_key<'a, const N: usize>(key: &[u8], copy: &'a mut [u8; 32]) -> &'a mut [u8] {
    let copy_key = &mut copy[..N];
    copy_key.copy_from_slice(key);
    copy_key
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cipher::{Aes128, Aes192, Aes256};
    use crate::test::{Acvp, acvp};

    macro_rules! for_aes {
        ($key:expr, |$A:ident, $k:ident| $body:block) => {{
            let $k = $key;
            match $k.len() {
                16 => {
                    type $A = Aes128;
                    $body
                }
                24 => {
                    type $A = Aes192;
                    $body
                }
                32 => {
                    type $A = Aes256;
                    $body
                }
                _ => panic!("unexpected AES key length {}", $k.len()),
            }
        }};
    }

    #[test]
    fn acvp_ecb() {
        for group in acvp("ACVP-AES-ECB-1.0") {
            assert_eq!(group.str("direction"), "encrypt");
            for test in group.tests() {
                let mut key = test.hex("key");
                match group.str("testType") {
                    "AFT" => for_aes!(key.as_slice(), |A, key| {
                        let aes = Aes::<A>::new(key.try_into().unwrap());
                        let mut text = test.hex("pt");
                        let (blocks, rest) = text.as_chunks_mut::<16>();
                        assert!(rest.is_empty());
                        for block in blocks {
                            aes.encrypt_block(block);
                        }
                        assert_eq!(text, test.hex("ct"));
                    }),
                    "MCT" => {
                        let mut block: [u8; 16] = test.hex("pt").try_into().unwrap();
                        for result in test["resultsArray"].as_array().unwrap() {
                            assert_eq!(key, result.hex("key"));
                            assert_eq!(block, &result.hex("pt")[..]);
                            let mut previous = block;
                            for_aes!(key.as_slice(), |A, key| {
                                let aes = Aes::<A>::new(key.try_into().unwrap());
                                for _ in 0..1000 {
                                    previous = block;
                                    aes.encrypt_block(&mut block);
                                }
                            });
                            assert_eq!(block, &result.hex("ct")[..]);
                            crate::test::aes_mct_next_key(&mut key, &previous, &block);
                        }
                    }
                    other => panic!("unexpected test type {other}"),
                }
            }
        }
    }

    #[test]
    fn acvp_ctr() {
        for group in acvp("ACVP-AES-CTR-1.0") {
            assert_eq!(group.str("internalTestType"), "RFC3686");
            let (input, output) = match group.str("direction") {
                "encrypt" => ("pt", "ct"),
                "decrypt" => ("ct", "pt"),
                other => panic!("unexpected direction {other}"),
            };
            for test in group.tests() {
                let key = test.hex("key");
                for_aes!(key.as_slice(), |A, key| {
                    let ctr = AesCtr::<A, 32>::new(key.try_into().unwrap());
                    let mut text = test.hex(input);
                    ctr.apply_keystream(
                        CtrNonce::assume_unique_for_key(test.hex("iv").try_into().unwrap()),
                        &mut text,
                    )
                    .unwrap();
                    let spare_bits = text.len() * 8 - test.int("payloadLen");
                    if let Some(last) = text.last_mut() {
                        *last &= 0xff << spare_bits;
                    }
                    assert_eq!(text, test.hex(output));
                });
            }
        }
    }

    #[test]
    fn srtp_aes_cm() {
        for (key, first, last) in [
            (
                "2b7e151628aed2a6abf7158809cf4f3c",
                "e03ead0935c95e80e166b16dd92b4eb4d23513162b02d0f72a43a2fe4a5f97ab41e95b3bb0a2e8dd477901e4fca894c0",
                "ec8cdf7398607cb0f2d21675ea9ea1e4362b7c3c6773516318a077d7fc5073ae6a2cc3787889374fbeb4c81b17ba6c44",
            ),
            (
                "57f82fe3613fd170a85ec93c40b1f0922ec4cb0dc025b58272147cc438944a98",
                "92bdd28a93c3f52511c677d08b5515a49da71b2378a854f67050756ded165bac63c4868b7096d88421b563b8c94c9a31",
                "cea518c90fd91ced9cbb18c078a547113dbc4814f4da5f00a08772b63c6a046d6eb246913062a16891433e97dd01a57f",
            ),
        ] {
            let key = hex::decode(key).unwrap();
            let mut iv = [0u8; 16];
            iv.copy_from_slice(&hex::decode("f0f1f2f3f4f5f6f7f8f9fafbfcfd0000").unwrap());
            let mut keystream = vec![0u8; 65282 * 16];
            for_aes!(key.as_slice(), |A, key| {
                AesCtr::<A, 16>::new(key.try_into().unwrap())
                    .apply_keystream(CtrNonce::assume_unique_for_key(iv), &mut keystream)
                    .unwrap();
            });
            assert_eq!(hex::encode(&keystream[..48]), first);
            assert_eq!(hex::encode(&keystream[keystream.len() - 48..]), last);
        }
    }

    // Every counter width against a model encrypting one counter block at a
    // time, from counters that carry out of the backends' 32-bit word, with
    // the bits above the counter set so a carry into them shows.
    fn check_counter_bits_model<const B: u8>() {
        let key = [0x42u8; 16];
        let aes = Aes::<Aes128>::new(&key);
        let fixed = u128::from_be_bytes([0xa5; 16]);
        let mask = u128::MAX >> (128 - B);
        for start in [
            0,
            1,
            mask.wrapping_sub(3) & mask,
            mask,
            ((1 << 32) - 3) & mask,
        ] {
            for len in [0usize, 1, 15, 16, 17, 32, 33, 64, 127, 128, 129, 300]
                .into_iter()
                .filter(|len| {
                    len.div_ceil(16) as u128 <= mask.saturating_sub(start).saturating_add(1)
                })
            {
                let block = (fixed & !mask) | start;
                let msg: Vec<u8> = (0..len).map(|i| u8::try_from(i).unwrap_or(0)).collect();
                let mut want = msg.clone();
                for (i, chunk) in (0u128..).zip(want.chunks_mut(16)) {
                    let mut keystream =
                        ((block & !mask) | (block.wrapping_add(i) & mask)).to_be_bytes();
                    aes.encrypt_block(&mut keystream);
                    for (b, k) in chunk.iter_mut().zip(keystream) {
                        *b ^= k;
                    }
                }
                let mut got = msg;
                AesCtr::<Aes128, B>::new(&key)
                    .apply_keystream(
                        CtrNonce::assume_unique_for_key(block.to_be_bytes()),
                        &mut got,
                    )
                    .unwrap();
                assert_eq!(got, want, "{B} bits from {start:#x}, {len} bytes");
            }
        }
    }

    #[test]
    fn counter_bits_match_model() {
        check_counter_bits_model::<1>();
        check_counter_bits_model::<2>();
        check_counter_bits_model::<7>();
        check_counter_bits_model::<8>();
        check_counter_bits_model::<16>();
        check_counter_bits_model::<31>();
        check_counter_bits_model::<32>();
        check_counter_bits_model::<33>();
        check_counter_bits_model::<63>();
        check_counter_bits_model::<64>();
        check_counter_bits_model::<96>();
        check_counter_bits_model::<127>();
        check_counter_bits_model::<128>();
    }

    #[test]
    fn aes_ctr_refuses_counter_reuse() {
        for bits in [1u8, 4, 8] {
            let counter = [0u8; 16];
            let max = 16usize << bits;
            macro_rules! check {
                ($b:literal) => {{
                    let ctr = AesCtr::<Aes128, $b>::new(&[0x42; 16]);
                    for len in [0, max - 15, max] {
                        ctr.apply_keystream(
                            CtrNonce::assume_unique_for_key(counter),
                            &mut vec![0; len],
                        )
                        .unwrap();
                    }
                    let mut buf = vec![0xaa; max + 1];
                    assert_eq!(
                        ctr.apply_keystream(CtrNonce::assume_unique_for_key(counter), &mut buf),
                        Err(Error::WrongLength)
                    );
                    assert!(buf.iter().all(|b| *b == 0xaa));
                }};
            }
            match bits {
                1 => check!(1),
                4 => check!(4),
                8 => check!(8),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn aes_block() {
        let aes = Aes::<Aes128>::new(&[0; 16]);
        let mut block = [0; 16];
        aes.encrypt_block(&mut block);
        assert_eq!(
            block,
            hex::decode("66e94bd4ef8a2c3b884cfa59ca342b2e")
                .unwrap()
                .as_slice()
        );
    }

    #[test]
    fn ctr_stream_matches_one_shot() {
        let ctr = AesCtr::<Aes256, 32>::new(&[0; 32]);
        let nonce = [0; 16];
        let mut whole = vec![7; 37];
        ctr.apply_keystream(CtrNonce::assume_unique_for_key(nonce), &mut whole)
            .unwrap();
        let mut split = vec![7; 37];
        let mut stream = ctr.stream(CtrNonce::assume_unique_for_key(nonce));
        stream.apply_keystream(&mut split[..5]).unwrap();
        stream.apply_keystream(&mut split[5..]).unwrap();
        assert_eq!(whole, split);
    }

    #[test]
    fn ctr_stream_refuses_after_last_block() {
        let ctr = AesCtr::<Aes128, 32>::new(&[0; 16]);
        let mut last = [0u8; 16];
        let mut stream = ctr.stream(CtrNonce::assume_unique_for_key([0xff; 16]));
        stream.apply_keystream(&mut last).unwrap();
        let mut past = [0x5au8; 1];
        assert_eq!(stream.apply_keystream(&mut past), Err(Error::WrongLength));
        assert_eq!(past, [0x5a]);
    }

    #[test]
    fn ctr_stream_drains_a_partial_last_block() {
        let ctr = AesCtr::<Aes128, 32>::new(&[0; 16]);
        let nonce = || CtrNonce::assume_unique_for_key([0xff; 16]);
        let mut whole = [0x5au8; 16];
        ctr.apply_keystream(nonce(), &mut whole).unwrap();

        let mut stream = ctr.stream(nonce());
        let mut split = [0x5au8; 17];
        stream.apply_keystream(&mut split[..5]).unwrap();
        // One byte past the block is refused, and takes none of its keystream.
        assert_eq!(
            stream.apply_keystream(&mut split[5..]),
            Err(Error::WrongLength)
        );
        assert_eq!(split[5..], [0x5a; 12]);
        stream.apply_keystream(&mut split[5..16]).unwrap();
        assert_eq!(split[..16], whole);
        assert_eq!(
            stream.apply_keystream(&mut split[16..]),
            Err(Error::WrongLength)
        );
        assert_eq!(split[16], 0x5a);
    }

    #[test]
    fn ctr_stream_refuses_small_width_overflow() {
        let ctr = AesCtr::<Aes128, 1>::new(&[0; 16]);
        let mut stream = ctr.stream(CtrNonce::assume_unique_for_key([0; 16]));
        let mut buf = [0xaau8; 48];
        assert_eq!(stream.apply_keystream(&mut buf), Err(Error::WrongLength));
        assert_eq!(buf, [0xaau8; 48]);
    }
}
