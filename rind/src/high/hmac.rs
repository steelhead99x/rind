// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! HMAC (Hash Message Authentication Code).
//!
//! HMAC is standardized in [FIPS 198](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf).

use core::fmt;

use super::digest::Digest;
use super::hash::{Hash, HashContext, HashState, LegacySha1, Sha256, Sha384, Sha512};
use crate::Error;
use crate::low::{Entry, Zeroable, ZeroableRef, zeroise_value};
use crate::mid::{sha1, sha2};

/// HMAC's keyed hash states, each one key block in, using hash function `H`.
pub(crate) struct HmacKey<H: Hash> {
    inner: H::State,
    outer: H::State,
}

// Not derived: that would also require `H: Clone`, which code generic over `H: Hash` cannot assume.
impl<H: Hash> Clone for HmacKey<H> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
            outer: self.outer.clone(),
        }
    }
}

impl<H: Hash> HmacKey<H> {
    /// Keys HMAC using the backend's joint pad compression where available.
    pub(super) fn with_key(key: &[u8]) -> Self {
        match H::hmac_states(key) {
            Some((inner, outer)) => Self { inner, outer },
            None => Self::new(key),
        }
    }

    /// Keys HMAC with `key`, which may be any length.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut key_block = H::zeroed_block();

        // shorten long keys
        if key.len() > key_block.len() {
            let h_key = H::hash(key);
            #[expect(
                clippy::indexing_slicing,
                reason = "a hash output is shorter than its block"
            )]
            key_block[..h_key.as_ref().len()].copy_from_slice(h_key.as_ref());
        } else {
            #[expect(
                clippy::indexing_slicing,
                reason = "this branch has key.len() <= key_block.len()"
            )]
            key_block[..key.len()].copy_from_slice(key);
        }

        // compute inner
        for byte in key_block.iter_mut() {
            *byte ^= 0x36;
        }
        let mut inner = H::initial();
        inner.update_blocks(&key_block);

        // and outer
        for byte in key_block.iter_mut() {
            *byte ^= 0x5c ^ 0x36;
        }
        let mut outer = H::initial();
        outer.update_blocks(&key_block);

        Self { inner, outer }
    }

    /// The tag of `message`, finished straight from the keyed states.
    pub(crate) fn sign(&self, message: &[u8]) -> Digest {
        let inner = self.inner.finish_with(message);
        self.outer.finish_with(inner.as_ref())
    }

    /// PBKDF2's rounds after the first: XORs into `t`, which holds the
    /// first, each later tag chained from it, up to the `iterations`th.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the zip it suggests"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "t and u are digests of H, so sum.len() = u.len() and i < sum.len()"
    )]
    fn chain(&self, t: &mut Digest, iterations: u32) {
        let mut u = *t;
        for _ in 1..iterations {
            u = self.sign(u.as_ref());
            // Indexes rather than zipping `iter_mut`, which Aeneas cannot
            // translate; slicing `u` to `t`'s length elides the bounds checks.
            let sum = t.as_mut();
            let next = &u.as_ref()[..sum.len()];
            for i in 0..sum.len() {
                sum[i] ^= next[i];
            }
        }
    }

    /// Starts a tag computation for a message given in pieces.
    pub(crate) fn start(&self) -> Hmac<H> {
        Hmac {
            inner: self.inner.resume(),
            key: self.clone(),
        }
    }
}

impl HmacKey<Sha256> {
    /// [`HmacKey::chain`] on SHA-256's states: each round's message is the
    /// previous 32-byte tag, finished straight from the keyed states with no
    /// [`Digest`] between them, which on x86_64's SHA extensions takes a
    /// sixth less time.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the zip it suggests"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "t is a SHA-256 digest, 32 bytes, and i < 32"
    )]
    fn chain_sha256(&self, t: &mut Digest, iterations: u32) {
        let first = *t;
        let mut sum = [0u8; 32];
        sum.copy_from_slice(&first.as_ref()[..32]);
        let mut u = sum;
        for _ in 1..iterations {
            u = self.outer.0.finish_with(&self.inner.0.finish_with(&u));
            for i in 0..32 {
                sum[i] ^= u[i];
            }
        }
        t.as_mut()[..32].copy_from_slice(&sum);
    }
}

/// An in-progress HMAC computation, using hash function `H`, with the keyed
/// states it restarts from.
// `inner` first, so `Tagged` places it as `digest::Context` places a context.
#[repr(C)]
pub(crate) struct Hmac<H: Hash> {
    inner: H::Context,
    key: HmacKey<H>,
}

// Not derived, as for `HmacKey`.
impl<H: Hash> Clone for Hmac<H> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
            key: self.key.clone(),
        }
    }
}

impl<H: Hash> Hmac<H> {
    /// Add data to be signed.
    pub(crate) fn update(&mut self, bytes: impl AsRef<[u8]>) {
        self.inner.update(bytes.as_ref());
    }

    /// Complete the HMAC signing operation.
    ///
    /// The HMAC output (sometimes called a "signature", or "tag") is returned.
    pub(crate) fn finish(&self) -> Digest {
        let inner = self.inner.finish();
        self.key.outer.finish_with(inner.as_ref())
    }

    /// Completes the HMAC signing operation, and starts a new message under the same key.
    pub(crate) fn sign(&mut self) -> Digest {
        let tag = self.finish();
        self.inner = self.key.inner.resume();
        tag
    }
}

/// An HMAC algorithm, chosen by one of this module's constants.
pub struct Algorithm {
    id: Id,
    tag_len: usize,
    // The only path to the hash's code, so a binary links only the hashes
    // whose algorithms it names.
    key: fn(&[u8]) -> Keyed,
}

// Only the digests HMAC offers, so a key is made for every value.
#[derive(Clone, Copy, Debug)]
pub(super) enum Id {
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

impl Algorithm {
    /// The length of this algorithm's tag, in bytes.
    pub fn tag_len(&self) -> usize {
        self.tag_len
    }

    /// The hash this algorithm runs over.
    pub(super) fn id(&self) -> Id {
        self.id
    }
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Algorithm").field(&self.id).finish()
    }
}

/// HMAC-SHA1, for legacy protocols only.
///
/// HMAC does not rely on SHA-1's broken collision resistance, and STUN
/// (RFC 8489) and SRTP (RFC 3711) still require it.
pub static HMAC_SHA1: Algorithm = Algorithm {
    id: Id::Sha1,
    tag_len: sha1::Sha1Context::OUTPUT_SZ,
    key: Keying::<LegacySha1>::with_key,
};

/// HMAC-SHA256.
pub static HMAC_SHA256: Algorithm = Algorithm {
    id: Id::Sha256,
    tag_len: sha2::Sha256Context::OUTPUT_SZ,
    key: Keying::<Sha256>::with_key,
};

/// HMAC-SHA384.
pub static HMAC_SHA384: Algorithm = Algorithm {
    id: Id::Sha384,
    tag_len: sha2::Sha384Context::OUTPUT_SZ,
    key: Keying::<Sha384>::with_key,
};

/// HMAC-SHA512.
pub static HMAC_SHA512: Algorithm = Algorithm {
    id: Id::Sha512,
    tag_len: sha2::Sha512Context::OUTPUT_SZ,
    key: Keying::<Sha512>::with_key,
};

/// An HMAC key, keyed once and reused for every message; wiped on drop.
pub struct Key(Keyed);

impl Clone for Key {
    fn clone(&self) -> Self {
        // Copy the keyed hash states with the CPU's secret-data protections on.
        let _entry = Entry::new_secret();
        Self(self.0.clone())
    }
}

impl Key {
    /// Keys `algorithm` with `key_value`, which may be any length.
    pub fn new(algorithm: &'static Algorithm, key_value: &[u8]) -> Self {
        let _entry = Entry::new_secret();
        Self((algorithm.key)(key_value))
    }

    /// PBKDF2's rounds after the first: XORs into `t`, which holds the
    /// first, each later tag chained from it, up to the `iterations`th, for
    /// callers that have entered.
    // Out of line: inlined into PBKDF2's loop, LLVM unswitches the loop on
    // the largest variant's `ops`, which a smaller key leaves uninitialized,
    // so memcheck reports a branch on undefined bytes. The cost is one call
    // per output block.
    #[inline(never)]
    pub(super) fn chain(&self, t: &mut Digest, iterations: u32) {
        self.0.chain(t, iterations)
    }

    /// Starts a tag computation, for callers that will not keep it.
    pub(super) fn start(&self) -> Streaming {
        self.0.start()
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        match &self.0 {
            Keyed::Sha1(key) => key.ops.get().algorithm,
            Keyed::Sha256(key) => key.ops.get().algorithm,
            Keyed::Sha384(key) => key.ops.get().algorithm,
            Keyed::Sha512(key) => key.ops.get().algorithm,
        }
    }

    /// The hash this key was made for, which the `Debug` of every key built
    /// on HMAC shows.
    pub(super) fn id(&self) -> Id {
        self.algorithm().id
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Key")
            .field("algorithm", &self.id())
            .finish_non_exhaustive()
    }
}

/// An in-progress tag computation, for a message given in pieces; wiped on drop.
///
/// A clone forks the computation, so messages sharing a prefix process it once.
pub struct Context(Streaming);

impl Clone for Context {
    fn clone(&self) -> Self {
        // Copy the keyed hash states with the CPU's secret-data protections on.
        let _entry = Entry::new_secret();
        Self(self.0.clone())
    }
}

impl Context {
    /// Starts a tag computation under `key`.
    pub fn with_key(key: &Key) -> Self {
        let _entry = Entry::new_secret();
        Self(key.start())
    }

    /// Adds `data` to the message.
    pub fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }

    /// Returns the tag of the message, and starts a new one under the same key.
    #[must_use]
    pub fn sign(&mut self) -> Tag {
        let _entry = Entry::new_secret();
        Tag(self.0.sign())
    }
}

// The caller holds this keyed state for as long as it likes, so it wipes as
// a key does. `Streaming` itself does not, for HKDF's and PBKDF2's copies
// inside a call.
impl Drop for Context {
    fn drop(&mut self) {
        zeroise_value(&mut self.0);
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // An `Id`, not the static, so formatting links no other hash's code.
        let algorithm = match &self.0.0 {
            Tagged::Sha1(_) => Id::Sha1,
            Tagged::Sha256(_) => Id::Sha256,
            Tagged::Sha384(_) => Id::Sha384,
            Tagged::Sha512(_) => Id::Sha512,
        };
        f.debug_struct("Context")
            .field("algorithm", &algorithm)
            .finish_non_exhaustive()
    }
}

/// Returns the tag of `data` under `key`.
#[must_use]
pub fn sign(key: &Key, data: &[u8]) -> Tag {
    let _entry = Entry::new_secret();
    Tag(key.0.sign(data))
}

/// Checks in constant time that `tag` is the whole tag of `data` under `key`.
///
/// Fails with [`Error::BadSignature`] otherwise, including for a truncated tag.
/// To check a tag over a message fed in pieces, or one truncated to a length
/// the protocol fixes (SRTP's HMAC-SHA1-80), sign with a [`Context`] or
/// [`sign`] and compare the agreed prefix with [`crate::constant_time::verify`].
pub fn verify(key: &Key, data: &[u8], tag: &[u8]) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    match key.0.sign(data).ct_equal(tag) {
        true => Ok(()),
        false => Err(Error::BadSignature),
    }
}

/// An HMAC tag.
#[derive(Clone)]
pub struct Tag(Digest);

// The bytes stay out: a tag is secret where HMAC serves as a PRF.
impl fmt::Debug for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tag")
            .field("algorithm", &self.0.id())
            .finish_non_exhaustive()
    }
}

impl AsRef<[u8]> for Tag {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

// All-zero is the `Sha1` variant with all-zero hash states and a `None`
// `ZeroableRef`, which `Zeroable` allows: every other field is a plain integer
// or byte array.
#[derive(Clone)]
#[repr(u8)]
enum Keyed {
    Sha1(Keying<LegacySha1>),
    Sha256(Keying<Sha256>),
    Sha384(Keying<Sha384>),
    Sha512(Keying<Sha512>),
}

impl Keyed {
    fn sign(&self, data: &[u8]) -> Digest {
        match self {
            Self::Sha1(key) => key.sign(data),
            Self::Sha256(key) => key.sign(data),
            Self::Sha384(key) => key.sign(data),
            Self::Sha512(key) => key.sign(data),
        }
    }

    fn chain(&self, t: &mut Digest, iterations: u32) {
        match self {
            Self::Sha1(key) => key.chain(t, iterations),
            Self::Sha256(key) => key.chain(t, iterations),
            Self::Sha384(key) => key.chain(t, iterations),
            Self::Sha512(key) => key.chain(t, iterations),
        }
    }

    fn start(&self) -> Streaming {
        Streaming(match self {
            Self::Sha1(key) => key.start(),
            Self::Sha256(key) => key.start(),
            Self::Sha384(key) => key.start(),
            Self::Sha512(key) => key.start(),
        })
    }
}

impl Drop for Keyed {
    fn drop(&mut self) {
        // Wipes the keyed hash states, the discriminant, and the space a
        // smaller variant leaves unused.
        zeroise_value(self);
    }
}

impl Zeroable for Keyed {}

/// An in-progress tag computation that, unlike a [`Context`], is not wiped on drop.
#[derive(Clone)]
pub(super) struct Streaming(Tagged);

// As `Keyed`, with all-zero hash contexts too. Each `Hmac` sits 16 bytes
// in on 64-bit targets, so, as in `digest::Context`, no 16-byte lane of its
// contexts crosses a cache line. Aligned to a cache line rather than 16
// bytes: on Arrow Lake a `Box`ed context ran up to 50 cycles slower, and
// rind-rustls' `sign_concat` 15, at 16-byte alignment.
#[derive(Clone)]
#[repr(u8, align(64))]
enum Tagged {
    Sha1(Tagging<LegacySha1>),
    Sha256(Tagging<Sha256>),
    Sha384(Tagging<Sha384>),
    Sha512(Tagging<Sha512>),
}

impl Streaming {
    pub(super) fn update(&mut self, data: &[u8]) {
        // The compressors enter instead, so an update that only buffers skips
        // the cost of enabling DIT.
        match &mut self.0 {
            Tagged::Sha1(hmac) => hmac.update(data),
            Tagged::Sha256(hmac) => hmac.update(data),
            Tagged::Sha384(hmac) => hmac.update(data),
            Tagged::Sha512(hmac) => hmac.update(data),
        }
    }

    /// The tag of the message so far, for callers that have entered.
    pub(super) fn finish(&self) -> Digest {
        match &self.0 {
            Tagged::Sha1(hmac) => hmac.finish(),
            Tagged::Sha256(hmac) => hmac.finish(),
            Tagged::Sha384(hmac) => hmac.finish(),
            Tagged::Sha512(hmac) => hmac.finish(),
        }
    }

    /// The tag of the message, restarting under the same key, for callers that have entered.
    fn sign(&mut self) -> Digest {
        match &mut self.0 {
            Tagged::Sha1(hmac) => hmac.sign(),
            Tagged::Sha256(hmac) => hmac.sign(),
            Tagged::Sha384(hmac) => hmac.sign(),
            Tagged::Sha512(hmac) => hmac.sign(),
        }
    }
}

impl Zeroable for Streaming {}

/// A hash HMAC offers, and its places in [`Keyed`] and [`Tagged`].
trait HmacHash: Hash + Sized + 'static {
    const HMAC: &'static Algorithm;

    fn keyed(key: Keying<Self>) -> Keyed;

    fn tagged(hmac: Tagging<Self>) -> Tagged;

    /// PBKDF2's rounds: [`HmacKey::chain`], or one of this hash's own.
    const CHAIN: fn(&HmacKey<Self>, &mut Digest, u32);
}

macro_rules! hmac_hash {
    ($hash:ident, $variant:ident, $algorithm:ident, $chain:path) => {
        impl HmacHash for $hash {
            const HMAC: &'static Algorithm = &$algorithm;

            fn keyed(key: Keying<Self>) -> Keyed {
                Keyed::$variant(key)
            }

            fn tagged(hmac: Tagging<Self>) -> Tagged {
                Tagged::$variant(hmac)
            }

            const CHAIN: fn(&HmacKey<Self>, &mut Digest, u32) = $chain;
        }
    };
}

hmac_hash!(LegacySha1, Sha1, HMAC_SHA1, HmacKey::chain);
hmac_hash!(Sha256, Sha256, HMAC_SHA256, HmacKey::chain_sha256);
hmac_hash!(Sha384, Sha384, HMAC_SHA384, HmacKey::chain);
hmac_hash!(Sha512, Sha512, HMAC_SHA512, HmacKey::chain);

/// A key with its hash's code, which it reaches only through `ops`:
/// matching on [`Keyed`] then names no hash's code.
struct Keying<H: HmacHash> {
    key: HmacKey<H>,
    ops: ZeroableRef<KeyOps<H>>,
}

struct KeyOps<H: HmacHash> {
    algorithm: &'static Algorithm,
    sign: fn(&HmacKey<H>, &[u8]) -> Digest,
    start: fn(&HmacKey<H>) -> Tagged,
    chain: fn(&HmacKey<H>, &mut Digest, u32),
}

// Not derived, as for `HmacKey`.
impl<H: HmacHash> Clone for Keying<H> {
    fn clone(&self) -> Self {
        Entry::assert_secret_held();
        Self {
            key: self.key.clone(),
            ops: self.ops,
        }
    }
}

impl<H: HmacHash> Keying<H> {
    fn with_key(key: &[u8]) -> Keyed {
        H::keyed(Self {
            key: HmacKey::with_key(key),
            ops: ZeroableRef::new(
                const {
                    &KeyOps {
                        algorithm: H::HMAC,
                        sign: HmacKey::sign,
                        start: Tagging::start,
                        chain: H::CHAIN,
                    }
                },
            ),
        })
    }

    fn sign(&self, data: &[u8]) -> Digest {
        (self.ops.get().sign)(&self.key, data)
    }

    fn start(&self) -> Tagged {
        (self.ops.get().start)(&self.key)
    }

    fn chain(&self, t: &mut Digest, iterations: u32) {
        (self.ops.get().chain)(&self.key, t, iterations)
    }
}

/// An in-progress computation with its hash's code, as [`Keying`].
#[repr(C)]
struct Tagging<H: HmacHash> {
    ops: ZeroableRef<TagOps<H>>,
    hmac: Hmac<H>,
}

struct TagOps<H: HmacHash> {
    update: fn(&mut Hmac<H>, &[u8]),
    finish: fn(&Hmac<H>) -> Digest,
    sign: fn(&mut Hmac<H>) -> Digest,
}

// Not derived, as for `HmacKey`.
impl<H: HmacHash> Clone for Tagging<H> {
    fn clone(&self) -> Self {
        Entry::assert_secret_held();
        Self {
            hmac: self.hmac.clone(),
            ops: self.ops,
        }
    }
}

impl<H: HmacHash> Tagging<H> {
    fn start(key: &HmacKey<H>) -> Tagged {
        Entry::assert_secret_held();
        H::tagged(Self {
            hmac: key.start(),
            ops: ZeroableRef::new(
                const {
                    &TagOps {
                        update: |hmac, data| hmac.update(data),
                        finish: Hmac::finish,
                        sign: Hmac::sign,
                    }
                },
            ),
        })
    }

    fn update(&mut self, data: &[u8]) {
        (self.ops.get().update)(&mut self.hmac, data)
    }

    fn finish(&self) -> Digest {
        (self.ops.get().finish)(&self.hmac)
    }

    fn sign(&mut self) -> Digest {
        (self.ops.get().sign)(&mut self.hmac)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::test::*;

    // Each inner context starts on a 16-byte boundary of a
    // cache-line-aligned `Context`.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn layout() {
        assert_eq!(align_of::<Context>(), 64);
        for algorithm in [&HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
            let ctx = Context::with_key(&Key::new(algorithm, b"key"));
            let inner: *const u8 = match &ctx.0.0 {
                Tagged::Sha1(tagging) => core::ptr::from_ref(&tagging.hmac.inner).cast(),
                Tagged::Sha256(tagging) => core::ptr::from_ref(&tagging.hmac.inner).cast(),
                Tagged::Sha384(tagging) => core::ptr::from_ref(&tagging.hmac.inner).cast(),
                Tagged::Sha512(tagging) => core::ptr::from_ref(&tagging.hmac.inner).cast(),
            };
            assert_eq!(
                (inner as usize - core::ptr::from_ref(&ctx) as usize) % 16,
                0
            );
        }
    }

    #[test]
    fn acvp() {
        for (name, algorithm) in [
            ("HMAC-SHA-1-2.0", &HMAC_SHA1),
            ("HMAC-SHA2-256-2.0", &HMAC_SHA256),
            ("HMAC-SHA2-384-2.0", &HMAC_SHA384),
            ("HMAC-SHA2-512-2.0", &HMAC_SHA512),
        ] {
            for group in crate::test::acvp(name) {
                assert_eq!(group.str("testType"), "AFT");
                for test in group.tests() {
                    let key = Key::new(algorithm, &test.hex("key"));
                    let tag = sign(&key, &test.hex("msg"));
                    assert_eq!(&tag.as_ref()[..test.int("macLen") / 8], test.hex("mac"));
                }
            }
        }
    }

    #[test]
    fn sign_resets() {
        for algorithm in ALGORITHMS {
            let key = Key::new(algorithm, b"key");
            let mut ctx = Context::with_key(&key);
            assert_eq!(ctx.sign().as_ref(), sign(&key, &[]).as_ref());
            for message in [&[0x61u8; 3][..], &[0x62; 300], &[], &[0x63; 128]] {
                ctx.update(message);
                assert_eq!(
                    ctx.sign().as_ref(),
                    sign(&key, message).as_ref(),
                    "{algorithm:?}, {} bytes",
                    message.len()
                );
            }
        }
    }

    #[test]
    fn verify_whole_tags_only() {
        for algorithm in ALGORITHMS {
            let key = Key::new(algorithm, b"key");
            let tag = sign(&key, b"message");
            assert_eq!(tag.as_ref().len(), algorithm.tag_len());
            assert_eq!(verify(&key, b"message", tag.as_ref()), Ok(()));

            let short = &tag.as_ref()[..algorithm.tag_len() - 1];
            assert_eq!(verify(&key, b"message", short), Err(Error::BadSignature));
            assert_eq!(verify(&key, b"message", &[]), Err(Error::BadSignature));
            let mut long = tag.as_ref().to_vec();
            long.push(0);
            assert_eq!(verify(&key, b"message", &long), Err(Error::BadSignature));
        }
    }

    #[test]
    fn secret_key_and_message() {
        // Under `admin/ctgrind`, nothing may branch on or index by the key or
        // message. Keys longer than a block are hashed first.
        for algorithm in ALGORITHMS {
            for key_len in [16, 200] {
                let mut key = vec![0x5a; key_len];
                let mut message = [0xa5; 300];
                let reference_key = Key::new(algorithm, &key);
                let wanted = sign(&reference_key, &message);
                let wanted_prefix = sign(&reference_key, &message[..100]);

                crate::low::ct::secret_slice(&mut key);
                crate::low::ct::secret_slice(&mut message);
                let key = Key::new(algorithm, &key);
                let mut ctx = Context::with_key(&key.clone());
                ctx.update(&message[..100]);
                let mut fork = ctx.clone();
                fork.update(&message[100..]);
                assert_eq!(
                    crate::low::ct::into_public(fork.sign()).as_ref(),
                    wanted.as_ref()
                );
                assert_eq!(
                    crate::low::ct::into_public(ctx.sign()).as_ref(),
                    wanted_prefix.as_ref()
                );
                assert_eq!(verify(&key, &message, wanted.as_ref()), Ok(()));
            }
        }
    }

    // HMAC-SHA1 and HMAC-SHA256 on the SHA extensions, which valgrind cannot
    // run, with a secret key and message, for `admin/ct-sde`. HMAC-SHA384 and
    // HMAC-SHA512 run no such instruction but, with AVX-512 FP16, in their key
    // setup (`ct_sde_key_fp16`); `admin/ctgrind` covers the rest through
    // `secret_key_and_message`. The longer key is hashed first, and the
    // messages end in a block that pads within itself, fills it exactly, pads
    // into another, or follows a whole one, both in one call and through a
    // context's buffer.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_hmac() {
        use crate::low::ct_sde;

        assert!(is_x86_feature_detected!("sha"), "the SHA extensions");
        let seed = ct_sde::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        for algorithm in [&HMAC_SHA1, &HMAC_SHA256] {
            for key_len in [16, 200] {
                for message_len in [300, 311, 316, 320] {
                    let (key, message) = (bytes(key_len), bytes(message_len));
                    ct_sde::traced(|| sign(&Key::new(algorithm, &key), &message));
                    ct_sde::traced(|| {
                        let mut ctx = Context::with_key(&Key::new(algorithm, &key));
                        ctx.update(&message);
                        ctx.sign()
                    });
                }
            }
        }
    }

    // HMAC-SHA384's and HMAC-SHA512's key setup on VG's AVX-512 routine, which
    // valgrind cannot run, with a secret key of each length class: one block
    // or less, and a longer one that is hashed first. `admin/ct-sde` runs it
    // on Sapphire Rapids, which has AVX-512 FP16, by its name's `key_fp16`.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_key_fp16() {
        use crate::low::ct_sde;

        assert!(
            crate::low::hmac_vg::sha512(b"key").is_some(),
            "AVX-512 FP16"
        );
        let seed = ct_sde::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        for algorithm in [&HMAC_SHA384, &HMAC_SHA512] {
            for key_len in [0, 16, 128, 129, 200] {
                let key = bytes(key_len);
                ct_sde::traced(|| Key::new(algorithm, &key));
            }
        }
    }

    // VG's key setup, where this CPU runs it, keys HMAC as compressing the
    // pads does, for every kind of key: empty, shorter than a block, exactly
    // one, and longer, which is hashed first.
    #[test]
    fn key_setup_routine_matches_compression() {
        let _entry = Entry::new_secret();
        let key: Vec<u8> = (0..=u8::MAX).cycle().take(600).collect();
        let message: Vec<u8> = (0..=u8::MAX).rev().cycle().take(300).collect();
        for len in (0..=260).chain([300, 511, 512, 600]) {
            let key = &key[..len];
            for message in [&message[..0], &message[..1], &message[..128], &message[..]] {
                assert_eq!(
                    HmacKey::<Sha384>::with_key(key).sign(message).as_ref(),
                    HmacKey::<Sha384>::new(key).sign(message).as_ref(),
                    "SHA-384, key of {len} bytes"
                );
                assert_eq!(
                    HmacKey::<Sha512>::with_key(key).sign(message).as_ref(),
                    HmacKey::<Sha512>::new(key).sign(message).as_ref(),
                    "SHA-512, key of {len} bytes"
                );
            }
        }
    }

    // What valgrind hides, as `ct_sde_hmac`, for `admin/ct-qemu`: HMAC-SHA1
    // and HMAC-SHA256 on armv7's crypto extension, and HMAC-SHA384 and
    // HMAC-SHA512 on aarch64's SHA-512 instructions, which rind takes only
    // with SHA3.
    #[cfg(any(rind_backend = "arm", rind_backend = "aarch64"))]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_hmac() {
        use crate::low::{HaveCryptoExt, ct_qemu};

        assert!(HaveCryptoExt::check().is_some(), "the crypto extension");
        #[cfg(rind_backend = "arm")]
        let algorithms = [&HMAC_SHA1, &HMAC_SHA256];
        #[cfg(rind_backend = "aarch64")]
        let algorithms = {
            assert!(std::arch::is_aarch64_feature_detected!("sha3"), "SHA3");
            [&HMAC_SHA384, &HMAC_SHA512]
        };
        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        for algorithm in algorithms {
            for key_len in [16, 200] {
                let (key, message) = (bytes(key_len), bytes(300));
                ct_qemu::traced(|| sign(&Key::new(algorithm, &key), &message));
            }
        }
    }

    #[test]
    fn cavp() {
        #[derive(Debug, Default)]
        struct Cavp {
            algorithm: Option<&'static Algorithm>,
            key: Vec<u8>,
            message: Vec<u8>,
        }

        impl CavpSink for Cavp {
            fn on_meta(&mut self, meta: &str) {
                self.algorithm = match meta {
                    "L=20" => Some(&HMAC_SHA1),
                    // SHA-224, which rind does not offer.
                    "L=28" => None,
                    "L=32" => Some(&HMAC_SHA256),
                    "L=48" => Some(&HMAC_SHA384),
                    "L=64" => Some(&HMAC_SHA512),
                    _ => panic!("unhandled {meta:?}"),
                };
            }

            fn on_value(&mut self, name: &str, value: Value<'_>) {
                match name {
                    "Klen" | "Tlen" => {}
                    "Count" => println!("  test {}", value.int()),
                    "Key" => self.key = value.bytes(),
                    "Msg" => self.message = value.bytes(),
                    "Mac" => {
                        let Some(algorithm) = self.algorithm else {
                            return;
                        };
                        let tag = sign(&Key::new(algorithm, &self.key), &self.message);
                        // Most vectors truncate the tag.
                        let wanted = value.bytes();
                        assert_eq!(&tag.as_ref()[..wanted.len()], wanted);
                    }
                    _ => {
                        todo!("{self:?} value {name} = {value:?}");
                    }
                }
            }
        }

        process_cavp(
            "../thirdparty/vectors/cavp/hmac/HMAC.rsp",
            &mut Cavp::default(),
        );
    }

    static ALGORITHMS: [&Algorithm; 4] = [&HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512];
}
