// Copyright (c) The mldsa-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-DSA, as FIPS 204 specifies it: a port of mldsa-native v2.0.0's
//! `sign.c`, `packing.c`, `poly.c`, and `poly_kl.c` over the `low` layer's
//! arithmetic, which is s2n-bignum's where it has a routine.
//!
//! Like mldsa-native, signing declassifies which attempt it accepts, and why
//! it rejects the others: FIPS 204's security argument makes them public.
//!
//! Coefficient arithmetic wraps: the bounds rule out overflow, and a debug
//! build's overflow check would branch on secret values.

// A parameter set's dimensions are associated constants, which stable Rust
// cannot pass as `as_chunks`'s const argument in generic code.
#![expect(
    clippy::chunks_exact_to_as_chunks,
    reason = "as_chunks takes no associated constant in generic code"
)]

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt;
use core::mem::ManuallyDrop;
use core::num::NonZero;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::Error;
use crate::error::KeyFormatError;
use crate::low::{self, Entry, MldsaPoly as Poly};
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::sha3::{
    SHAKE_128_R_BYTES, SHAKE_256_R_BYTES, Shake128x8, Shake256, Shake256Sponge, Shake256x8,
};
use crate::mid::util::Array;

const N: usize = 256;
const Q: i32 = 8380417;
const D: u32 = 13;

/// The length of a key's seed, `xi`.
pub(crate) const SEED_LEN: usize = 32;
pub(crate) const TR_LEN: usize = 64;
pub(crate) const MU_LEN: usize = 64;
const RND_LEN: usize = 32;
const T1_PACKED: usize = 320;
const T0_PACKED: usize = 416;

/// mldsa-native's `MLD_MAX_KAPPA`: a mask's nonce is 16 bits.
const MAX_KAPPA: usize = 0xffff;

/// ML-DSA-44, as standardised by FIPS 204.
#[derive(Debug)]
pub enum MlDsa44 {}

/// ML-DSA-65, as standardised by FIPS 204.
#[derive(Debug)]
pub enum MlDsa65 {}

/// ML-DSA-87, as standardised by FIPS 204.
#[derive(Debug)]
pub enum MlDsa87 {}

/// A FIPS 204 parameter set: its dimensions `K` and `L` and its bounds, with
/// the arrays its encodings fill, which stable Rust cannot size from the
/// constants.
///
/// Its bounds, like [`Array`]'s, let a generic caller rely on the auto
/// traits every key and signature has.
pub trait Params: fmt::Debug + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static {
    #[doc(hidden)]
    const K: usize;
    #[doc(hidden)]
    const L: usize;
    #[doc(hidden)]
    const ETA: i32;
    #[doc(hidden)]
    const TAU: usize;
    #[doc(hidden)]
    const GAMMA1_BITS: u32;
    #[doc(hidden)]
    const GAMMA2: i32;
    #[doc(hidden)]
    const OMEGA: usize;
    #[doc(hidden)]
    const CTILDE_LEN: usize;

    #[doc(hidden)]
    const BETA: i32 = Self::TAU as i32 * Self::ETA;
    #[doc(hidden)]
    const GAMMA1: i32 = 1 << Self::GAMMA1_BITS;
    #[doc(hidden)]
    const ETA_PACKED: usize = if Self::ETA == 2 { 96 } else { 128 };
    #[doc(hidden)]
    const Z_PACKED: usize = 32 * (Self::GAMMA1_BITS as usize + 1);
    #[doc(hidden)]
    const W1_PACKED: usize = if Self::GAMMA2 == (Q - 1) / 88 {
        192
    } else {
        128
    };

    /// `pk`, FIPS 204's public key encoding.
    #[doc(hidden)]
    type PublicKey: Array;
    /// `sk`, FIPS 204's expanded private key encoding.
    #[doc(hidden)]
    type SecretKey: Array;
    /// `sigma`, FIPS 204's signature encoding.
    #[doc(hidden)]
    type Signature: Array;

    // The algorithms at this parameter set. As methods of each set's impl,
    // they compile in rind, not in each generic caller, so `admin/ct-vartime`
    // sees them, and the MXCSR mitigation they hold, from what rind exports.
    // They trust their buffers' lengths, so each takes an `Internal`, which
    // only rind can make.
    #[doc(hidden)]
    fn keygen(
        _: Internal,
        seed: &[u8; SEED_LEN],
        pk: &mut [u8],
        sk: &mut [u8],
        expanded: &mut Polys,
    );
    #[doc(hidden)]
    fn public_key_from_secret(_: Internal, sk: &[u8], pk: &mut [u8], expanded: &mut Polys) -> bool;
    #[doc(hidden)]
    fn sign(
        _: Internal,
        sk: &[u8],
        expanded: &Polys,
        mu: &[u8; MU_LEN],
        rnd: &[u8; RND_LEN],
    ) -> Result<Self::Signature, Error>;
    #[doc(hidden)]
    fn verify(
        _: Internal,
        key: &VerifyingKey,
        pk: &[u8],
        mu: &[u8; MU_LEN],
        signature: &[u8],
    ) -> Result<(), Error>;
}

/// Proof that a call to a [`Params`] method comes from rind: no other crate
/// can make one, though a generic caller can name the methods.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Internal(());

macro_rules! params {
    ($(
        $set:ident: K = $k:literal, L = $l:literal, ETA = $eta:literal, TAU = $tau:literal,
        GAMMA1 = 2^$gamma1:literal, GAMMA2 = (Q - 1) / $gamma2:literal, OMEGA = $omega:literal,
        LAMBDA = $lambda:literal, pk = $pk:literal, sk = $sk:literal, sig = $sig:literal;
    )*) => {$(
        impl Params for $set {
            const K: usize = $k;
            const L: usize = $l;
            const ETA: i32 = $eta;
            const TAU: usize = $tau;
            const GAMMA1_BITS: u32 = $gamma1;
            const GAMMA2: i32 = (Q - 1) / $gamma2;
            const OMEGA: usize = $omega;
            const CTILDE_LEN: usize = $lambda / 4;
            type PublicKey = [u8; $pk];
            type SecretKey = [u8; $sk];
            type Signature = [u8; $sig];

            fn keygen(
                _: Internal,
                seed: &[u8; SEED_LEN],
                pk: &mut [u8],
                sk: &mut [u8],
                expanded: &mut Polys,
            ) {
                keygen::<Self>(seed, pk, sk, expanded.polys_mut())
            }

            fn public_key_from_secret(
                _: Internal,
                sk: &[u8],
                pk: &mut [u8],
                expanded: &mut Polys,
            ) -> bool {
                public_key_from_secret::<Self>(sk, pk, expanded.polys_mut())
            }

            fn sign(
                _: Internal,
                sk: &[u8],
                expanded: &Polys,
                mu: &[u8; MU_LEN],
                rnd: &[u8; RND_LEN],
            ) -> Result<Self::Signature, Error> {
                sign_internal::<Self>(sk, expanded.polys(), mu, rnd)
            }

            fn verify(
                _: Internal,
                key: &VerifyingKey,
                pk: &[u8],
                mu: &[u8; MU_LEN],
                signature: &[u8],
            ) -> Result<(), Error> {
                verify_internal::<Self>(pk, &key.expanded, mu, signature)
            }
        }

        // FIPS 204's table 2, from table 1.
        const _: () = {
            assert!($pk == public_key_len::<$set>());
            assert!($sk == secret_key_len::<$set>());
            assert!($sig == signature_len::<$set>());
        };
    )*};
}

params! {
    MlDsa44: K = 4, L = 4, ETA = 2, TAU = 39, GAMMA1 = 2^17, GAMMA2 = (Q - 1) / 88,
        OMEGA = 80, LAMBDA = 128, pk = 1312, sk = 2560, sig = 2420;
    MlDsa65: K = 6, L = 5, ETA = 4, TAU = 49, GAMMA1 = 2^19, GAMMA2 = (Q - 1) / 32,
        OMEGA = 55, LAMBDA = 192, pk = 1952, sk = 4032, sig = 3309;
    MlDsa87: K = 8, L = 7, ETA = 2, TAU = 60, GAMMA1 = 2^19, GAMMA2 = (Q - 1) / 32,
        OMEGA = 75, LAMBDA = 256, pk = 2592, sk = 4896, sig = 4627;
}

/// The length of a parameter set's public key encoding, which [`verify`]
/// requires.
pub(crate) const fn public_key_len<P: Params>() -> usize {
    const { SEED_LEN + P::K * T1_PACKED }
}

/// The length of a parameter set's expanded private key encoding.
pub(crate) const fn secret_key_len<P: Params>() -> usize {
    const { 2 * SEED_LEN + TR_LEN + (P::K + P::L) * P::ETA_PACKED + P::K * T0_PACKED }
}

const fn signature_len<P: Params>() -> usize {
    const { P::CTILDE_LEN + P::L * P::Z_PACKED + P::OMEGA + P::K }
}

/// A key pair: the encodings FIPS 204 defines, the seed it was generated
/// from, if known, and the expansion every signature reads, which loading
/// computes once.
///
/// It wipes its whole value on drop, its expansion included.
pub(crate) struct KeyPair<P: Params> {
    seed: Option<[u8; SEED_LEN]>,
    secret_key: P::SecretKey,
    /// `A`, then `s1`, `s2`, and `t0`, all in the NTT domain. The drop
    /// frees it before wiping the whole value, and `ManuallyDrop` keeps
    /// drop glue from running after, so the wipe is the last write.
    expanded: ManuallyDrop<Polys>,
}

/// The polynomials a key pair's expansion holds: `A`, then `s1`, `s2`, and
/// `t0`.
const fn secret_expansion_len<P: Params>() -> usize {
    const { P::K * P::L + P::L + 2 * P::K }
}

/// The polynomials a public key's expansion holds: `A`, then `t1 * 2^d`.
const fn public_expansion_len<P: Params>() -> usize {
    const { P::K * P::L + P::K }
}

/// A public key of parameter set `P`: FIPS 204's encoding, and what its
/// verifications keep, its hash `tr` and, from its second on, its
/// expansion.
pub(crate) struct PublicKey<P: Params> {
    bytes: P::PublicKey,
    key: VerifyingKey,
}

impl<P: Params> PublicKey<P> {
    /// The key encoded as `bytes`, whose hash is `tr`.
    fn with_tr(bytes: P::PublicKey, tr: [u8; TR_LEN]) -> Self {
        Self {
            bytes,
            key: VerifyingKey::new(tr),
        }
    }

    /// Takes `bytes`, which must be `P`'s length, hashing them into `tr`.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let mut encoding = P::PublicKey::zeroed();
        if bytes.len() != encoding.as_ref().len() {
            return Err(KeyFormatError::WrongLength.into());
        }
        encoding.as_mut().copy_from_slice(bytes);
        Ok(Self::with_tr(encoding, tr(bytes)))
    }

    /// Verifies `signature` over `message` and `context`.
    pub(crate) fn verify(
        &self,
        context: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Error> {
        self.key
            .verify::<P>(self.bytes.as_ref(), context, message, signature)
    }

    /// Frees the expansion its verifications kept, so that wiping its value
    /// forgets none.
    pub(crate) fn free_expansion(&mut self) {
        self.key.expanded = low::ReuseCache::new();
    }
}

impl<P: Params> Clone for PublicKey<P> {
    /// A copy of the encoding, which keeps an expansion of its own.
    fn clone(&self) -> Self {
        Self::with_tr(self.bytes.clone(), self.key.tr)
    }
}

impl<P: Params> AsRef<[u8]> for PublicKey<P> {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

// Bytes, and a kept expansion that all-zero bytes leave unbuilt.
impl<P: Params> low::Zeroable for PublicKey<P> {}

impl<P: Params> KeyPair<P> {
    /// Generates a key pair from the system random source, and its public
    /// key.
    pub(crate) fn generate() -> Result<(Self, PublicKey<P>), Error> {
        let _entry = Entry::new_secret();
        let mut seed = [0u8; SEED_LEN];
        SystemRandom.fill(&mut seed)?;
        Ok(Self::from_seed(&seed))
    }

    /// FIPS 204's `ML-DSA.KeyGen_internal`: the key pair seed `xi` expands
    /// to, and its public key.
    pub(crate) fn from_seed(seed: &[u8; SEED_LEN]) -> (Self, PublicKey<P>) {
        let _entry = Entry::new_secret();
        let seed = low::ct::into_secret(*seed);
        let mut key = Self {
            seed: Some(seed),
            secret_key: P::SecretKey::zeroed(),
            expanded: ManuallyDrop::new(Polys::new(secret_expansion_len::<P>())),
        };
        let mut public_key = P::PublicKey::zeroed();
        P::keygen(
            Internal(()),
            &seed,
            public_key.as_mut(),
            key.secret_key.as_mut(),
            &mut key.expanded,
        );
        let tr = low::ct::into_public(*key.tr());
        (key, PublicKey::with_tr(public_key, tr))
    }

    /// Loads the expanded private key `sk`, checking it as mldsa-native's
    /// `mld_sign_pk_from_sk` does: its `s1` and `s2` must be in range, and its
    /// `t0` and `tr` must be those its other parts compute. Returns its
    /// public key too.
    pub(crate) fn from_secret_key(sk: &[u8]) -> Result<(Self, PublicKey<P>), Error> {
        let _entry = Entry::new_secret();
        if sk.len() != secret_key_len::<P>() {
            return Err(KeyFormatError::WrongLength.into());
        }
        let mut key = Self {
            seed: None,
            secret_key: P::SecretKey::zeroed(),
            expanded: ManuallyDrop::new(Polys::new(secret_expansion_len::<P>())),
        };
        key.secret_key.as_mut().copy_from_slice(sk);
        low::ct::secret_slice(key.secret_key.as_mut());
        // `rho`, which starts the key, is public.
        low::ct::public_slice(key.secret_key.as_mut().split_at_mut(SEED_LEN).0);
        let mut public_key = P::PublicKey::zeroed();
        match P::public_key_from_secret(
            Internal(()),
            key.secret_key.as_ref(),
            public_key.as_mut(),
            &mut key.expanded,
        ) {
            true => {
                let tr = low::ct::into_public(*key.tr());
                Ok((key, PublicKey::with_tr(public_key, tr)))
            }
            false => Err(KeyFormatError::MlDsaSecretKey.into()),
        }
    }

    /// The seed this key pair was generated from, unless it was loaded from
    /// its expanded form.
    pub(crate) fn seed(&self) -> Option<&[u8; SEED_LEN]> {
        self.seed.as_ref()
    }

    /// FIPS 204's expanded private key encoding.
    pub(crate) fn secret_key(&self) -> &P::SecretKey {
        &self.secret_key
    }

    /// `tr`, the public key's hash, which the expanded private key stores.
    pub(crate) fn tr(&self) -> &[u8; TR_LEN] {
        tr_of::<P>(self.secret_key.as_ref())
    }

    /// Signs `message` under context `context` with fresh randomness: FIPS
    /// 204's hedged `ML-DSA.Sign`.
    pub(crate) fn sign(&self, context: &[u8], message: &[u8]) -> Result<P::Signature, Error> {
        let _entry = Entry::new_secret();
        let mu = self.mu(context, message)?;
        let mut rnd = [0u8; RND_LEN];
        SystemRandom.fill(&mut rnd)?;
        low::ct::secret_slice(&mut rnd);
        P::sign(
            Internal(()),
            self.secret_key.as_ref(),
            &self.expanded,
            &mu,
            &rnd,
        )
    }

    /// `mu`, the message representative this key signs for `message` under
    /// `context`.
    pub(crate) fn mu(&self, context: &[u8], message: &[u8]) -> Result<[u8; MU_LEN], Error> {
        mu(self.tr(), context, message)
    }

    /// FIPS 204's `ML-DSA.Sign_internal`, for tests and the FIPS module's
    /// self-test to fix `rnd` and `mu`.
    #[cfg(any(test, rind_fips))]
    pub(crate) fn sign_internal(
        &self,
        mu: &[u8; MU_LEN],
        rnd: &[u8; RND_LEN],
    ) -> Result<P::Signature, Error> {
        let _entry = Entry::new_secret();
        P::sign(
            Internal(()),
            self.secret_key.as_ref(),
            &self.expanded,
            mu,
            rnd,
        )
    }
}

impl<P: Params> Drop for KeyPair<P> {
    fn drop(&mut self) {
        // Free the expansion first: wiping the value forgets where it is.
        self.expanded.free();
        low::zeroise_value(self);
    }
}

impl<P: Params> low::Zeroable for KeyPair<P> {}

/// `tr`, the hash of public key `pk` that `mu` binds in.
pub(crate) fn tr(pk: &[u8]) -> [u8; TR_LEN] {
    let _entry = Entry::new_public();
    let mut tr = [0u8; TR_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(&mut tr);
    tr
}

/// The `tr` stored in expanded private key `sk`.
fn tr_of<P: Params>(sk: &[u8]) -> &[u8; TR_LEN] {
    sk.get(2 * SEED_LEN..)
        .and_then(<[u8]>::first_chunk)
        .expect("an expanded private key holds tr after rho and K")
}

/// `mu = H(tr || 0 || len(context) || context || message)`, pure ML-DSA's
/// message representative. A context is at most 255 bytes.
pub(crate) fn mu(tr: &[u8; TR_LEN], context: &[u8], message: &[u8]) -> Result<[u8; MU_LEN], Error> {
    let context_len = u8::try_from(context.len()).map_err(|_| Error::WrongLength)?;
    let mut mu = [0u8; MU_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(tr);
    h.absorb(&[0, context_len]);
    h.absorb(context);
    h.absorb(message);
    Shake256::new(&h).read(&mut mu);
    Ok(mu)
}

/// `mu = H(tr || M')` for the internal interface's message `M'`, which ACVP
/// tests as it is.
#[cfg(any(test, rind_fips))]
pub(crate) fn mu_internal(tr: &[u8; TR_LEN], message: &[u8]) -> [u8; MU_LEN] {
    let mut mu = [0u8; MU_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(tr);
    h.absorb(message);
    Shake256::new(&h).read(&mut mu);
    mu
}

/// A public key's hash `tr`, and its expansion, `A`, then `t1 * 2^d`, in
/// the NTT domain, which its second verification keeps for later ones, so a
/// key used once never holds it. The key's encoding is its owner's, passed
/// to each verification.
#[doc(hidden)]
pub struct VerifyingKey {
    tr: [u8; TR_LEN],
    // Unwiped, as the NIST curves' public caches are: it derives from the
    // public key alone. `None` until built, so all-zero bytes are a key
    // that keeps none.
    expanded: low::ReuseCache<Option<Box<[Poly]>>>,
}

impl VerifyingKey {
    /// The key whose encoding hashes to `tr`, not yet expanded.
    pub(crate) fn new(tr: [u8; TR_LEN]) -> Self {
        Self {
            tr,
            expanded: low::ReuseCache::new(),
        }
    }

    /// Verifies `signature` over `message` and `context` under this key,
    /// whose encoding is `pk`.
    pub(crate) fn verify<P: Params>(
        &self,
        pk: &[u8],
        context: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        let mu = mu(&self.tr, context, message).map_err(|_| Error::BadSignature)?;
        P::verify(Internal(()), self, pk, &mu, signature)
    }

    /// FIPS 204's `ML-DSA.Verify_internal`, which ACVP tests: verifies
    /// `signature` over `mu` under this key, whose encoding is `pk`.
    #[cfg(any(test, rind_fips))]
    pub(crate) fn verify_mu<P: Params>(
        &self,
        pk: &[u8],
        mu: &[u8; MU_LEN],
        signature: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        P::verify(Internal(()), self, pk, mu, signature)
    }
}

/// Polynomials on the heap, wiped before they are freed, as heap scratch
/// derived from a private key must be. All-zero bytes are none, so a key
/// holding them can wipe its whole value.
#[doc(hidden)]
pub struct Polys(Option<Box<[Poly]>>);

impl Polys {
    fn new(polys: usize) -> Self {
        Self(Some(alloc::vec![Poly::ZERO; polys].into_boxed_slice()))
    }

    /// The polynomials, none once freed.
    fn polys(&self) -> &[Poly] {
        self.0.as_deref().unwrap_or_default()
    }

    /// The polynomials, mutably.
    fn polys_mut(&mut self) -> &mut [Poly] {
        self.0.as_deref_mut().unwrap_or_default()
    }

    /// Wipes and frees the polynomials, leaving none.
    fn free(&mut self) {
        if let Some(mut polys) = self.0.take() {
            low::zeroise(&mut polys);
        }
    }
}

impl Drop for Polys {
    /// Wipes in place and lets the `Box`'s drop glue free, which only reads
    /// `self`: writing `None` back could put a non-zero word over a value
    /// its owner has already wiped.
    fn drop(&mut self) {
        if let Some(polys) = self.0.as_deref_mut() {
            low::zeroise(polys);
        }
    }
}

/// FIPS 204's `ML-DSA.KeyGen_internal`, writing `pk` and `sk`, and the key
/// pair's expansion into `expanded`.
#[inline(never)]
fn keygen<P: Params>(seed: &[u8; SEED_LEN], pk: &mut [u8], sk: &mut [u8], expanded: &mut [Poly]) {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let mut seeds = [0u8; 2 * SEED_LEN + 64];
    let mut h = Shake256Sponge::new();
    h.absorb(seed);
    h.absorb(&[P::K as u8, P::L as u8]);
    Shake256::new(&h).read(&mut seeds);
    let (rho, rest) = seeds
        .split_first_chunk_mut::<SEED_LEN>()
        .expect("seeds holds rho, rho' and K");
    low::ct::public_slice(rho);
    let rho = &*rho;
    let (rho_prime, key) = rest
        .split_first_chunk::<64>()
        .expect("seeds holds rho, rho' and K");

    let (a, rest) = expanded.split_at_mut(const { P::K * P::L });
    let (s, t0) = rest.split_at_mut(const { P::L + P::K });
    expand_s::<P>(rho_prime, s);
    let (s1, s2) = s.split_at_mut(P::L);

    let SecretKeyParts {
        rho: sk_rho,
        key: sk_key,
        tr: sk_tr,
        s: sk_s,
        t0: sk_t0,
    } = SecretKeyParts::new_mut::<P>(sk);
    for (s, packed) in s1
        .iter()
        .chain(s2.iter())
        .zip(sk_s.chunks_exact_mut(P::ETA_PACKED))
    {
        pack_eta::<P>(packed, s);
    }
    ntt_all(s1);

    let (pk_rho, pk_t1) = pk.split_at_mut(SEED_LEN);
    pk_rho.copy_from_slice(rho);
    expand_a::<P>(rho, a);
    compute_t::<P>(a, s1, s2, pk_t1, t0, sk_t0);
    low::ct::public_slice(pk);

    sk_rho.copy_from_slice(rho);
    sk_key.copy_from_slice(key);
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(sk_tr);
    ntt_all(s2);
    ntt_all(t0);
}

/// Moves each of `polys` into the NTT domain.
fn ntt_all(polys: &mut [Poly]) {
    for poly in polys {
        low::mldsa_ntt(&mut poly.0);
    }
}

/// The parts of an expanded private key of [`secret_key_len`] bytes.
struct SecretKeyParts<R, T> {
    rho: R,
    key: T,
    tr: T,
    /// `s1 || s2`, packed.
    s: T,
    /// `t0`, packed.
    t0: T,
}

impl<'a> SecretKeyParts<&'a [u8; SEED_LEN], &'a [u8]> {
    fn new<P: Params>(sk: &'a [u8]) -> Self {
        let (rho, rest) = sk
            .split_first_chunk::<SEED_LEN>()
            .expect("an expanded private key starts with rho");
        let (key, rest) = rest.split_at(SEED_LEN);
        let (tr, rest) = rest.split_at(TR_LEN);
        let (s, t0) = rest.split_at(const { (P::L + P::K) * P::ETA_PACKED });
        Self {
            rho,
            key,
            tr,
            s,
            t0,
        }
    }
}

impl<'a> SecretKeyParts<&'a mut [u8], &'a mut [u8]> {
    fn new_mut<P: Params>(sk: &'a mut [u8]) -> Self {
        let (rho, rest) = sk.split_at_mut(SEED_LEN);
        let (key, rest) = rest.split_at_mut(SEED_LEN);
        let (tr, rest) = rest.split_at_mut(TR_LEN);
        let (s, t0) = rest.split_at_mut(const { (P::L + P::K) * P::ETA_PACKED });
        Self {
            rho,
            key,
            tr,
            s,
            t0,
        }
    }
}

/// `t = A * s1 + s2`, split into `t1`, packed into `t1_packed`, and `t0`,
/// written to `t0` and packed into `t0_packed`, for `s1` in the NTT domain.
fn compute_t<P: Params>(
    a: &[Poly],
    s1_hat: &[Poly],
    s2: &[Poly],
    t1_packed: &mut [u8],
    t0: &mut [Poly],
    t0_packed: &mut [u8],
) {
    // Slices `a` by index, since zipping `chunks_exact` divides.
    for (i, (((s2, t), t1_packed), t0_packed)) in s2
        .iter()
        .zip(t0)
        .zip(t1_packed.as_chunks_mut::<T1_PACKED>().0)
        .zip(t0_packed.as_chunks_mut::<T0_PACKED>().0)
        .enumerate()
    {
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "i < K, and a holds K * L polynomials, so (i + 1) * L <= K * L"
        )]
        let row = &a[i * P::L..(i + 1) * P::L];
        low::mldsa_pointwise_acc(&mut t.0, row, s1_hat);
        low::mldsa_intt(&mut t.0);
        add(t, s2);
        low::mldsa_reduce(&mut t.0);
        low::mldsa_caddq(&mut t.0);

        // Power2Round: t = t1 * 2^d + t0, with -2^(d-1) < t0 <= 2^(d-1).
        let mut t1 = Poly::ZERO;
        for (t, t1) in t.0.iter_mut().zip(t1.0.iter_mut()) {
            *t1 = t.wrapping_add((1 << (D - 1)) - 1) >> D;
            *t = t.wrapping_sub(*t1 << D);
        }
        pack_t1(t1_packed, &t1);
        pack_t0(t0_packed, t);
    }
}

/// mldsa-native's `mld_sign_pk_from_sk`: writes the public key expanded
/// private key `sk` computes into `pk`, and the key pair's expansion into
/// `expanded`, returning whether `sk` is consistent. Its time does not
/// depend on `sk` but for its `rho`, which the caller marks public.
#[inline(never)]
fn public_key_from_secret<P: Params>(sk: &[u8], pk: &mut [u8], expanded: &mut [Poly]) -> bool {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let SecretKeyParts {
        rho,
        tr: sk_tr,
        s: sk_s,
        t0: sk_t0,
        ..
    } = SecretKeyParts::new::<P>(sk);

    let (a, rest) = expanded.split_at_mut(const { P::K * P::L });
    let (s1, rest) = rest.split_at_mut(P::L);
    let (s2, t0) = rest.split_at_mut(P::K);
    let mut out_of_range = 0;
    for (s, packed) in s1
        .iter_mut()
        .chain(s2.iter_mut())
        .zip(sk_s.chunks_exact(P::ETA_PACKED))
    {
        unpack_eta::<P>(s, packed);
        out_of_range |= low::mldsa_chknorm(&s.0, const { P::ETA + 1 } as u64);
    }
    ntt_all(s1);

    // A consistent `sk` holds the `t0` this recomputes, so the expansion
    // keeps the recomputed one.
    let (pk_rho, pk_t1) = pk.split_at_mut(SEED_LEN);
    pk_rho.copy_from_slice(rho);
    expand_a::<P>(rho, a);
    let mut t0_packed = alloc::vec![0u8; const { P::K * T0_PACKED }];
    compute_t::<P>(a, s1, s2, pk_t1, t0, &mut t0_packed);
    let t0_matches = low::ct_equal(&t0_packed, sk_t0);
    low::zeroise(&mut t0_packed);

    let mut tr = [0u8; TR_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(&mut tr);
    let tr_matches = low::ct_equal(&tr, sk_tr);
    low::ct::public_slice(pk);
    ntt_all(s2);
    ntt_all(t0);

    // `&`, not `&&`, which would branch on each before declassifying.
    low::ct::into_public((out_of_range == 0) & t0_matches & tr_matches)
}

/// FIPS 204's `ML-DSA.Sign_internal`: signs `mu` with expanded private key
/// `sk`, whose expansion is `expanded`, and randomness `rnd`.
#[inline(never)]
fn sign_internal<P: Params>(
    sk: &[u8],
    expanded: &[Poly],
    mu: &[u8; MU_LEN],
    rnd: &[u8; RND_LEN],
) -> Result<P::Signature, Error> {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let key = SecretKeyParts::new::<P>(sk).key;
    let (k, l) = (P::K, P::L);
    let (a, rest) = expanded.split_at(const { P::K * P::L });
    let (s1, rest) = rest.split_at(l);
    let (s2, t0) = rest.split_at(k);

    let mut scratch = Polys::new(const { 2 * P::L + 2 * P::K });
    let (y, rest) = scratch.polys_mut().split_at_mut(l);
    let (y_hat, rest) = rest.split_at_mut(l);
    let (w0, w1) = rest.split_at_mut(k);

    let mut rho_prime = [0u8; 64];
    let mut h = Shake256Sponge::new();
    h.absorb(key);
    h.absorb(rnd);
    h.absorb(mu);
    Shake256::new(&h).read(&mut rho_prime);

    let mut signature = P::Signature::zeroed();
    let mut w1_packed = [0u8; 8 * 192];
    let (w1_packed, _) = w1_packed.split_at_mut(const { P::K * P::W1_PACKED });
    let mut c_tilde = [0u8; 64];
    let (c_tilde, _) = c_tilde.split_at_mut(P::CTILDE_LEN);
    let (mut c, mut tmp) = (Poly::ZERO, Poly::ZERO);

    let mut accepted = false;
    'attempts: for kappa in (0..=const { MAX_KAPPA - P::L }).step_by(l) {
        expand_mask::<P>(&rho_prime, kappa as u16, y);
        y_hat.copy_from_slice(y);
        for y in y_hat.iter_mut() {
            low::mldsa_ntt(&mut y.0);
        }

        // w = A * y, split into high bits w1 and low bits w0. This slices by
        // index, as verification does, since zipping `chunks_exact` divides.
        for (i, (w0, w1)) in w0.iter_mut().zip(w1.iter_mut()).enumerate() {
            #[expect(
                clippy::arithmetic_side_effects,
                clippy::indexing_slicing,
                reason = "i < K, and a holds K * L polynomials, so (i + 1) * L <= K * L"
            )]
            let row = &a[i * l..(i + 1) * l];
            low::mldsa_pointwise_acc(&mut w0.0, row, y_hat);
            low::mldsa_intt(&mut w0.0);
            low::mldsa_caddq(&mut w0.0);
            decompose::<P>(w1, w0);
        }
        for (i, w1) in w1.iter().enumerate() {
            #[expect(
                clippy::arithmetic_side_effects,
                clippy::indexing_slicing,
                reason = "i < K, and w1_packed is K * W1_PACKED bytes"
            )]
            let packed = &mut w1_packed[i * P::W1_PACKED..(i + 1) * P::W1_PACKED];
            pack_w1::<P>(packed, w1);
        }

        let mut h = Shake256Sponge::new();
        h.absorb(mu);
        h.absorb(w1_packed);
        Shake256::new(&h).read(c_tilde);
        low::ct::public_slice(c_tilde);
        sample_in_ball::<P>(&mut c, c_tilde);
        low::mldsa_ntt(&mut c.0);

        // z = y + c * s1, checked first, as FIPS 204 and mldsa-native order
        // it: the zero-knowledge argument (Kiltz, Lyubashevsky, and Schaffner
        // 2017, Lemma 4.3) lets the later checks reveal their results once z
        // is accepted, but no proof covers revealing them for an attempt
        // whose z is rejected.
        let (_, z_packed) = signature.as_mut().split_at_mut(P::CTILDE_LEN);
        for (i, (s1, y)) in s1.iter().zip(y.iter()).enumerate() {
            #[expect(
                clippy::arithmetic_side_effects,
                clippy::indexing_slicing,
                reason = "i < L, and z_packed holds L * Z_PACKED bytes before the hints"
            )]
            let packed = &mut z_packed[i * P::Z_PACKED..(i + 1) * P::Z_PACKED];
            low::mldsa_pointwise(&mut tmp.0, &c.0, &s1.0);
            low::mldsa_intt(&mut tmp.0);
            add(&mut tmp, y);
            low::mldsa_reduce(&mut tmp.0);
            if rejected(low::mldsa_chknorm(
                &tmp.0,
                const { P::GAMMA1 - P::BETA } as u64,
            )) {
                continue 'attempts;
            }
            pack_z::<P>(packed, &tmp);
        }

        // r0 = w0 - c * s2, then w0 - c * s2 + c * t0 for the hints.
        for ((s2, t0), w0) in s2.iter().zip(t0.iter()).zip(w0.iter_mut()) {
            low::mldsa_pointwise(&mut tmp.0, &c.0, &s2.0);
            low::mldsa_intt(&mut tmp.0);
            sub(w0, &tmp);
            low::mldsa_reduce(&mut w0.0);
            if rejected(low::mldsa_chknorm(
                &w0.0,
                const { P::GAMMA2 - P::BETA } as u64,
            )) {
                continue 'attempts;
            }

            low::mldsa_pointwise(&mut tmp.0, &c.0, &t0.0);
            low::mldsa_intt(&mut tmp.0);
            low::mldsa_reduce(&mut tmp.0);
            if rejected(low::mldsa_chknorm(&tmp.0, P::GAMMA2 as u64)) {
                continue 'attempts;
            }
            add(w0, &tmp);
        }

        low::ct::public_slice(w0);
        low::ct::public_slice(w1);
        if !pack_hints::<P>(signature.as_mut(), w0, w1) {
            continue 'attempts;
        }

        let (sig_c_tilde, _) = signature.as_mut().split_at_mut(P::CTILDE_LEN);
        sig_c_tilde.copy_from_slice(c_tilde);
        low::ct::public_slice(signature.as_mut());
        accepted = true;
        break;
    }

    // FIPS 204 expects about five attempts at most; this many fail with
    // negligible probability.
    match accepted {
        true => Ok(signature),
        false => Err(Error::Fault),
    }
}

/// Declassifies a rejection test, as FIPS 204's security argument allows.
fn rejected(check: u64) -> bool {
    low::ct::into_public(check) != 0
}

/// The most polynomials in a vector of length `L`, ML-DSA-87's.
const MAX_L: usize = 7;

/// FIPS 204's `ML-DSA.Verify_internal`: verifies `signature` over `mu` under
/// public key `pk`, whose expansion `expanded` keeps once built.
///
/// A signature refused by its length, its hints' encoding, or its `z`'s
/// norm is refused before it counts as a use of the key's expansion.
#[inline(never)]
fn verify_internal<P: Params>(
    pk: &[u8],
    expanded: &low::ReuseCache<Option<Box<[Poly]>>>,
    mu: &[u8; MU_LEN],
    signature: &[u8],
) -> Result<(), Error> {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    if pk.len() != public_key_len::<P>() || signature.len() != signature_len::<P>() {
        return Err(Error::BadSignature);
    }
    let (k, l) = (P::K, P::L);
    let (rho, t1_bytes) = pk
        .split_first_chunk::<SEED_LEN>()
        .ok_or(Error::BadSignature)?;
    let (c_tilde, rest) = signature.split_at(P::CTILDE_LEN);
    let (z_packed, hints) = rest.split_at(const { P::L * P::Z_PACKED });

    let mut z = [Poly::ZERO; MAX_L];
    let (z, _) = z.split_at_mut(P::L);
    // Verification slices by index: zipping `chunks_exact` with a run-time
    // size divides to count the chunks, which `admin/ct-vartime` refuses
    // wherever the compiler leaves `Zip::new` outlined.
    for (i, z) in z.iter_mut().enumerate() {
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "i < L, and z_packed is L * Z_PACKED bytes"
        )]
        let packed = &z_packed[i * P::Z_PACKED..(i + 1) * P::Z_PACKED];
        unpack_z::<P>(z, packed);
        if low::mldsa_chknorm(&z.0, const { P::GAMMA1 - P::BETA } as u64) != 0 {
            return Err(Error::BadSignature);
        }
        low::mldsa_ntt(&mut z.0);
    }
    if !hints_valid::<P>(hints) {
        return Err(Error::BadSignature);
    }

    // A use that keeps nothing expands only `A`, and transforms `t1` a row
    // at a time, as an unkept `t1 * 2^d` would only cost memory traffic.
    let kept = expanded
        .get_or_build(|| Some(expand_public::<P>(pk)))
        .and_then(Option::as_deref);
    // Bound on every path, empty when kept, so its drop needs no flag: an
    // aarch64 build tested a deferred one's unset capacity before its flag,
    // a branch valgrind flags.
    let unkept = match kept {
        Some(_) => Vec::new(),
        None => {
            let mut a = alloc::vec![Poly::ZERO; const { P::K * P::L }];
            expand_a::<P>(rho, &mut a);
            a
        }
    };
    let (a, kept_t1) = match kept {
        Some(expanded) => {
            let (a, t1_hat) = expanded.split_at(const { P::K * P::L });
            (a, Some(t1_hat))
        }
        None => (&unkept[..], None),
    };
    let t1_packed = t1_bytes.as_chunks::<T1_PACKED>().0;
    let mut c = Poly::ZERO;
    sample_in_ball::<P>(&mut c, c_tilde);
    low::mldsa_ntt(&mut c.0);

    // w1' = UseHint(h, A * z - c * t1 * 2^d)
    let mut w1_packed = [0u8; 8 * 192];
    let (w1_packed, _) = w1_packed.split_at_mut(const { P::K * P::W1_PACKED });
    let (mut w1, mut ct1, mut h, mut t1) = (Poly::ZERO, Poly::ZERO, Poly::ZERO, Poly::ZERO);
    for i in 0..k {
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "i < K, and a holds K * L polynomials and w1_packed K * W1_PACKED bytes"
        )]
        let (row, packed) = (
            &a[i * l..(i + 1) * l],
            &mut w1_packed[i * P::W1_PACKED..(i + 1) * P::W1_PACKED],
        );
        low::mldsa_pointwise_acc(&mut w1.0, row, z);
        #[expect(
            clippy::indexing_slicing,
            reason = "i < K, and kept_t1 holds K polynomials and t1_packed K encodings"
        )]
        let t1_hat = match kept_t1 {
            Some(kept) => &kept[i],
            None => {
                t1_hat(&mut t1, &t1_packed[i]);
                &t1
            }
        };
        low::mldsa_pointwise(&mut ct1.0, &t1_hat.0, &c.0);
        sub(&mut w1, &ct1);
        low::mldsa_reduce(&mut w1.0);
        low::mldsa_intt(&mut w1.0);
        low::mldsa_caddq(&mut w1.0);
        unpack_hints::<P>(&mut h, hints, i);
        use_hint::<P>(&mut w1, &h);
        pack_w1::<P>(packed, &w1);
    }

    let mut c_tilde_prime = [0u8; 64];
    let (c_tilde_prime, _) = c_tilde_prime.split_at_mut(P::CTILDE_LEN);
    let mut h = Shake256Sponge::new();
    h.absorb(mu);
    h.absorb(w1_packed);
    Shake256::new(&h).read(c_tilde_prime);
    match low::ct_equal(c_tilde, c_tilde_prime) {
        true => Ok(()),
        false => Err(Error::BadSignature),
    }
}

/// A public key's expansion from its encoding `pk`: `A`, then `t1 * 2^d`,
/// in the NTT domain.
fn expand_public<P: Params>(pk: &[u8]) -> Box<[Poly]> {
    let mut expanded = alloc::vec![Poly::ZERO; public_expansion_len::<P>()].into_boxed_slice();
    let (a, t1) = expanded.split_at_mut(const { P::K * P::L });
    let (rho, t1_bytes) = pk
        .split_first_chunk::<SEED_LEN>()
        .expect("verify_internal checked pk is public_key_len bytes");
    expand_a::<P>(rho, a);
    for (t1, packed) in t1.iter_mut().zip(t1_bytes.as_chunks::<T1_PACKED>().0) {
        t1_hat(t1, packed);
    }
    expanded
}

/// `t1 * 2^d` in the NTT domain, from `t1`'s packed encoding.
fn t1_hat(t1: &mut Poly, packed: &[u8; T1_PACKED]) {
    unpack_t1(t1, packed);
    for t in t1.0.iter_mut() {
        *t <<= D;
    }
    low::mldsa_ntt(&mut t1.0);
}

fn add(a: &mut Poly, b: &Poly) {
    for (a, b) in a.0.iter_mut().zip(b.0.iter()) {
        *a = a.wrapping_add(*b);
    }
}

fn sub(a: &mut Poly, b: &Poly) {
    for (a, b) in a.0.iter_mut().zip(b.0.iter()) {
        *a = a.wrapping_sub(*b);
    }
}

fn decompose<P: Params>(a1: &mut Poly, a0: &mut Poly) {
    match P::GAMMA2 == (Q - 1) / 88 {
        true => low::mldsa_decompose_88(&mut a1.0, &mut a0.0),
        false => low::mldsa_decompose_32(&mut a1.0, &mut a0.0),
    }
}

fn use_hint<P: Params>(a: &mut Poly, h: &Poly) {
    match P::GAMMA2 == (Q - 1) / 88 {
        true => low::mldsa_poly_use_hint_88(&mut a.0, &h.0),
        false => low::mldsa_poly_use_hint_32(&mut a.0, &h.0),
    }
}

/// Packs the hints that move `w1` to the high bits of `w0 + w1 * 2 * gamma2`,
/// returning false if there are more than `omega`. Its inputs are public.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "n < omega <= 80 at each increment, as indices holds omega"
)]
fn pack_hints<P: Params>(signature: &mut [u8], w0: &[Poly], w1: &[Poly]) -> bool {
    let (_, hints) = signature.split_at_mut(const { signature_len::<P>() - P::OMEGA - P::K });
    hints.fill(0);
    let (indices, counts) = hints.split_at_mut(P::OMEGA);
    let minus_gamma2 = const { -P::GAMMA2 };
    let mut n = 0;
    for ((w0, w1), count) in w0.iter().zip(w1.iter()).zip(counts) {
        for (j, (a0, a1)) in w0.0.iter().zip(w1.0.iter()).enumerate() {
            let hint = *a0 > P::GAMMA2 || *a0 < minus_gamma2 || (*a0 == minus_gamma2 && *a1 != 0);
            if hint {
                // None once there are omega.
                let Some(index) = indices.get_mut(n) else {
                    return false;
                };
                *index = j as u8;
                n += 1;
            }
        }
        *count = n as u8;
    }
    true
}

/// Whether `hints` is an encoding FIPS 204's `HintBitUnpack` accepts: no
/// count falls or passes `omega`, each polynomial's indices strictly
/// increase, and the padding is zero.
fn hints_valid<P: Params>(hints: &[u8]) -> bool {
    let (indices, counts) = hints.split_at(P::OMEGA);
    let mut old = 0;
    for &count in counts {
        let new = usize::from(count);
        // None when the count falls or passes omega.
        let Some(run) = indices.get(old..new) else {
            return false;
        };
        if !run.is_sorted_by(|a, b| a < b) {
            return false;
        }
        old = new;
    }
    indices
        .get(old..)
        .is_some_and(|padding| padding.iter().all(|b| *b == 0))
}

/// Unpacks the `i`th polynomial's hints into `h`, from an encoding
/// [`hints_valid`] accepts.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < K, so OMEGA + i < OMEGA + K, and the arm that subtracts has i >= 1"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "hints is OMEGA + K bytes whose counts hints_valid checked never fall or pass OMEGA, and a u8 index is below N = 256"
)]
fn unpack_hints<P: Params>(h: &mut Poly, hints: &[u8], i: usize) {
    let old = match i {
        0 => 0,
        _ => hints[P::OMEGA + i - 1] as usize,
    };
    h.0 = [0; N];
    for &index in &hints[old..hints[P::OMEGA + i] as usize] {
        h.0[index as usize] = 1;
    }
}

/// ExpandA: the matrix `A` in the NTT domain, row by row, in the backend's
/// coefficient order.
fn expand_a<P: Params>(rho: &[u8; SEED_LEN], a: &mut [Poly]) {
    const FIRST: usize = 5 * SHAKE_128_R_BYTES;
    let l = const { NonZero::new(P::L).expect("L is 4, 5 or 7") };
    for (batch, polys) in a.chunks_mut(8).enumerate() {
        let mut seeds = [[0u8; SEED_LEN + 2]; 8];
        for (n, seed) in seeds.iter_mut().enumerate() {
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "batch * 8 + n < K * L + 8 <= 64"
            )]
            let index = (batch * 8 + n).min(const { P::K * P::L - 1 });
            seed[..SEED_LEN].copy_from_slice(rho);
            seed[SEED_LEN] = (index % l) as u8;
            seed[SEED_LEN + 1] = (index / l) as u8;
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "chunks_mut(8) yields at most 8 polys"
        )]
        let mut xof = Shake128x8::new(&seeds[..polys.len()]);
        let mut buf = [[0u8; FIRST]; 8];
        xof.squeeze(&mut buf);
        let mut filled = [0; 8];
        for ((poly, buf), filled) in polys.iter_mut().zip(&buf).zip(&mut filled) {
            *filled = low::mldsa_rej_uniform_vartime(&mut poly.0, 0, buf);
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "chunks_mut(8) yields at most 8 polys"
        )]
        let filled = &mut filled[..polys.len()];
        while filled.iter().any(|f| *f < N) {
            let mut block = [[0u8; SHAKE_128_R_BYTES]; 8];
            xof.squeeze(&mut block);
            for ((poly, block), filled) in polys.iter_mut().zip(&block).zip(filled.iter_mut()) {
                *filled = low::mldsa_rej_uniform_vartime(&mut poly.0, *filled, block);
            }
        }
        for poly in polys {
            low::mldsa_nttunpack(&mut poly.0);
        }
    }
}

/// ExpandS: the secret vectors `s1` and `s2`, in that order in `s`, from
/// `rho_prime`.
fn expand_s<P: Params>(rho_prime: &[u8; 64], s: &mut [Poly]) {
    // One block for eta = 2 and two for eta = 4 fill a polynomial with
    // overwhelming probability, as mldsa-native's AVX2 and Neon routines
    // expect.
    const BLOCK: usize = SHAKE_256_R_BYTES;
    let first = const { if P::ETA == 2 { BLOCK } else { 2 * BLOCK } };
    let sample = |poly: &mut Poly, offset: usize, buf: &mut [u8]| match P::ETA {
        2 => low::mldsa_rej_uniform_eta2_vartime(&mut poly.0, offset, buf),
        _ => low::mldsa_rej_uniform_eta4_vartime(&mut poly.0, offset, buf),
    };

    for (batch, polys) in s.chunks_mut(8).enumerate() {
        let mut seeds = [[0u8; 66]; 8];
        for (n, seed) in seeds.iter_mut().enumerate() {
            seed[..64].copy_from_slice(rho_prime);
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "batch * 8 + n < K + L + 8 <= 23"
            )]
            let nonce = (batch * 8 + n) as u16;
            seed[64..].copy_from_slice(&nonce.to_le_bytes());
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "chunks_mut(8) yields at most 8 polys"
        )]
        let mut xof = Shake256x8::new(&seeds[..polys.len()]);
        let mut buf = [[0u8; 2 * BLOCK]; 8];
        xof.squeeze(&mut buf);
        let mut filled = [0; 8];
        for ((poly, buf), filled) in polys.iter_mut().zip(&mut buf).zip(&mut filled) {
            let (first, _) = buf.split_at_mut(first);
            *filled = sample(poly, 0, first);
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "chunks_mut(8) yields at most 8 polys"
        )]
        let filled = &mut filled[..polys.len()];
        // An eta = 2 polynomial continues from the second block squeezed.
        let mut extra = (P::ETA == 2).then_some(1);
        while filled.iter().any(|f| *f < N) {
            let mut block = [[0u8; BLOCK]; 8];
            match extra.take() {
                Some(_) => {
                    for (block, buf) in block.iter_mut().zip(&buf) {
                        block.copy_from_slice(&buf[BLOCK..]);
                    }
                }
                None => xof.squeeze(&mut block),
            }
            for ((poly, block), filled) in polys.iter_mut().zip(&mut block).zip(filled.iter_mut()) {
                if *filled < N {
                    *filled = sample(poly, *filled, block);
                }
            }
        }
    }
}

/// ExpandMask: the mask `y` for attempt `kappa`, the first nonce.
fn expand_mask<P: Params>(rho_prime: &[u8; 64], kappa: u16, y: &mut [Poly]) {
    const BYTES: usize = 5 * SHAKE_256_R_BYTES;
    for (batch, polys) in y.chunks_mut(8).enumerate() {
        let mut seeds = [[0u8; 66]; 8];
        for (n, seed) in seeds.iter_mut().enumerate() {
            seed[..64].copy_from_slice(rho_prime);
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "batch * 8 + n < L + 8 <= 15"
            )]
            let offset = (batch * 8 + n) as u16;
            let nonce = kappa.wrapping_add(offset);
            seed[64..].copy_from_slice(&nonce.to_le_bytes());
        }
        let mut buf = [[0u8; BYTES]; 8];
        #[expect(
            clippy::indexing_slicing,
            reason = "chunks_mut(8) yields at most 8 polys"
        )]
        let seeds = &seeds[..polys.len()];
        Shake256x8::new(seeds).squeeze(&mut buf);
        for (poly, buf) in polys.iter_mut().zip(&buf) {
            let (packed, _) = buf.split_at(P::Z_PACKED);
            unpack_z::<P>(poly, packed);
        }
    }
}

/// SampleInBall: the challenge `c`, with `tau` coefficients of 1 or -1, from
/// public `c_tilde`.
#[expect(
    clippy::indexing_slicing,
    reason = "j <= i < N, the polynomial's length"
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "signs & 1 is 0 or 1, so 1 - 2 * (signs & 1) is 1 or -1"
)]
fn sample_in_ball<P: Params>(c: &mut Poly, c_tilde: &[u8]) {
    let mut h = Shake256Sponge::new();
    h.absorb(c_tilde);
    let mut xof = Shake256::new(&h);
    let mut signs = [0u8; 8];
    xof.read(&mut signs);
    let mut signs = u64::from_le_bytes(signs);
    c.0 = [0; N];
    for i in const { N - P::TAU }..N {
        let j = loop {
            let mut j = [0u8];
            xof.read(&mut j);
            if j[0] as usize <= i {
                break j[0] as usize;
            }
        };
        c.0[i] = c.0[j];
        c.0[j] = 1 - 2 * (signs & 1) as i32;
        signs >>= 1;
    }
}

fn pack_t1(r: &mut [u8; T1_PACKED], a: &Poly) {
    for (r, a) in r
        .as_chunks_mut::<5>()
        .0
        .iter_mut()
        .zip(a.0.as_chunks::<4>().0)
    {
        r[0] = a[0] as u8;
        r[1] = ((a[0] >> 8) | (a[1] << 2)) as u8;
        r[2] = ((a[1] >> 6) | (a[2] << 4)) as u8;
        r[3] = ((a[2] >> 4) | (a[3] << 6)) as u8;
        r[4] = (a[3] >> 2) as u8;
    }
}

fn unpack_t1(r: &mut Poly, a: &[u8; T1_PACKED]) {
    for (r, a) in
        r.0.as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(a.as_chunks::<5>().0)
    {
        let a = a.map(i32::from);
        r[0] = (a[0] | (a[1] << 8)) & 0x3ff;
        r[1] = ((a[1] >> 2) | (a[2] << 6)) & 0x3ff;
        r[2] = ((a[2] >> 4) | (a[3] << 4)) & 0x3ff;
        r[3] = ((a[3] >> 6) | (a[4] << 2)) & 0x3ff;
    }
}

fn pack_t0(r: &mut [u8; T0_PACKED], a: &Poly) {
    for (r, a) in r
        .as_chunks_mut::<13>()
        .0
        .iter_mut()
        .zip(a.0.as_chunks::<8>().0)
    {
        let t = a.map(|a| (1i32 << (D - 1)).wrapping_sub(a) as u32);
        r[0] = t[0] as u8;
        r[1] = ((t[0] >> 8) | (t[1] << 5)) as u8;
        r[2] = (t[1] >> 3) as u8;
        r[3] = ((t[1] >> 11) | (t[2] << 2)) as u8;
        r[4] = ((t[2] >> 6) | (t[3] << 7)) as u8;
        r[5] = (t[3] >> 1) as u8;
        r[6] = ((t[3] >> 9) | (t[4] << 4)) as u8;
        r[7] = (t[4] >> 4) as u8;
        r[8] = ((t[4] >> 12) | (t[5] << 1)) as u8;
        r[9] = ((t[5] >> 7) | (t[6] << 6)) as u8;
        r[10] = (t[6] >> 2) as u8;
        r[11] = ((t[6] >> 10) | (t[7] << 3)) as u8;
        r[12] = (t[7] >> 5) as u8;
    }
}

fn pack_eta<P: Params>(r: &mut [u8], a: &Poly) {
    match P::ETA {
        2 => {
            for (r, a) in r
                .as_chunks_mut::<3>()
                .0
                .iter_mut()
                .zip(a.0.as_chunks::<8>().0)
            {
                let t = a.map(|a| 2i32.wrapping_sub(a) as u8);
                r[0] = t[0] | (t[1] << 3) | (t[2] << 6);
                r[1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7);
                r[2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5);
            }
        }
        _ => {
            for (r, a) in r.iter_mut().zip(a.0.as_chunks::<2>().0) {
                *r = 4i32.wrapping_sub(a[0]) as u8 | ((4i32.wrapping_sub(a[1]) as u8) << 4);
            }
        }
    }
}

/// Unpacks `eta`-bounded coefficients. An out-of-range field unpacks to a
/// coefficient outside `[-eta, eta]`, which callers check for.
fn unpack_eta<P: Params>(r: &mut Poly, a: &[u8]) {
    match P::ETA {
        2 => {
            for (r, a) in
                r.0.as_chunks_mut::<8>()
                    .0
                    .iter_mut()
                    .zip(a.as_chunks::<3>().0)
            {
                let a = a.map(i32::from);
                r[0] = a[0] & 7;
                r[1] = (a[0] >> 3) & 7;
                r[2] = ((a[0] >> 6) | (a[1] << 2)) & 7;
                r[3] = (a[1] >> 1) & 7;
                r[4] = (a[1] >> 4) & 7;
                r[5] = ((a[1] >> 7) | (a[2] << 1)) & 7;
                r[6] = (a[2] >> 2) & 7;
                r[7] = (a[2] >> 5) & 7;
                for r in r.iter_mut() {
                    *r = 2i32.wrapping_sub(*r);
                }
            }
        }
        _ => {
            for (r, a) in r.0.as_chunks_mut::<2>().0.iter_mut().zip(a) {
                r[0] = 4i32.wrapping_sub((*a & 0x0f) as i32);
                r[1] = 4i32.wrapping_sub((*a >> 4) as i32);
            }
        }
    }
}

fn pack_z<P: Params>(r: &mut [u8], a: &Poly) {
    match P::GAMMA1_BITS {
        17 => {
            for (r, a) in r
                .as_chunks_mut::<9>()
                .0
                .iter_mut()
                .zip(a.0.as_chunks::<4>().0)
            {
                let t = a.map(|a| P::GAMMA1.wrapping_sub(a) as u32);
                r[0] = t[0] as u8;
                r[1] = (t[0] >> 8) as u8;
                r[2] = ((t[0] >> 16) | (t[1] << 2)) as u8;
                r[3] = (t[1] >> 6) as u8;
                r[4] = ((t[1] >> 14) | (t[2] << 4)) as u8;
                r[5] = (t[2] >> 4) as u8;
                r[6] = ((t[2] >> 12) | (t[3] << 6)) as u8;
                r[7] = (t[3] >> 2) as u8;
                r[8] = (t[3] >> 10) as u8;
            }
        }
        _ => {
            for (r, a) in r
                .as_chunks_mut::<5>()
                .0
                .iter_mut()
                .zip(a.0.as_chunks::<2>().0)
            {
                let t = a.map(|a| P::GAMMA1.wrapping_sub(a) as u32);
                r[0] = t[0] as u8;
                r[1] = (t[0] >> 8) as u8;
                r[2] = ((t[0] >> 16) | (t[1] << 4)) as u8;
                r[3] = (t[1] >> 4) as u8;
                r[4] = (t[1] >> 12) as u8;
            }
        }
    }
}

fn unpack_z<P: Params>(r: &mut Poly, a: &[u8]) {
    match P::GAMMA1_BITS {
        17 => low::mldsa_polyz_unpack_17(&mut r.0, a.try_into().expect("a is Z_PACKED bytes")),
        _ => low::mldsa_polyz_unpack_19(&mut r.0, a.try_into().expect("a is Z_PACKED bytes")),
    }
}

fn pack_w1<P: Params>(r: &mut [u8], a: &Poly) {
    match P::W1_PACKED {
        192 => {
            for (r, a) in r
                .as_chunks_mut::<3>()
                .0
                .iter_mut()
                .zip(a.0.as_chunks::<4>().0)
            {
                r[0] = (a[0] | (a[1] << 6)) as u8;
                r[1] = ((a[1] >> 2) | (a[2] << 4)) as u8;
                r[2] = ((a[2] >> 4) | (a[3] << 2)) as u8;
            }
        }
        _ => {
            for (r, a) in r.iter_mut().zip(a.0.as_chunks::<2>().0) {
                *r = (a[0] | (a[1] << 4)) as u8;
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::test::{Acvp, Expected, acvp, wycheproof_groups};

    /// Runs `$f::<P>($args)` for the parameter set ACVP names `$set`.
    macro_rules! by_set {
        ($set:expr, $f:ident($($arg:expr),*)) => {
            match $set {
                "ML-DSA-44" => $f::<MlDsa44>($($arg),*),
                "ML-DSA-65" => $f::<MlDsa65>($($arg),*),
                "ML-DSA-87" => $f::<MlDsa87>($($arg),*),
                other => panic!("unexpected parameter set {other}"),
            }
        };
    }

    /// The `mu` a test's group signs or verifies: given, of a message under
    /// the internal interface, or of a message and context under the
    /// external one.
    fn acvp_mu(
        group: &serde_json::Value,
        test: &serde_json::Value,
        tr: &[u8; TR_LEN],
    ) -> [u8; MU_LEN] {
        if group.flag("externalMu") {
            return test.hex("mu").try_into().unwrap();
        }
        match group.str("signatureInterface") {
            "internal" => mu_internal(tr, &test.hex("message")),
            "external" => mu(tr, &test.hex("context"), &test.hex("message")).unwrap(),
            other => panic!("unexpected interface {other}"),
        }
    }

    #[test]
    fn acvp_key_gen() {
        fn check<P: Params>(test: &serde_json::Value) {
            let (key, public_key) = KeyPair::<P>::from_seed(&test.hex("seed").try_into().unwrap());
            assert_eq!(
                public_key.as_ref(),
                test.hex("pk"),
                "tcId {}",
                test.int("tcId")
            );
            assert_eq!(
                low::ct::into_public(key.secret_key().clone()).as_ref(),
                test.hex("sk"),
                "tcId {}",
                test.int("tcId")
            );

            let (loaded, public_key) = KeyPair::<P>::from_secret_key(&test.hex("sk")).unwrap();
            assert_eq!(public_key.as_ref(), test.hex("pk"));
            assert!(loaded.seed().is_none());
        }
        for group in acvp("ML-DSA-keyGen-FIPS204") {
            for test in group.tests() {
                by_set!(group.str("parameterSet"), check(test));
            }
        }
    }

    #[test]
    fn acvp_sig_gen() {
        fn check<P: Params>(group: &serde_json::Value, test: &serde_json::Value) {
            let (key, public_key) = KeyPair::<P>::from_secret_key(&test.hex("sk")).unwrap();
            assert_eq!(public_key.as_ref(), test.hex("pk"));
            let rnd = match group.flag("deterministic") {
                true => [0; RND_LEN],
                false => test.hex("rnd").try_into().unwrap(),
            };
            let mu = acvp_mu(group, test, key.tr());
            let signature = key.sign_internal(&mu, &rnd).unwrap();
            assert_eq!(
                signature.as_ref(),
                test.hex("signature"),
                "tcId {}",
                test.int("tcId")
            );
        }
        for group in acvp("ML-DSA-sigGen-FIPS204") {
            for test in group.tests() {
                by_set!(group.str("parameterSet"), check(&group, test));
            }
        }
    }

    #[test]
    fn acvp_sig_ver() {
        fn check<P: Params>(group: &serde_json::Value, test: &serde_json::Value) {
            let pk = test.hex("pk");
            let mu = acvp_mu(group, test, &tr(&pk));
            let _entry = Entry::new_public();
            assert_eq!(
                verify_internal::<P>(&pk, &low::ReuseCache::new(), &mu, &test.hex("signature"))
                    .is_ok(),
                test.flag("testPassed"),
                "tcId {}: {}",
                test.int("tcId"),
                test.str("reason"),
            );
        }
        for group in acvp("ML-DSA-sigVer-FIPS204") {
            for test in group.tests() {
                by_set!(group.str("parameterSet"), check(&group, test));
            }
        }
    }

    // The context and `mu` vectors need crate access, so these live here
    // rather than in `tests/wycheproof.rs`.
    #[derive(serde::Deserialize)]
    struct WycheproofGroup {
        #[serde(default, rename = "privateSeed", with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(default, rename = "privateKey", with = "hex::serde")]
        private_key: Vec<u8>,
        // Hex, or null for a group whose private key is invalid.
        #[serde(rename = "publicKey")]
        public_key: Option<String>,
        tests: Vec<WycheproofTest>,
    }

    #[derive(serde::Deserialize)]
    struct WycheproofTest {
        #[serde(rename = "tcId")]
        id: usize,
        #[serde(default, with = "hex::serde")]
        msg: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        ctx: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        mu: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        rnd: Vec<u8>,
        #[serde(with = "hex::serde")]
        sig: Vec<u8>,
        result: Expected,
        flags: Vec<String>,
    }

    impl WycheproofTest {
        /// The `mu` this test signs: of its message and context, unless it
        /// gives only `mu` (flag `Internal`). `None` if its context is too
        /// long, so it has none.
        fn mu(&self, tr: &[u8; TR_LEN]) -> Option<[u8; MU_LEN]> {
            if self.flags.iter().any(|flag| flag == "Internal") {
                return Some(self.mu.as_slice().try_into().unwrap());
            }
            let mu = mu(tr, &self.ctx, &self.msg).ok()?;
            if !self.mu.is_empty() {
                assert_eq!(mu[..], self.mu, "tcId {}", self.id);
            }
            Some(mu)
        }
    }

    /// A key pair and its public key, as the constructors return them.
    type Loaded<P> = Result<(KeyPair<P>, PublicKey<P>), Error>;

    /// Runs a `sign_seed` or `sign_noseed` file: loads each group's key,
    /// checks its public key, and signs each test with its `rnd`, or zeros.
    fn wycheproof_sign<P: Params>(name: &str, load: fn(&WycheproofGroup) -> Loaded<P>) {
        for group in wycheproof_groups::<WycheproofGroup>(name) {
            let (key, loaded_public_key) = match load(&group) {
                Ok(loaded) => loaded,
                Err(_) => {
                    for test in &group.tests {
                        assert_eq!(test.result, Expected::Invalid, "tcId {}", test.id);
                    }
                    continue;
                }
            };
            let public_key = hex::decode(group.public_key.as_ref().unwrap()).unwrap();
            assert_eq!(loaded_public_key.as_ref(), public_key);
            // `tr` is the public key's hash, though a loaded private key's
            // copy is marked secret.
            let tr = low::ct::into_public(*key.tr());
            // One expansion for the group, as a loaded public key keeps.
            let expansion = low::ReuseCache::new();
            for test in &group.tests {
                let Some(mu) = test.mu(&tr) else {
                    assert_eq!(test.result, Expected::Invalid, "tcId {}", test.id);
                    continue;
                };
                assert_eq!(test.result, Expected::Valid, "tcId {}", test.id);
                let rnd = match test.rnd.is_empty() {
                    true => [0; RND_LEN],
                    false => test.rnd.as_slice().try_into().unwrap(),
                };
                let signature = key.sign_internal(&mu, &rnd).unwrap();
                assert_eq!(signature.as_ref(), test.sig, "tcId {}", test.id);
                let _entry = Entry::new_public();
                verify_internal::<P>(
                    loaded_public_key.as_ref(),
                    &expansion,
                    &mu,
                    signature.as_ref(),
                )
                .unwrap();
            }
        }
    }

    fn wycheproof_verify<P: Params>(name: &str) {
        for group in wycheproof_groups::<WycheproofGroup>(name) {
            let pk = &hex::decode(group.public_key.as_ref().unwrap()).unwrap();
            // One key for the group, so its tests after the second, which
            // keeps the expansion, verify with the kept one.
            let key = VerifyingKey::new(tr(pk));
            for test in &group.tests {
                let result = key.verify::<P>(pk, &test.ctx, &test.msg, &test.sig);
                assert_eq!(
                    result.is_ok(),
                    test.result == Expected::Valid,
                    "tcId {}",
                    test.id
                );
            }
        }
    }

    #[test]
    fn wycheproof() {
        fn check<P: Params>([seed, noseed, verify]: [&str; 3]) {
            wycheproof_sign::<P>(seed, |group| {
                let seed = group
                    .seed
                    .as_slice()
                    .try_into()
                    .map_err(|_| Error::WrongLength)?;
                Ok(KeyPair::from_seed(seed))
            });
            wycheproof_sign::<P>(noseed, |group| KeyPair::from_secret_key(&group.private_key));
            wycheproof_verify::<P>(verify);
        }
        check::<MlDsa44>([
            "mldsa_44_sign_seed_test.json",
            "mldsa_44_sign_noseed_test.json",
            "mldsa_44_verify_test.json",
        ]);
        check::<MlDsa65>([
            "mldsa_65_sign_seed_test.json",
            "mldsa_65_sign_noseed_test.json",
            "mldsa_65_verify_test.json",
        ]);
        check::<MlDsa87>([
            "mldsa_87_sign_seed_test.json",
            "mldsa_87_sign_noseed_test.json",
            "mldsa_87_verify_test.json",
        ]);
    }

    /// The heap a loaded key holds, as `MlDsaKeyPair` and `PublicKey`
    /// document it, in KiB.
    // ExpandMask from a secret seed, on the eight-way Keccak-f, for
    // `admin/ct-sde`: valgrind decodes no AVX-512. ML-DSA-65's five
    // polynomials leave three lanes unused, ML-DSA-87's seven one.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_expand_mask() {
        use crate::low::ct_sde;

        assert!(low::HaveAvx512Vl::check().is_some(), "AVX-512 F and VL");
        let _entry = Entry::new_secret();
        let seed = ct_sde::seed().to_le_bytes();
        let rho_prime = core::array::from_fn(|i| seed[i % seed.len()] ^ i as u8);
        let mut y = [Poly::ZERO; 7];
        ct_sde::traced(|| expand_mask::<MlDsa65>(&rho_prime, 0, &mut y[..5]));
        ct_sde::traced(|| expand_mask::<MlDsa87>(&rho_prime, 7, &mut y));
    }

    #[test]
    fn expansion_sizes() {
        fn kib<P: Params>() -> [usize; 2] {
            [secret_expansion_len::<P>(), public_expansion_len::<P>()]
                .map(|polys| polys * size_of::<Poly>() / 1024)
        }
        assert_eq!(kib::<MlDsa44>(), [28, 20]);
        assert_eq!(kib::<MlDsa65>(), [47, 36]);
        assert_eq!(kib::<MlDsa87>(), [79, 64]);
    }

    #[test]
    fn sign_verify_round_trip() {
        fn check<P: Params>() {
            let (key, public_key) = KeyPair::<P>::generate().unwrap();
            let pk = public_key.as_ref();
            let tr = tr(pk);
            assert_eq!(&tr, key.tr());
            let signature = key.sign(b"context", b"message").unwrap();
            let verifying = VerifyingKey::new(tr);
            let verify = |context: &[u8], message: &[u8]| {
                verifying.verify::<P>(pk, context, message, signature.as_ref())
            };
            // The first verification keeps no expansion and the second
            // keeps its own, both failing; the kept one then verifies.
            assert_eq!(verify(b"", b"message"), Err(Error::BadSignature));
            assert_eq!(verify(b"context", b"massage"), Err(Error::BadSignature));
            assert!(verifying.expanded.get_or_build(|| unreachable!()).is_some());
            verify(b"context", b"message").unwrap();
            assert_eq!(verify(b"context", b"massage"), Err(Error::BadSignature));
            assert_eq!(
                key.sign(&[0; 256], b"message").err(),
                Some(Error::WrongLength)
            );

            // A signature refused by its encoding, however often, is no use
            // of the expansion: `unreachable!` shows the cache still unused.
            let fresh = VerifyingKey::new(tr);
            let hints = P::CTILDE_LEN + P::L * P::Z_PACKED;
            let mut bad_count = signature.clone();
            bad_count.as_mut()[hints + P::OMEGA] = P::OMEGA as u8 + 1;
            let mut bad_order = signature.clone();
            bad_order.as_mut()[hints + 1] = bad_order.as_ref()[hints];
            bad_order.as_mut()[hints + P::OMEGA] = 2;
            for bad in [&bad_count, &bad_order, &bad_count] {
                let result = fresh.verify::<P>(pk, b"context", b"message", bad.as_ref());
                assert_eq!(result, Err(Error::BadSignature));
            }
            assert!(fresh.expanded.get_or_build(|| unreachable!()).is_none());
        }
        check::<MlDsa44>();
        check::<MlDsa65>();
        // ML-DSA-44 and -65 between them take each branch on `ETA`,
        // `GAMMA1`, and `GAMMA2`, so Miri, which is slow, leaves out -87.
        if !cfg!(miri) {
            check::<MlDsa87>();
        }
    }
}
