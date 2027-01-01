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

// The internal algorithms count indices, rather than zip iterators, return
// from inside loops, or break to an outer loop, since their proof is about
// Aeneas's translation, which takes none of these.
#![allow(
    clippy::needless_range_loop,
    reason = "Aeneas translates no iterator adapter"
)]

use alloc::boxed::Box;
use core::fmt;
use core::mem::ManuallyDrop;

use crate::Error;
use crate::error::KeyFormatError;
use crate::low::{self, Entry, MldsaPoly as Poly, ZeroableOption};
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::sha3::{
    SHAKE_128_R_BYTES, SHAKE_256_R_BYTES, Shake128Sponge, Shake128x8, Shake256, Shake256Sponge,
    Shake256x8,
};
use crate::mid::util::ByteArray;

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
/// Its bounds, like [`ByteArray`]'s, let a generic caller rely on the auto
/// traits every key and signature has. They leave out `UnwindSafe` and
/// `RefUnwindSafe`, which `high::signature::ml_dsa`'s types implement
/// themselves: see UPSTREAM.md, "Aeneas cannot translate an auto trait's
/// built-in impl".
pub trait Params: fmt::Debug + Send + Sync + Unpin + 'static {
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
    // `32 * bitlen(2 * ETA)`. See UPSTREAM.md, "Aeneas types an infallible
    // trait-default constant as pure".
    #[doc(hidden)]
    const ETA_PACKED: usize = 32 * if Self::ETA == 2 { 3 } else { 4 };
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
    type PublicKey: ByteArray;
    /// `sk`, FIPS 204's expanded private key encoding.
    #[doc(hidden)]
    type SecretKey: ByteArray;
    /// `sigma`, FIPS 204's signature encoding.
    #[doc(hidden)]
    type Signature: ByteArray;
}

/// A parameter set's algorithms.
///
/// A trait of their own, so that the arithmetic they call needs only
/// [`Params`]. An impl holding both would be defined in terms of itself, which
/// Aeneas cannot translate: see UPSTREAM.md, "Aeneas cannot translate an impl
/// whose methods use the impl".
pub trait Operations: Params {
    // As methods of each set's impl, they compile in rind, not in each generic
    // caller, so `admin/ct-vartime` sees them, and the MXCSR mitigation they
    // hold, from what rind exports. They trust their buffers' lengths, so each
    // takes an `Internal`, which only rind can make.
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

/// Proof that a call to an [`Operations`] method comes from rind: no other crate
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
        }

        impl Operations for $set {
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
                let mut signature = Self::Signature::zeroed();
                let mut scratch = Polys::new(const { 2 * $l + 2 * $k });
                sign_internal::<Self>(
                    sk,
                    expanded.polys(),
                    mu,
                    rnd,
                    scratch.polys_mut(),
                    signature.as_mut(),
                )?;
                Ok(signature)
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
    seed: ZeroableOption<[u8; SEED_LEN]>,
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

    /// Begins hashing a message to sign or verify under this key and
    /// `context`.
    pub(crate) fn hasher_validated(&self, context: &[u8]) -> MuHasher {
        MuHasher::new_validated(&self.key.tr, context)
    }

    /// Frees the expansion its verifications kept, so that wiping its value
    /// forgets none.
    ///
    /// The expansion is public, so it is freed unwiped, as the drop proof's
    /// table of blocks (proofs/Rind/Drop/Blocks.lean) says. It is a call of
    /// its own, which that proof names.
    #[inline(never)]
    pub(crate) fn free_expansion(&mut self) {
        self.key.expanded = low::ReuseCache::new();
    }
}

impl<P: Operations> PublicKey<P> {
    /// Verifies `signature` over the message `hasher` hashed, which
    /// [`Self::hasher_validated`] began.
    pub(crate) fn verify_hashed(&self, hasher: &MuHasher, signature: &[u8]) -> Result<(), Error> {
        self.key
            .verify_hashed::<P>(self.bytes.as_ref(), hasher, signature)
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

// SAFETY: bytes, and a kept expansion that all-zero bytes leave unbuilt.
low::zeroable!(unsafe impl<P: Params> Zeroable for PublicKey<P>);

impl<P: Operations> KeyPair<P> {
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
            seed: ZeroableOption::Some(seed),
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
        let tr = low::ct::into_public(key.tr());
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
            seed: ZeroableOption::None,
            secret_key: P::SecretKey::zeroed(),
            expanded: ManuallyDrop::new(Polys::new(secret_expansion_len::<P>())),
        };
        key.secret_key.as_mut().copy_from_slice(sk);
        low::ct::secret_slice(key.secret_key.as_mut());
        let mut public_key = P::PublicKey::zeroed();
        let valid = P::public_key_from_secret(
            Internal(()),
            key.secret_key.as_ref(),
            public_key.as_mut(),
            &mut key.expanded,
        );
        // Built before the check, which costs a refused key a 64-byte copy
        // and, under ctgrind, declassifies its `tr` slot, so that Aeneas's
        // translation types both arrays before it branches (UPSTREAM.md,
        // "Aeneas emits duplicate trait-clause fields").
        let public_key = PublicKey::with_tr(public_key, low::ct::into_public(key.tr()));
        match valid {
            true => Ok((key, public_key)),
            false => Err(KeyFormatError::MlDsaSecretKey.into()),
        }
    }

    /// Signs `message` under context `context` with fresh randomness: FIPS
    /// 204's hedged `ML-DSA.Sign`.
    pub(crate) fn sign(&self, context: &[u8], message: &[u8]) -> Result<P::Signature, Error> {
        let _entry = Entry::new_secret();
        let mu = self.mu(context, message)?;
        self.sign_mu(&mu)
    }

    /// Signs the message `hasher` hashed, which this key's public key's
    /// [`PublicKey::hasher`] began, with fresh randomness.
    pub(crate) fn sign_hashed(&self, hasher: &MuHasher) -> Result<P::Signature, Error> {
        let _entry = Entry::new_secret();
        self.sign_mu(&hasher.finish())
    }

    /// FIPS 204's hedged `ML-DSA.Sign` from `mu`, with fresh randomness.
    fn sign_mu(&self, mu: &[u8; MU_LEN]) -> Result<P::Signature, Error> {
        let mut rnd = [0u8; RND_LEN];
        SystemRandom.fill(&mut rnd)?;
        low::ct::secret_slice(&mut rnd);
        P::sign(
            Internal(()),
            self.secret_key.as_ref(),
            &self.expanded,
            mu,
            &rnd,
        )
    }

    /// FIPS 204's `ML-DSA.Sign_internal`, for tests to fix `rnd` and `mu`.
    #[cfg(test)]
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

impl<P: Params> KeyPair<P> {
    /// The seed this key pair was generated from, unless it was loaded from
    /// its expanded form.
    pub(crate) fn seed(&self) -> Option<&[u8; SEED_LEN]> {
        match &self.seed {
            ZeroableOption::Some(seed) => Some(seed),
            ZeroableOption::None => None,
        }
    }

    /// FIPS 204's expanded private key encoding.
    pub(crate) fn secret_key(&self) -> &P::SecretKey {
        &self.secret_key
    }

    /// `tr`, the public key's hash, which the expanded private key stores.
    pub(crate) fn tr(&self) -> [u8; TR_LEN] {
        tr_of(self.secret_key.as_ref())
    }

    /// `mu`, the message representative this key signs for `message` under
    /// `context`.
    pub(crate) fn mu(&self, context: &[u8], message: &[u8]) -> Result<[u8; MU_LEN], Error> {
        mu(&self.tr(), context, message)
    }
}

impl<P: Params> Drop for KeyPair<P> {
    fn drop(&mut self) {
        // Free the expansion first: wiping the value forgets where it is.
        self.expanded.free();
        low::zeroise_value(self);
    }
}

// SAFETY: every `Params`' `SecretKey` is a byte array, and all-zero leaves the
// seed and the expansion `None`.
low::zeroable!(unsafe impl<P: Params> Zeroable for KeyPair<P>);

/// `tr`, the hash of public key `pk` that `mu` binds in.
pub(crate) fn tr(pk: &[u8]) -> [u8; TR_LEN] {
    let _entry = Entry::new_public();
    let mut tr = [0u8; TR_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(&mut tr);
    tr
}

/// The `tr` stored in expanded private key `sk`, copied out. See
/// UPSTREAM.md, "Aeneas cannot translate `<[T]>::first_chunk` passed as a
/// function".
#[expect(
    clippy::indexing_slicing,
    reason = "an expanded private key holds tr after rho and K, before SK_S"
)]
fn tr_of(sk: &[u8]) -> [u8; TR_LEN] {
    let mut tr = [0u8; TR_LEN];
    tr.copy_from_slice(&sk[2 * SEED_LEN..SK_S]);
    tr
}

/// `mu = H(tr || 0 || len(context) || context || message)`, pure ML-DSA's
/// message representative. A context is at most 255 bytes.
pub(crate) fn mu(tr: &[u8; TR_LEN], context: &[u8], message: &[u8]) -> Result<[u8; MU_LEN], Error> {
    let mut hasher = MuHasher::new(tr, context)?;
    hasher.update(message);
    Ok(hasher.finish())
}

/// Pure ML-DSA's `mu`, hashed as the message arrives, so a message of any
/// length costs constant memory.
#[derive(Clone)]
pub(crate) struct MuHasher(Shake256Sponge);

impl MuHasher {
    /// Absorbs `tr || 0 || len(context) || context`. A context is at most
    /// 255 bytes.
    fn new(tr: &[u8; TR_LEN], context: &[u8]) -> Result<Self, Error> {
        if context.len() > 255 {
            return Err(Error::WrongLength);
        }
        Ok(Self::new_validated(tr, context))
    }

    /// Absorbs a context whose length has already been checked by the public
    /// ML-DSA `Context` type.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "the caller supplies a context validated to at most 255 bytes"
    )]
    pub(crate) fn new_validated(tr: &[u8; TR_LEN], context: &[u8]) -> Self {
        let context_len = context.len() as u8;
        let mut sponge = Shake256Sponge::new();
        sponge.absorb(tr);
        sponge.absorb(&[0, context_len]);
        sponge.absorb(context);
        Self(sponge)
    }

    /// Absorbs the message's next bytes.
    pub(crate) fn update(&mut self, message: &[u8]) {
        self.0.absorb(message);
    }

    fn finish(&self) -> [u8; MU_LEN] {
        let mut mu = [0u8; MU_LEN];
        Shake256::new(&self.0).read(&mut mu);
        mu
    }
}

/// `mu = H(tr || M')` for the internal interface's message `M'`, which ACVP
/// tests as it is.
#[cfg(test)]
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
/// key used once never holds it; a target without compare-and-swap keeps
/// none. The key's encoding is its owner's, passed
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
    pub(crate) fn verify<P: Operations>(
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

    /// Verifies `signature` over the message `hasher` hashed under this
    /// key, whose encoding is `pk`.
    fn verify_hashed<P: Operations>(
        &self,
        pk: &[u8],
        hasher: &MuHasher,
        signature: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_public();
        P::verify(Internal(()), self, pk, &hasher.finish(), signature)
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
    // A match, not `unwrap_or_default` as `polys_mut` calls: Aeneas gives
    // both calls one name, though one returns a shared borrow and the other
    // a mutable one. See UPSTREAM.md, "Aeneas names a generic function alike
    // for shared and mutable borrows".
    fn polys(&self) -> &[Poly] {
        match &self.0 {
            Some(polys) => polys,
            None => &[],
        }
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

/// The byte offset of `s1 || s2` in an expanded private key.
const SK_S: usize = 2 * SEED_LEN + TR_LEN;

/// The byte offset of `t0` in an expanded private key of parameter set `P`.
const fn sk_t0<P: Params>() -> usize {
    const { SK_S + (P::L + P::K) * P::ETA_PACKED }
}

/// The most polynomials in a vector of length `L`, ML-DSA-87's.
const MAX_L: usize = 7;

/// The most polynomials in a vector of length `K`, ML-DSA-87's.
const MAX_K: usize = 8;

/// The most bytes of a packed `w1`, ML-DSA-87's `K * W1_PACKED`.
const MAX_W1_PACKED: usize = MAX_K * 128;

/// Five SHAKE128 blocks give 280 candidates for each 256-coefficient polynomial.
const FIRST: usize = 5 * SHAKE_128_R_BYTES;

/// FIPS 204's `ML-DSA.KeyGen_internal`, writing `pk` and `sk`, and the key
/// pair's expansion into `expanded`: `A`, then `s1`, `s2`, and `t0`, all in
/// the NTT domain.
#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "pk, sk, and expanded are public_key_len bytes, secret_key_len bytes, and secret_expansion_len polynomials, and i < L + K"
)]
fn keygen<P: Params>(seed: &[u8; SEED_LEN], pk: &mut [u8], sk: &mut [u8], expanded: &mut [Poly]) {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let mut seeds = [0u8; 2 * SEED_LEN + 64];
    let mut h = Shake256Sponge::new();
    h.absorb(seed);
    h.absorb(&[P::K as u8, P::L as u8]);
    Shake256::new(&h).read(&mut seeds);
    let mut rho = [0u8; SEED_LEN];
    rho.copy_from_slice(&seeds[..SEED_LEN]);
    low::ct::public_slice(&mut rho);
    let mut rho_prime = [0u8; 64];
    rho_prime.copy_from_slice(&seeds[SEED_LEN..SEED_LEN + 64]);

    let kl = const { P::K * P::L };
    expand_s::<P>(&rho_prime, &mut expanded[kl..kl + P::L + P::K]);
    for i in 0..P::L + P::K {
        let at = SK_S + i * P::ETA_PACKED;
        pack_eta::<P>(&mut sk[at..at + P::ETA_PACKED], &expanded[kl + i]);
    }
    ntt_all(&mut expanded[kl..kl + P::L]);

    pk[..SEED_LEN].copy_from_slice(&rho);
    expand_a::<P>(&rho, &mut expanded[..kl]);
    let (s, t0) = expanded.split_at_mut(kl + P::L + P::K);
    compute_t::<P>(s, &mut pk[SEED_LEN..], t0, &mut sk[sk_t0::<P>()..]);
    low::ct::public_slice(pk);

    sk[..SEED_LEN].copy_from_slice(&rho);
    sk[SEED_LEN..2 * SEED_LEN].copy_from_slice(&seeds[SEED_LEN + 64..]);
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(&mut sk[2 * SEED_LEN..SK_S]);
    // `s2` and `t0`.
    ntt_all(&mut expanded[kl + P::L..]);
}

/// Moves each of `polys` into the NTT domain.
#[expect(clippy::indexing_slicing, reason = "i < polys.len()")]
fn ntt_all(polys: &mut [Poly]) {
    for i in 0..polys.len() {
        low::mldsa_ntt(&mut polys[i]);
    }
}

/// `t = A * s1 + s2`, split into `t1`, packed into `t1_packed`, and `t0`,
/// written to `t0` and packed into `t0_packed`, for `polys` holding `A`,
/// `s1` in the NTT domain, then `s2`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < K, and polys holds K * L + L + K polynomials, t0 K, t1_packed K * T1_PACKED bytes, and t0_packed K * T0_PACKED"
)]
fn compute_t<P: Params>(
    polys: &[Poly],
    t1_packed: &mut [u8],
    t0: &mut [Poly],
    t0_packed: &mut [u8],
) {
    let (k, l) = (P::K, P::L);
    let s1_hat = &polys[k * l..k * l + l];
    for i in 0..k {
        let t = &mut t0[i];
        low::mldsa_pointwise_acc(t, &polys[i * l..(i + 1) * l], s1_hat);
        low::mldsa_intt(t);
        add(t, &polys[k * l + l + i]);
        low::mldsa_reduce(t);
        low::mldsa_caddq(t);
        let t1 = power2round(t);
        t1_packed[i * T1_PACKED..(i + 1) * T1_PACKED].copy_from_slice(&pack_t1(&t1));
        t0_packed[i * T0_PACKED..(i + 1) * T0_PACKED].copy_from_slice(&pack_t0(t));
    }
}

/// Power2Round: splits each coefficient `t` of `a`, in `[0, q)`, into
/// `t1 * 2^d + t0` with `-2^(d-1) < t0 <= 2^(d-1)`, leaving `t0` in `a` and
/// returning `t1`.
#[expect(clippy::indexing_slicing, reason = "j < N, a polynomial's length")]
fn power2round(a: &mut Poly) -> Poly {
    let mut t1 = Poly::ZERO;
    for j in 0..N {
        t1.0[j] = a.0[j].wrapping_add((1 << (D - 1)) - 1) >> D;
        a.0[j] = a.0[j].wrapping_sub(t1.0[j] << D);
    }
    t1
}

/// mldsa-native's `mld_sign_pk_from_sk`: writes the public key expanded
/// private key `sk` computes into `pk`, and the key pair's expansion into
/// `expanded`, returning whether `sk` is consistent. Its time does not
/// depend on `sk`.
#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "sk, pk, and expanded are secret_key_len bytes, public_key_len bytes, and secret_expansion_len polynomials, i < L + K, and K * T0_PACKED <= t0_packed.len()"
)]
fn public_key_from_secret<P: Params>(sk: &[u8], pk: &mut [u8], expanded: &mut [Poly]) -> bool {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let mut rho = [0u8; SEED_LEN];
    rho.copy_from_slice(&sk[..SEED_LEN]);
    #[cfg(any(test, rind_ctgrind))]
    let rho = low::ct::into_public(rho);

    let kl = const { P::K * P::L };
    let mut out_of_range = 0;
    for i in 0..P::L + P::K {
        let at = SK_S + i * P::ETA_PACKED;
        unpack_eta::<P>(&mut expanded[kl + i], &sk[at..at + P::ETA_PACKED]);
        out_of_range |= low::mldsa_chknorm(&expanded[kl + i], const { P::ETA + 1 } as u64);
    }
    ntt_all(&mut expanded[kl..kl + P::L]);

    // A consistent `sk` holds the `t0` this recomputes, so the expansion
    // keeps the recomputed one.
    pk[..SEED_LEN].copy_from_slice(&rho);
    expand_a::<P>(&rho, &mut expanded[..kl]);
    let mut t0_packed = [0u8; MAX_K * T0_PACKED];
    let t0_len = const { P::K * T0_PACKED };
    let (s, t0) = expanded.split_at_mut(kl + P::L + P::K);
    compute_t::<P>(s, &mut pk[SEED_LEN..], t0, &mut t0_packed[..t0_len]);
    let t0_matches = low::ct_equal_word(&t0_packed[..t0_len], &sk[sk_t0::<P>()..]);

    let mut tr = [0u8; TR_LEN];
    let mut h = Shake256Sponge::new();
    h.absorb(pk);
    Shake256::new(&h).read(&mut tr);
    let tr_matches = low::ct_equal_word(&tr, &sk[2 * SEED_LEN..SK_S]);
    low::ct::public_slice(pk);
    // `s2` and `t0`.
    ntt_all(&mut expanded[kl + P::L..]);

    // `&`, not `&&`, which would branch on each before declassifying.
    let in_range = low::ct::is_zero(out_of_range);
    low::ct::into_public(in_range & t0_matches & tr_matches) == 1
}

/// FIPS 204's `ML-DSA.Sign_internal`: signs `mu` into `signature` with
/// expanded private key `sk`, whose expansion is `expanded`, and randomness
/// `rnd`, using `scratch`'s `2 * L + 2 * K` polynomials.
#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "sk is secret_key_len bytes, kappa <= MAX_KAPPA - L fits a u16, and lanes is 8 or L, neither 0"
)]
fn sign_internal<P: Params>(
    sk: &[u8],
    expanded: &[Poly],
    mu: &[u8; MU_LEN],
    rnd: &[u8; RND_LEN],
    scratch: &mut [Poly],
    signature: &mut [u8],
) -> Result<(), Error> {
    // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
    let _mcdt = low::Mcdt::enter();
    let mut rho_prime = [0u8; 64];
    let mut h = Shake256Sponge::new();
    h.absorb(&sk[SEED_LEN..2 * SEED_LEN]);
    h.absorb(rnd);
    h.absorb(mu);
    Shake256::new(&h).read(&mut rho_prime);

    // FIPS 204 expects about five attempts at most; this many fail with
    // negligible probability.
    let lanes = mask_lanes::<P>();
    let mut masks = [[0u8; MASK_BYTES]; 8];
    let mut accepted = false;
    let mut kappa = 0;
    while !accepted && kappa <= const { MAX_KAPPA - P::L } {
        let first = kappa % lanes;
        if first == 0 {
            squeeze_masks(&rho_prime, kappa as u16, lanes, &mut masks);
        }
        accepted = attempt::<P>(expanded, mu, &masks, first, scratch, signature);
        kappa += P::L;
    }
    match accepted {
        true => Ok(()),
        false => Err(Error::Fault),
    }
}

/// The attempt of signing's rejection-sampling loop whose masks are the `L` of
/// `masks` from `first`: writes the signature and returns true, unless the
/// attempt is rejected. `scratch` holds `y`, then its NTT, `w0`, and `w1`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < L or K, expanded holds K * L + L + 2 * K polynomials and scratch 2 * L + 2 * K, signature is signature_len bytes, and w1_packed holds K * W1_PACKED <= MAX_W1_PACKED"
)]
fn attempt<P: Params>(
    expanded: &[Poly],
    mu: &[u8; MU_LEN],
    masks: &[[u8; MASK_BYTES]; 8],
    first: usize,
    scratch: &mut [Poly],
    signature: &mut [u8],
) -> bool {
    let (k, l) = (P::K, P::L);
    let kl = k * l;
    unpack_masks::<P>(masks, first, &mut scratch[..l]);
    for i in 0..l {
        scratch[l + i] = scratch[i];
        low::mldsa_ntt(&mut scratch[l + i]);
    }
    let (y, w) = scratch.split_at_mut(2 * l);
    let (w0, w1) = w.split_at_mut(k);

    // w = A * y, split into high bits w1 and low bits w0.
    let mut w1_packed = [0u8; MAX_W1_PACKED];
    for i in 0..k {
        low::mldsa_pointwise_acc(&mut w0[i], &expanded[i * l..(i + 1) * l], &y[l..]);
        low::mldsa_intt(&mut w0[i]);
        low::mldsa_caddq(&mut w0[i]);
        decompose::<P>(&mut w1[i], &mut w0[i]);
        pack_w1::<P>(
            &mut w1_packed[i * P::W1_PACKED..(i + 1) * P::W1_PACKED],
            &w1[i],
        );
    }

    let mut c_tilde = [0u8; 64];
    let mut h = Shake256Sponge::new();
    h.absorb(mu);
    h.absorb(&w1_packed[..k * P::W1_PACKED]);
    Shake256::new(&h).read(&mut c_tilde[..P::CTILDE_LEN]);
    // Public even if this attempt is rejected, as in mldsa-native and aws-lc:
    // with H a random oracle and `w1` of high min-entropy, it reveals nothing
    // about the key (Dilithium's round 3 specification, section 5.5).
    low::ct::public_slice(&mut c_tilde);
    let mut c = sample_in_ball::<P>(&c_tilde[..P::CTILDE_LEN]);
    low::mldsa_ntt(&mut c);

    // z = y + c * s1, checked first, as FIPS 204 and mldsa-native order
    // it: an accepted z is uniform whatever c and the key are (Kiltz,
    // Lyubashevsky, and Schaffner 2017, Lemma 4.3), so the later checks,
    // functions of z, c, and t, may reveal their results, but no proof covers
    // revealing them for an attempt whose z is rejected. Which of z's
    // polynomials is rejected is public: each coefficient's chance of it does
    // not depend on the key (round 3, section 5.5).
    let mut tmp = Poly::ZERO;
    let mut accepted = true;
    for i in 0..l {
        low::mldsa_pointwise(&mut tmp, &c, &expanded[kl + i]);
        low::mldsa_intt(&mut tmp);
        add(&mut tmp, &y[i]);
        low::mldsa_reduce(&mut tmp);
        if rejected(low::mldsa_chknorm(
            &tmp,
            const { P::GAMMA1 - P::BETA } as u64,
        )) {
            accepted = false;
            break;
        }
        let at = P::CTILDE_LEN + i * P::Z_PACKED;
        pack_z::<P>(&mut signature[at..at + P::Z_PACKED], &tmp);
    }
    if !accepted {
        return false;
    }

    // r0 = w0 - c * s2, then w0 - c * s2 + c * t0 for the hints.
    for i in 0..k {
        low::mldsa_pointwise(&mut tmp, &c, &expanded[kl + l + i]);
        low::mldsa_intt(&mut tmp);
        sub(&mut w0[i], &tmp);
        low::mldsa_reduce(&mut w0[i]);
        if rejected(low::mldsa_chknorm(
            &w0[i],
            const { P::GAMMA2 - P::BETA } as u64,
        )) {
            accepted = false;
            break;
        }

        low::mldsa_pointwise(&mut tmp, &c, &expanded[kl + l + k + i]);
        low::mldsa_intt(&mut tmp);
        low::mldsa_reduce(&mut tmp);
        if rejected(low::mldsa_chknorm(&tmp, P::GAMMA2 as u64)) {
            accepted = false;
            break;
        }
        add(&mut w0[i], &tmp);
    }
    if !accepted {
        return false;
    }

    // Public before the hints' count is checked, as in mldsa-native and
    // aws-lc, since it can only reject an attempt whose z is accepted. By
    // Lemmas 4.2 and 4.3 `w1` is now the high bits of A * z - c * t, and `w0`
    // is A * z - c * t + c * t0 less those: functions of z, c, and t. The proof
    // gives the adversary `t0`, which FIPS 204 section 6.1 does not hold
    // secret.
    low::ct::public_slice(w0);
    low::ct::public_slice(w1);
    if !pack_hints::<P>(signature, w0, w1) {
        return false;
    }
    signature[..P::CTILDE_LEN].copy_from_slice(&c_tilde[..P::CTILDE_LEN]);
    low::ct::public_slice(signature);
    true
}

/// Declassifies a rejection test, as FIPS 204's security argument allows.
fn rejected(check: u64) -> bool {
    low::ct::into_public(check) != 0
}

/// FIPS 204's `ML-DSA.Verify_internal`: verifies `signature` over `mu` under
/// public key `pk`, whose expansion `expanded` keeps once built.
///
/// A signature refused by its length, its hints' encoding, or its `z`'s
/// norm is refused before it counts as a use of the key's expansion.
#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "pk is public_key_len bytes and signature signature_len, checked first, and a kept expansion holds K * L + K polynomials"
)]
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
    let mut z = [Poly::ZERO; MAX_L];
    if !unpack_signature_z::<P>(signature, &mut z[..P::L])
        || !hints_valid::<P>(&signature[const { P::CTILDE_LEN + P::L * P::Z_PACKED }..])
    {
        return Err(Error::BadSignature);
    }

    // A use that keeps nothing expands `A` as its rows are read, and transforms
    // `t1` a row at a time, as an unkept `t1 * 2^d` would only cost memory
    // traffic.
    match expanded.get_or_build(|| Some(expand_public::<P>(pk))) {
        Some(Some(kept)) => {
            verify_expanded::<P>(pk, VerifyExpansion::Kept(kept), mu, signature, &z)
        }
        _ => verify_streaming::<P>(pk, mu, signature, &z),
    }
}

/// Verifies without a cached public-key expansion. Keeping this frame out of
/// `verify_internal` means cache construction does not reserve its scratch.
#[expect(
    clippy::indexing_slicing,
    reason = "verify_internal checked that pk is public_key_len bytes, more than SEED_LEN"
)]
#[inline(never)]
fn verify_streaming<P: Params>(
    pk: &[u8],
    mu: &[u8; MU_LEN],
    signature: &[u8],
    z: &[Poly; MAX_L],
) -> Result<(), Error> {
    let mut rows = [Poly::ZERO; MAX_L];
    let mut rho = [0u8; SEED_LEN];
    rho.copy_from_slice(&pk[..SEED_LEN]);
    let mut buf = [[0u8; FIRST]; 8];
    verify_expanded::<P>(
        pk,
        VerifyExpansion::Streaming {
            rho: &rho,
            rows: &mut rows,
            buf: &mut buf,
        },
        mu,
        signature,
        z,
    )
}

/// Unpacks `signature`'s `z` into `z`, then into the NTT domain, unless a
/// coefficient's magnitude reaches `gamma1 - beta`: then it returns false.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < L = z.len(), and signature is signature_len bytes, holding L * Z_PACKED after c_tilde"
)]
fn unpack_signature_z<P: Params>(signature: &[u8], z: &mut [Poly]) -> bool {
    let mut out_of_range = 0;
    for i in 0..P::L {
        let at = P::CTILDE_LEN + i * P::Z_PACKED;
        unpack_z::<P>(&mut z[i], &signature[at..at + P::Z_PACKED]);
        out_of_range |= low::mldsa_chknorm(&z[i], const { P::GAMMA1 - P::BETA } as u64);
    }
    if out_of_range != 0 {
        return false;
    }
    ntt_all(z);
    true
}

/// Where [`verify_expanded`] reads `A` and `t1` from.
enum VerifyExpansion<'a> {
    /// The public key's expansion: `A`'s `K * L` entries, then `t1`'s `K`.
    Kept(&'a [Poly]),
    /// No expansion: each row expands `A` from `rho` into `rows`, `MAX_L`
    /// polynomials, by way of `buf`, and unpacks `t1` from the public key.
    Streaming {
        rho: &'a [u8; SEED_LEN],
        rows: &'a mut [Poly],
        buf: &'a mut [[u8; FIRST]; 8],
    },
}

/// Verification's arithmetic, once `signature`'s encoding is accepted: its
/// `z` is `z`, in the NTT domain.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < K, kept holds K * L + K polynomials, fill_row writes L <= MAX_L entries, pk is public_key_len bytes, signature signature_len, and w1_packed K * W1_PACKED <= MAX_W1_PACKED"
)]
fn verify_expanded<P: Params>(
    pk: &[u8],
    expansion: VerifyExpansion<'_>,
    mu: &[u8; MU_LEN],
    signature: &[u8],
    z: &[Poly; MAX_L],
) -> Result<(), Error> {
    let (k, l) = (P::K, P::L);
    let hints = &signature[const { P::CTILDE_LEN + P::L * P::Z_PACKED }..];
    let mut c = sample_in_ball::<P>(&signature[..P::CTILDE_LEN]);
    low::mldsa_ntt(&mut c);

    let mut w1_packed = [0u8; MAX_W1_PACKED];
    match expansion {
        VerifyExpansion::Kept(kept) => {
            let (mut w1, mut ct1) = (Poly::ZERO, Poly::ZERO);
            for i in 0..k {
                low::mldsa_pointwise_acc(&mut w1, &kept[i * l..(i + 1) * l], &z[..l]);
                finish_row::<P>(
                    &mut w1,
                    &mut ct1,
                    &kept[k * l + i],
                    &c,
                    &unpack_hints::<P>(hints, i),
                    &mut w1_packed[i * P::W1_PACKED..(i + 1) * P::W1_PACKED],
                );
            }
        }
        VerifyExpansion::Streaming { rho, rows, buf } => {
            let (mut w1, mut ct1) = (Poly::ZERO, Poly::ZERO);
            for i in 0..k {
                fill_row::<P>(rho, i * l, rows, buf);
                low::mldsa_pointwise_acc(&mut w1, &rows[..l], &z[..l]);
                let t1 = t1_hat(&pk[SEED_LEN + i * T1_PACKED..SEED_LEN + (i + 1) * T1_PACKED]);
                finish_row::<P>(
                    &mut w1,
                    &mut ct1,
                    &t1,
                    &c,
                    &unpack_hints::<P>(hints, i),
                    &mut w1_packed[i * P::W1_PACKED..(i + 1) * P::W1_PACKED],
                );
            }
        }
    }

    let mut c_tilde_prime = [0u8; 64];
    let mut h = Shake256Sponge::new();
    h.absorb(mu);
    h.absorb(&w1_packed[..k * P::W1_PACKED]);
    Shake256::new(&h).read(&mut c_tilde_prime[..P::CTILDE_LEN]);
    match low::ct_equal(&signature[..P::CTILDE_LEN], &c_tilde_prime[..P::CTILDE_LEN]) {
        true => Ok(()),
        false => Err(Error::BadSignature),
    }
}

/// Packs a row of `w1' = UseHint(h, A * z - c * t1 * 2^d)`, where `w1` is the
/// row of `A * z` and `ct1` scratch.
fn finish_row<P: Params>(
    w1: &mut Poly,
    ct1: &mut Poly,
    t1: &Poly,
    c: &Poly,
    hint: &Poly,
    packed: &mut [u8],
) {
    low::mldsa_pointwise(ct1, t1, c);
    sub(w1, ct1);
    low::mldsa_reduce(w1);
    low::mldsa_intt(w1);
    low::mldsa_caddq(w1);
    use_hint::<P>(w1, hint);
    pack_w1::<P>(packed, w1);
}

/// A public key's expansion from its encoding `pk`: `A`, then `t1 * 2^d`,
/// in the NTT domain.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < K, the expansion holds K * L + K polynomials, and verify_internal checked pk is public_key_len bytes"
)]
fn expand_public<P: Params>(pk: &[u8]) -> Box<[Poly]> {
    let kl = const { P::K * P::L };
    let mut expanded = alloc::vec![Poly::ZERO; public_expansion_len::<P>()].into_boxed_slice();
    let mut rho = [0u8; SEED_LEN];
    rho.copy_from_slice(&pk[..SEED_LEN]);
    expand_a::<P>(&rho, &mut expanded[..kl]);
    for i in 0..P::K {
        expanded[kl + i] = t1_hat(&pk[SEED_LEN + i * T1_PACKED..SEED_LEN + (i + 1) * T1_PACKED]);
    }
    expanded
}

/// `t1 * 2^d` in the NTT domain, from `t1`'s packed encoding.
#[expect(clippy::indexing_slicing, reason = "j < N, a polynomial's length")]
fn t1_hat(packed: &[u8]) -> Poly {
    let mut t1 = unpack_t1(packed);
    for j in 0..N {
        t1.0[j] <<= D;
    }
    low::mldsa_ntt(&mut t1);
    t1
}

#[expect(clippy::indexing_slicing, reason = "j < N, a polynomial's length")]
fn add(a: &mut Poly, b: &Poly) {
    for j in 0..N {
        a.0[j] = a.0[j].wrapping_add(b.0[j]);
    }
}

#[expect(clippy::indexing_slicing, reason = "j < N, a polynomial's length")]
fn sub(a: &mut Poly, b: &Poly) {
    for j in 0..N {
        a.0[j] = a.0[j].wrapping_sub(b.0[j]);
    }
}

fn decompose<P: Params>(a1: &mut Poly, a0: &mut Poly) {
    match P::GAMMA2 == (Q - 1) / 88 {
        true => low::mldsa_decompose_88(a1, a0),
        false => low::mldsa_decompose_32(a1, a0),
    }
}

fn use_hint<P: Params>(a: &mut Poly, h: &Poly) {
    match P::GAMMA2 == (Q - 1) / 88 {
        true => low::mldsa_poly_use_hint_88(a, h),
        false => low::mldsa_poly_use_hint_32(a, h),
    }
}

/// Packs the hints that move `w1` to the high bits of `w0 + w1 * 2 * gamma2`
/// into `signature`, returning false if there are more than `omega`. Its
/// inputs are public.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < K, j < N, and n < OMEGA at each index write, so every index is within signature's signature_len bytes; n <= K * N fits"
)]
fn pack_hints<P: Params>(signature: &mut [u8], w0: &[Poly], w1: &[Poly]) -> bool {
    let at = const { signature_len::<P>() - P::OMEGA - P::K };
    signature[at..].fill(0);
    let minus_gamma2 = const { -P::GAMMA2 };
    let mut n = 0;
    for i in 0..P::K {
        for j in 0..N {
            let (a0, a1) = (w0[i].0[j], w1[i].0[j]);
            if a0 > P::GAMMA2 || a0 < minus_gamma2 || (a0 == minus_gamma2 && a1 != 0) {
                if n < P::OMEGA {
                    signature[at + n] = j as u8;
                }
                n += 1;
            }
        }
        signature[at + P::OMEGA + i] = n as u8;
    }
    n <= P::OMEGA
}

/// Whether `hints` is an encoding FIPS 204's `HintBitUnpack` accepts: no
/// count falls or passes `omega`, each polynomial's indices strictly
/// increase, and the padding is zero.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "hints is OMEGA + K bytes and i < K, and old <= new <= OMEGA bound the indices read"
)]
fn hints_valid<P: Params>(hints: &[u8]) -> bool {
    let mut valid = true;
    let mut old = 0;
    for i in 0..P::K {
        let new = usize::from(hints[P::OMEGA + i]);
        if new < old || new > P::OMEGA {
            valid = false;
            break;
        }
        for j in old + 1..new {
            if hints[j - 1] >= hints[j] {
                valid = false;
            }
        }
        old = new;
    }
    if valid {
        for j in old..P::OMEGA {
            if hints[j] != 0 {
                valid = false;
            }
        }
    }
    valid
}

/// The `i`th polynomial's hints, from an encoding [`hints_valid`] accepts.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < K, so OMEGA + i < OMEGA + K, and the arm that subtracts has i >= 1"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "hints is OMEGA + K bytes whose counts hints_valid checked never fall or pass OMEGA, and a u8 index is below N = 256"
)]
fn unpack_hints<P: Params>(hints: &[u8], i: usize) -> Poly {
    let old = match i {
        0 => 0,
        _ => usize::from(hints[P::OMEGA + i - 1]),
    };
    let mut h = Poly::ZERO;
    for j in old..usize::from(hints[P::OMEGA + i]) {
        h.0[usize::from(hints[j])] = 1;
    }
    h
}

/// Whether each of `filled`'s sampled polynomials has all `N` coefficients.
#[expect(clippy::indexing_slicing, reason = "n < filled.len()")]
fn all_filled(filled: &[usize]) -> bool {
    let mut all = true;
    for n in 0..filled.len() {
        if filled[n] < N {
            all = false;
        }
    }
    all
}

/// ExpandA: the matrix `A` in the NTT domain, row by row, in the backend's
/// coefficient order.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "expand_batch returns at most K * L - done"
)]
fn expand_a<P: Params>(rho: &[u8; SEED_LEN], a: &mut [Poly]) {
    let total = const { P::K * P::L };
    let mut done = 0;
    while done < total {
        done += expand_batch::<P>(rho, done, a, done, 8);
    }
}

/// Keep the SHAKE output across rows, sampling only the current row into
/// polynomials. Every batch starts on a multiple of eight, even when a row
/// straddles two batches.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "first + j < K * L <= 56, j < L <= rows.len(), lane < 8"
)]
fn fill_row<P: Params>(
    rho: &[u8; SEED_LEN],
    first: usize,
    rows: &mut [Poly],
    buf: &mut [[u8; FIRST]; 8],
) {
    for j in 0..P::L {
        let index = first + j;
        let lane = index % 8;
        if lane == 0 {
            squeeze_batch::<P>(rho, index, 8, buf);
        }
        if low::mldsa_rej_uniform_vartime(&mut rows[j], 0, &buf[lane]) == N {
            low::mldsa_nttunpack(&mut rows[j]);
        } else {
            // If five blocks did not suffice, resample this public entry
            // alone, using the general loop until it fills.
            expand_one::<P>(rho, index, rows, j);
        }
    }
}

/// Expands entry `done` of `A` into `a[at]` from its own SHAKE stream. This is
/// `fill_row`'s fallback for a rare short lane, so its buffer holds one lane
/// rather than `expand_batch`'s eight.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done < K * L <= 56, so each index byte fits, seed has SEED_LEN + 2 bytes, and at < a.len()"
)]
fn expand_one<P: Params>(rho: &[u8; SEED_LEN], done: usize, a: &mut [Poly], at: usize) {
    let mut seed = [0u8; SEED_LEN + 2];
    seed[..SEED_LEN].copy_from_slice(rho);
    seed[SEED_LEN] = (done % P::L) as u8;
    seed[SEED_LEN + 1] = (done / P::L) as u8;
    let mut sponge = Shake128Sponge::new();
    sponge.absorb(&seed);
    // Whole blocks at a time, which need no buffered reader.
    let mut xof = sponge.finish();
    let mut buf = [0u8; FIRST];
    xof.squeeze(&mut buf);
    let mut filled = low::mldsa_rej_uniform_vartime(&mut a[at], 0, &buf);
    while filled < N {
        xof.squeeze(&mut buf);
        filled = low::mldsa_rej_uniform_vartime(&mut a[at], filled, &buf);
    }
    low::mldsa_nttunpack(&mut a[at]);
}

/// Expands up to `limit` entries (1 to 8) starting at entry `done` of `A`
/// into `a` at `at`, and returns how many.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done + n < K * L <= 56 for n < count, so each index byte fits, a has room for count from at, and n < 8, each array's length"
)]
fn expand_batch<P: Params>(
    rho: &[u8; SEED_LEN],
    done: usize,
    a: &mut [Poly],
    at: usize,
    limit: usize,
) -> usize {
    let mut buf = [[0u8; FIRST]; 8];
    let (count, mut xof) = squeeze_batch::<P>(rho, done, limit, &mut buf);
    let mut filled = [0; 8];
    for n in 0..count {
        filled[n] = low::mldsa_rej_uniform_vartime(&mut a[at + n], 0, &buf[n]);
    }
    while !all_filled(&filled[..count]) {
        let mut block = [[0u8; SHAKE_128_R_BYTES]; 8];
        xof.squeeze(&mut block);
        for n in 0..count {
            filled[n] = low::mldsa_rej_uniform_vartime(&mut a[at + n], filled[n], &block[n]);
        }
    }
    for n in 0..count {
        low::mldsa_nttunpack(&mut a[at + n]);
    }
    count
}

/// Squeeze the first five blocks for up to `limit` consecutive entries,
/// returning the lane count and state for any further blocks.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done < K * L <= 56, n < 8, limit is 1 or 8, and L is 4, 5 or 7"
)]
fn squeeze_batch<P: Params>(
    rho: &[u8; SEED_LEN],
    done: usize,
    limit: usize,
    buf: &mut [[u8; FIRST]; 8],
) -> (usize, Shake128x8) {
    let (l, total) = (P::L, const { P::K * P::L });
    let count = if total - done < limit {
        total - done
    } else {
        limit
    };
    let mut seeds = [[0u8; SEED_LEN + 2]; 8];
    for n in 0..8 {
        let index = if done + n < total {
            done + n
        } else {
            total - 1
        };
        seeds[n][..SEED_LEN].copy_from_slice(rho);
        seeds[n][SEED_LEN] = (index % l) as u8;
        seeds[n][SEED_LEN + 1] = (index / l) as u8;
    }
    let mut xof = Shake128x8::new(&seeds[..count]);
    xof.squeeze(buf);
    (count, xof)
}

/// ExpandS: the secret vectors `s1` and `s2`, in that order in `s`, from
/// `rho_prime`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done + n < K + L <= 15 = s.len() for n < count, and n < 8, each array's length"
)]
fn expand_s<P: Params>(rho_prime: &[u8; 64], s: &mut [Poly]) {
    // One block for eta = 2 and two for eta = 4 fill a polynomial with
    // overwhelming probability, as mldsa-native's AVX2 and Neon routines
    // expect.
    const BLOCK: usize = SHAKE_256_R_BYTES;
    let first = const { if P::ETA == 2 { BLOCK } else { 2 * BLOCK } };
    let total = const { P::K + P::L };
    let mut done = 0;
    while done < total {
        let count = if total - done < 8 { total - done } else { 8 };
        let mut seeds = [[0u8; 66]; 8];
        for n in 0..8 {
            seeds[n][..64].copy_from_slice(rho_prime);
            seeds[n][64..].copy_from_slice(&((done + n) as u16).to_le_bytes());
        }
        let mut xof = Shake256x8::new(&seeds[..count]);
        let mut buf = [[0u8; 2 * BLOCK]; 8];
        xof.squeeze(&mut buf);
        let mut filled = [0; 8];
        for n in 0..count {
            filled[n] = rej_eta::<P>(&mut s[done + n], 0, &buf[n][..first]);
        }
        // An eta = 2 polynomial continues from the second block squeezed.
        let mut extra = P::ETA == 2;
        while !all_filled(&filled[..count]) {
            let mut block = [[0u8; BLOCK]; 8];
            if extra {
                extra = false;
                for n in 0..8 {
                    block[n].copy_from_slice(&buf[n][BLOCK..]);
                }
            } else {
                xof.squeeze(&mut block);
            }
            for n in 0..count {
                if filled[n] < N {
                    filled[n] = rej_eta::<P>(&mut s[done + n], filled[n], &block[n]);
                }
            }
        }
        done += count;
    }
}

/// Rejection-samples `eta`-bounded coefficients from `buf` into
/// `poly[offset..]`, returning how many of `poly` are now written.
fn rej_eta<P: Params>(poly: &mut Poly, offset: usize, buf: &[u8]) -> usize {
    match P::ETA {
        2 => low::mldsa_rej_uniform_eta2_vartime(poly, offset, buf),
        _ => low::mldsa_rej_uniform_eta4_vartime(poly, offset, buf),
    }
}

/// The bytes squeezed for one mask polynomial, whole blocks that hold the
/// longest `Z_PACKED`.
const MASK_BYTES: usize = 5 * SHAKE_256_R_BYTES;

/// How many mask polynomials signing squeezes at a time, a multiple of `L`: one
/// attempt's, or two attempts' for ML-DSA-44 where eight sponges run together.
/// Signing makes over four attempts on average, so the second is seldom wasted.
fn mask_lanes<P: Params>() -> usize {
    const { assert!(P::L <= MAX_L) };
    if P::L == 4 && Shake256x8::eight_together() {
        8
    } else {
        P::L
    }
}

/// ExpandMask's SHAKE256 output, for the `lanes` nonces from `kappa`.
#[expect(
    clippy::indexing_slicing,
    reason = "n < 8, each array's length, and lanes <= 8"
)]
fn squeeze_masks(
    rho_prime: &[u8; 64],
    kappa: u16,
    lanes: usize,
    masks: &mut [[u8; MASK_BYTES]; 8],
) {
    let mut seeds = [[0u8; 66]; 8];
    for n in 0..8 {
        seeds[n][..64].copy_from_slice(rho_prime);
        seeds[n][64..].copy_from_slice(&kappa.wrapping_add(n as u16).to_le_bytes());
    }
    Shake256x8::new(&seeds[..lanes]).squeeze(masks);
}

/// The rest of ExpandMask: the mask `y` from the `L` of `masks` from `first`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "n < L, within y, and first + L <= 8, masks' length"
)]
fn unpack_masks<P: Params>(masks: &[[u8; MASK_BYTES]; 8], first: usize, y: &mut [Poly]) {
    for n in 0..P::L {
        unpack_z::<P>(&mut y[n], &masks[first + n][..P::Z_PACKED]);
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
fn sample_in_ball<P: Params>(c_tilde: &[u8]) -> Poly {
    let mut h = Shake256Sponge::new();
    h.absorb(c_tilde);
    let mut xof = Shake256::new(&h);
    let mut signs = [0u8; 8];
    xof.read(&mut signs);
    let mut signs = u64::from_le_bytes(signs);
    let mut c = Poly::ZERO;
    for i in const { N - P::TAU }..N {
        let mut j = [0u8];
        xof.read(&mut j);
        while usize::from(j[0]) > i {
            xof.read(&mut j);
        }
        let j = usize::from(j[0]);
        c.0[i] = c.0[j];
        c.0[j] = 1 - 2 * (signs & 1) as i32;
        signs >>= 1;
    }
    c
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 4 = 64, so 5 * i + 4 < T1_PACKED and 4 * i + 3 < N"
)]
fn pack_t1(a: &Poly) -> [u8; T1_PACKED] {
    let mut r = [0u8; T1_PACKED];
    for i in 0..N / 4 {
        let a = [a.0[4 * i], a.0[4 * i + 1], a.0[4 * i + 2], a.0[4 * i + 3]];
        r[5 * i] = a[0] as u8;
        r[5 * i + 1] = ((a[0] >> 8) | (a[1] << 2)) as u8;
        r[5 * i + 2] = ((a[1] >> 6) | (a[2] << 4)) as u8;
        r[5 * i + 3] = ((a[2] >> 4) | (a[3] << 6)) as u8;
        r[5 * i + 4] = (a[3] >> 2) as u8;
    }
    r
}

/// Unpacks `t1` from the first `T1_PACKED` bytes of `a`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 4 = 64, so 5 * i + 4 < T1_PACKED <= a.len() and 4 * i + 3 < N"
)]
fn unpack_t1(a: &[u8]) -> Poly {
    let mut r = Poly::ZERO;
    for i in 0..N / 4 {
        let a = [
            i32::from(a[5 * i]),
            i32::from(a[5 * i + 1]),
            i32::from(a[5 * i + 2]),
            i32::from(a[5 * i + 3]),
            i32::from(a[5 * i + 4]),
        ];
        r.0[4 * i] = (a[0] | (a[1] << 8)) & 0x3ff;
        r.0[4 * i + 1] = ((a[1] >> 2) | (a[2] << 6)) & 0x3ff;
        r.0[4 * i + 2] = ((a[2] >> 4) | (a[3] << 4)) & 0x3ff;
        r.0[4 * i + 3] = ((a[3] >> 6) | (a[4] << 2)) & 0x3ff;
    }
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 8 = 32, so 13 * i + 12 < T0_PACKED and 8 * i + 7 < N"
)]
fn pack_t0(a: &Poly) -> [u8; T0_PACKED] {
    let mut r = [0u8; T0_PACKED];
    for i in 0..N / 8 {
        let mut t = [0u32; 8];
        for j in 0..8 {
            t[j] = (1i32 << (D - 1)).wrapping_sub(a.0[8 * i + j]) as u32;
        }
        r[13 * i] = t[0] as u8;
        r[13 * i + 1] = ((t[0] >> 8) | (t[1] << 5)) as u8;
        r[13 * i + 2] = (t[1] >> 3) as u8;
        r[13 * i + 3] = ((t[1] >> 11) | (t[2] << 2)) as u8;
        r[13 * i + 4] = ((t[2] >> 6) | (t[3] << 7)) as u8;
        r[13 * i + 5] = (t[3] >> 1) as u8;
        r[13 * i + 6] = ((t[3] >> 9) | (t[4] << 4)) as u8;
        r[13 * i + 7] = (t[4] >> 4) as u8;
        r[13 * i + 8] = ((t[4] >> 12) | (t[5] << 1)) as u8;
        r[13 * i + 9] = ((t[5] >> 7) | (t[6] << 6)) as u8;
        r[13 * i + 10] = (t[6] >> 2) as u8;
        r[13 * i + 11] = ((t[6] >> 10) | (t[7] << 3)) as u8;
        r[13 * i + 12] = (t[7] >> 5) as u8;
    }
    r
}

/// Packs `eta`-bounded `a` into `r`, `ETA_PACKED` bytes.
fn pack_eta<P: Params>(r: &mut [u8], a: &Poly) {
    match P::ETA {
        2 => r.copy_from_slice(&pack_eta2(a)),
        _ => r.copy_from_slice(&pack_eta4(a)),
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 8 = 32, so 3 * i + 2 < 96 and 8 * i + 7 < N"
)]
fn pack_eta2(a: &Poly) -> [u8; 96] {
    let mut r = [0u8; 96];
    for i in 0..N / 8 {
        let mut t = [0u8; 8];
        for j in 0..8 {
            t[j] = 2i32.wrapping_sub(a.0[8 * i + j]) as u8;
        }
        r[3 * i] = t[0] | (t[1] << 3) | (t[2] << 6);
        r[3 * i + 1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7);
        r[3 * i + 2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5);
    }
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 2 = 128, so 2 * i + 1 < N"
)]
fn pack_eta4(a: &Poly) -> [u8; 128] {
    let mut r = [0u8; 128];
    for i in 0..N / 2 {
        r[i] =
            4i32.wrapping_sub(a.0[2 * i]) as u8 | ((4i32.wrapping_sub(a.0[2 * i + 1]) as u8) << 4);
    }
    r
}

/// Unpacks `eta`-bounded coefficients from `ETA_PACKED` bytes. An out-of-range
/// field unpacks to a coefficient outside `[-eta, eta]`, which callers check
/// for.
fn unpack_eta<P: Params>(r: &mut Poly, a: &[u8]) {
    *r = match P::ETA {
        2 => unpack_eta2(a),
        _ => unpack_eta4(a),
    };
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 8 = 32, so 3 * i + 2 < 96 <= a.len() and 8 * i + 7 < N"
)]
fn unpack_eta2(a: &[u8]) -> Poly {
    let mut r = Poly::ZERO;
    for i in 0..N / 8 {
        let a = [
            i32::from(a[3 * i]),
            i32::from(a[3 * i + 1]),
            i32::from(a[3 * i + 2]),
        ];
        let t = [
            a[0] & 7,
            (a[0] >> 3) & 7,
            ((a[0] >> 6) | (a[1] << 2)) & 7,
            (a[1] >> 1) & 7,
            (a[1] >> 4) & 7,
            ((a[1] >> 7) | (a[2] << 1)) & 7,
            (a[2] >> 2) & 7,
            (a[2] >> 5) & 7,
        ];
        for j in 0..8 {
            r.0[8 * i + j] = 2i32.wrapping_sub(t[j]);
        }
    }
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 2 = 128 <= a.len(), so 2 * i + 1 < N"
)]
fn unpack_eta4(a: &[u8]) -> Poly {
    let mut r = Poly::ZERO;
    for i in 0..N / 2 {
        r.0[2 * i] = 4i32.wrapping_sub(i32::from(a[i] & 0x0f));
        r.0[2 * i + 1] = 4i32.wrapping_sub(i32::from(a[i] >> 4));
    }
    r
}

/// Packs `z`, with coefficients in `(-gamma1, gamma1]`, into `r`,
/// `Z_PACKED` bytes.
fn pack_z<P: Params>(r: &mut [u8], a: &Poly) {
    match P::GAMMA1_BITS {
        17 => r.copy_from_slice(&pack_z17(a)),
        _ => r.copy_from_slice(&pack_z19(a)),
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 4 = 64, so 9 * i + 8 < 576 and 4 * i + 3 < N"
)]
fn pack_z17(a: &Poly) -> [u8; 576] {
    const GAMMA1: i32 = 1 << 17;
    let mut r = [0u8; 576];
    for i in 0..N / 4 {
        let mut t = [0u32; 4];
        for j in 0..4 {
            t[j] = GAMMA1.wrapping_sub(a.0[4 * i + j]) as u32;
        }
        r[9 * i] = t[0] as u8;
        r[9 * i + 1] = (t[0] >> 8) as u8;
        r[9 * i + 2] = ((t[0] >> 16) | (t[1] << 2)) as u8;
        r[9 * i + 3] = (t[1] >> 6) as u8;
        r[9 * i + 4] = ((t[1] >> 14) | (t[2] << 4)) as u8;
        r[9 * i + 5] = (t[2] >> 4) as u8;
        r[9 * i + 6] = ((t[2] >> 12) | (t[3] << 6)) as u8;
        r[9 * i + 7] = (t[3] >> 2) as u8;
        r[9 * i + 8] = (t[3] >> 10) as u8;
    }
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 2 = 128, so 5 * i + 4 < 640 and 2 * i + 1 < N"
)]
fn pack_z19(a: &Poly) -> [u8; 640] {
    const GAMMA1: i32 = 1 << 19;
    let mut r = [0u8; 640];
    for i in 0..N / 2 {
        let t = [
            GAMMA1.wrapping_sub(a.0[2 * i]) as u32,
            GAMMA1.wrapping_sub(a.0[2 * i + 1]) as u32,
        ];
        r[5 * i] = t[0] as u8;
        r[5 * i + 1] = (t[0] >> 8) as u8;
        r[5 * i + 2] = ((t[0] >> 16) | (t[1] << 4)) as u8;
        r[5 * i + 3] = (t[1] >> 4) as u8;
        r[5 * i + 4] = (t[1] >> 12) as u8;
    }
    r
}

#[expect(clippy::expect_used, reason = "a is Z_PACKED bytes")]
fn unpack_z<P: Params>(r: &mut Poly, a: &[u8]) {
    match P::GAMMA1_BITS {
        17 => low::mldsa_polyz_unpack_17(r, a.try_into().expect("a is Z_PACKED bytes")),
        _ => low::mldsa_polyz_unpack_19(r, a.try_into().expect("a is Z_PACKED bytes")),
    }
}

/// Packs `w1` into `r`, `W1_PACKED` bytes.
fn pack_w1<P: Params>(r: &mut [u8], a: &Poly) {
    match P::W1_PACKED {
        192 => r.copy_from_slice(&pack_w1_88(a)),
        _ => r.copy_from_slice(&pack_w1_32(a)),
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 4 = 64, so 3 * i + 2 < 192 and 4 * i + 3 < N"
)]
fn pack_w1_88(a: &Poly) -> [u8; 192] {
    let mut r = [0u8; 192];
    for i in 0..N / 4 {
        let a = [a.0[4 * i], a.0[4 * i + 1], a.0[4 * i + 2], a.0[4 * i + 3]];
        r[3 * i] = (a[0] | (a[1] << 6)) as u8;
        r[3 * i + 1] = ((a[1] >> 2) | (a[2] << 4)) as u8;
        r[3 * i + 2] = ((a[2] >> 4) | (a[3] << 2)) as u8;
    }
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < N / 2 = 128, so 2 * i + 1 < N"
)]
fn pack_w1_32(a: &Poly) -> [u8; 128] {
    let mut r = [0u8; 128];
    for i in 0..N / 2 {
        r[i] = (a.0[2 * i] | (a.0[2 * i + 1] << 4)) as u8;
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::{Acvp, ExpectedResult, acvp, wycheproof_groups};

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

    /// Signing leaves its polynomials, 30 KiB for the largest set, on the heap,
    /// so it fits in a 48 KiB stack.
    #[test]
    // wasm32-wasip2 cannot spawn threads.
    #[cfg(not(target_family = "wasm"))]
    fn signing_fits_a_small_stack() {
        const STACK: usize = 48 * 1024;
        // A thread's least stack is 128 KiB on some targets, such as AArch64
        // glibc, and std rounds a smaller request up to it. So take more, and
        // hold all but `STACK` of it while signing.
        const HELD: usize = 128 * 1024;
        type Signed = Result<<MlDsa87 as Params>::Signature, Error>;
        #[inline(never)]
        fn sign_below(key: &KeyPair<MlDsa87>, signed: &mut Signed) {
            let held = [0u8; HELD];
            core::hint::black_box(&held);
            *signed = key.sign(b"", b"message");
            core::hint::black_box(&held);
        }
        let (key, public_key) = KeyPair::<MlDsa87>::from_seed(&[7; SEED_LEN]);
        // Written in place: an unoptimized build copies what a thread returns
        // through several of its frames.
        let mut signed = Err(Error::BadSignature);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(HELD + STACK)
                .spawn_scoped(s, || sign_below(&key, &mut signed))
                .unwrap();
        });
        let signature = signed.unwrap();
        public_key.verify(b"", b"message", &signature).unwrap();
    }

    #[test]
    fn acvp_key_gen() {
        fn check<P: Operations>(test: &serde_json::Value) {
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
        fn check<P: Operations>(group: &serde_json::Value, test: &serde_json::Value) {
            let (key, public_key) = KeyPair::<P>::from_secret_key(&test.hex("sk")).unwrap();
            assert_eq!(public_key.as_ref(), test.hex("pk"));
            let rnd = match group.flag("deterministic") {
                true => [0; RND_LEN],
                false => test.hex("rnd").try_into().unwrap(),
            };
            let mu = acvp_mu(group, test, &key.tr());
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
        fn check<P: Operations>(group: &serde_json::Value, test: &serde_json::Value) {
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
    // rather than in `tests/it/wycheproof.rs`.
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
        result: ExpectedResult,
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
    fn wycheproof_sign<P: Operations>(name: &str, load: fn(&WycheproofGroup) -> Loaded<P>) {
        for group in wycheproof_groups::<WycheproofGroup>(name) {
            let (key, loaded_public_key) = match load(&group) {
                Ok(loaded) => loaded,
                Err(_) => {
                    for test in &group.tests {
                        assert_eq!(test.result, ExpectedResult::Invalid, "tcId {}", test.id);
                    }
                    continue;
                }
            };
            let public_key = hex::decode(group.public_key.as_ref().unwrap()).unwrap();
            assert_eq!(loaded_public_key.as_ref(), public_key);
            // `tr` is the public key's hash, though a loaded private key's
            // copy is marked secret.
            let tr = low::ct::into_public(key.tr());
            // One expansion for the group, as a loaded public key keeps.
            let expansion = low::ReuseCache::new();
            for test in &group.tests {
                let Some(mu) = test.mu(&tr) else {
                    assert_eq!(test.result, ExpectedResult::Invalid, "tcId {}", test.id);
                    continue;
                };
                assert_eq!(test.result, ExpectedResult::Valid, "tcId {}", test.id);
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

    fn wycheproof_verify<P: Operations>(name: &str) {
        for group in wycheproof_groups::<WycheproofGroup>(name) {
            let pk = &hex::decode(group.public_key.as_ref().unwrap()).unwrap();
            // One key for the group, so its tests after the second, which
            // keeps the expansion, verify with the kept one.
            let key = VerifyingKey::new(tr(pk));
            for test in &group.tests {
                let result = key.verify::<P>(pk, &test.ctx, &test.msg, &test.sig);
                assert_eq!(
                    result.is_ok(),
                    test.result == ExpectedResult::Valid,
                    "tcId {}",
                    test.id
                );
                // The message hashed in pieces verifies as it does whole.
                let streamed = MuHasher::new(&key.tr, &test.ctx).and_then(|mut hasher| {
                    for chunk in test.msg.chunks(7) {
                        hasher.update(chunk);
                    }
                    key.verify_hashed::<P>(pk, &hasher, &test.sig)
                });
                assert_eq!(streamed.is_ok(), result.is_ok(), "tcId {}", test.id);
            }
        }
    }

    #[test]
    fn wycheproof() {
        fn check<P: Operations>([seed, noseed, verify]: [&str; 3]) {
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
    // `admin/ct-sde`: valgrind decodes no AVX-512. ML-DSA-44's two attempts
    // fill the eight lanes, ML-DSA-65's five polynomials leave three unused,
    // and ML-DSA-87's seven one.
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
        let mut masks = [[0u8; MASK_BYTES]; 8];
        ct_sde::traced(|| {
            squeeze_masks(&rho_prime, 0, 8, &mut masks);
            unpack_masks::<MlDsa44>(&masks, 0, &mut y[..4]);
            unpack_masks::<MlDsa44>(&masks, 4, &mut y[..4]);
        });
        ct_sde::traced(|| {
            squeeze_masks(&rho_prime, 0, 5, &mut masks);
            unpack_masks::<MlDsa65>(&masks, 0, &mut y[..5]);
        });
        ct_sde::traced(|| {
            squeeze_masks(&rho_prime, 7, 7, &mut masks);
            unpack_masks::<MlDsa87>(&masks, 0, &mut y);
        });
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
        fn check<P: Operations>() {
            let (key, public_key) = KeyPair::<P>::generate().unwrap();
            let pk = public_key.as_ref();
            let tr = tr(pk);
            assert_eq!(tr, key.tr());
            let signature = key.sign(b"context", b"message").unwrap();
            let verifying = VerifyingKey::new(tr);
            let verify = |context: &[u8], message: &[u8]| {
                verifying.verify::<P>(pk, context, message, signature.as_ref())
            };
            // The first verification keeps no expansion and the second
            // keeps its own, both failing; the kept one then verifies.
            assert_eq!(verify(b"", b"message"), Err(Error::BadSignature));
            assert_eq!(verify(b"context", b"massage"), Err(Error::BadSignature));
            #[cfg(target_has_atomic = "32")]
            assert!(verifying.expanded.get_or_build(|| unreachable!()).is_some());
            verify(b"context", b"message").unwrap();
            assert_eq!(verify(b"context", b"massage"), Err(Error::BadSignature));
            assert_eq!(
                key.sign(&[0; 256], b"message").err(),
                Some(Error::WrongLength)
            );

            // A message hashed in pieces, across the rate's block bounds,
            // signs and verifies as it does whole.
            let message = [0x5a; 3 * SHAKE_256_R_BYTES + 1];
            let mut hasher = MuHasher::new(&public_key.key.tr, b"context").unwrap();
            for chunk in message.chunks(SHAKE_256_R_BYTES - 1) {
                hasher.update(chunk);
            }
            assert_eq!(hasher.finish(), mu(&tr, b"context", &message).unwrap());
            let streamed = key.sign_hashed(&hasher).unwrap();
            verifying
                .verify::<P>(pk, b"context", &message, streamed.as_ref())
                .unwrap();
            public_key
                .verify_hashed(&hasher, streamed.as_ref())
                .unwrap();
            assert_eq!(
                MuHasher::new(&public_key.key.tr, &[0; 256]).err(),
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

    // The portable backend's ML-DSA, for `admin/ct-qemu`. Signing rejects
    // attempts by their secret-dependent norms, which FIPS 204 lets it
    // reveal, so the runs' traces part at the first verdict they differ on:
    // this traces the constant-time steps instead. Recomputing a public key
    // from a private key fixed but for its secret vectors, which the other
    // run takes from another key, so the key checks out in one run and not
    // the other: its `rho`, and so the public matrix the key expands, stays
    // fixed. Then an attempt's arithmetic on its secret mask, up to the norm
    // check, which runs but whose verdict is left unread.
    #[cfg(rind_backend = "portable")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_mldsa() {
        use crate::low::ct_qemu;

        fn check<P: Operations>() {
            let (key, _) = KeyPair::<P>::from_seed(&[0x5a; SEED_LEN]);
            let mut sk = key.secret_key().clone();
            // Built in both runs, so each lays out the heap alike.
            let seed = ct_qemu::seed().to_le_bytes();
            let (other, _) = KeyPair::<P>::from_seed(&core::array::from_fn(|i| seed[i % 8]));
            if !ct_qemu::extreme() {
                sk.as_mut()[SK_S..].copy_from_slice(&other.secret_key().as_ref()[SK_S..]);
            }
            let rho_prime: [u8; 64] = ct_qemu::bytes();
            let c = sample_in_ball::<P>(&[7; 64][..P::CTILDE_LEN]);

            let mut pk = P::PublicKey::zeroed();
            let mut expanded = Polys::new(secret_expansion_len::<P>());
            ct_qemu::traced(|| {
                public_key_from_secret::<P>(sk.as_ref(), pk.as_mut(), expanded.polys_mut())
            });

            let (k, l) = (P::K, P::L);
            let expanded = expanded.polys();
            let mut scratch = [Poly::ZERO; 2 * MAX_L + 1];
            let mut packed = [0u8; 640];
            let mut masks = [[0u8; MASK_BYTES]; 8];
            let norm = ct_qemu::traced(|| {
                let (y, rest) = scratch.split_at_mut(MAX_L);
                let (y_hat, tmp) = rest.split_at_mut(MAX_L);
                let tmp = &mut tmp[0];
                squeeze_masks(&rho_prime, 0, l, &mut masks);
                unpack_masks::<P>(&masks, 0, y);
                let mut norm = 0;
                for i in 0..l {
                    y_hat[i] = y[i];
                    low::mldsa_ntt(&mut y_hat[i]);
                    low::mldsa_pointwise(tmp, &c, &expanded[k * l + i]);
                    low::mldsa_intt(tmp);
                    add(tmp, &y[i]);
                    low::mldsa_reduce(tmp);
                    norm |= low::mldsa_chknorm(tmp, const { P::GAMMA1 - P::BETA } as u64);
                    pack_z::<P>(&mut packed[..P::Z_PACKED], tmp);
                }
                let (mut w1, mut w0) = (Poly::ZERO, Poly::ZERO);
                low::mldsa_pointwise_acc(&mut w0, &expanded[..l], &y_hat[..l]);
                low::mldsa_intt(&mut w0);
                low::mldsa_caddq(&mut w0);
                decompose::<P>(&mut w1, &mut w0);
                pack_w1::<P>(&mut packed[..P::W1_PACKED], &w1);
                norm
            });
            core::hint::black_box((norm, packed));
        }

        check::<MlDsa44>();
        check::<MlDsa65>();
        check::<MlDsa87>();
    }

    // The secret steps `ct_qemu_mldsa` leaves out. Key generation's: ExpandS's
    // hash, and sampling and packing `s1` and `s2`, on buffers whose rejected
    // nibbles, which FIPS 204 lets it reveal, stand at the same places in both
    // runs. Signing's: the hash that makes `rho'`, and an accepted `z`'s
    // checks of `c * s2` and `c * t0`, whose verdicts are left unread.
    #[cfg(rind_backend = "portable")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_mldsa_steps() {
        use crate::low::ct_qemu;

        fn check<P: Operations>() {
            let secret: [u8; 64] = ct_qemu::bytes();
            // Accepted nibbles, each another coefficient in the other run, and
            // the smallest or largest rejected one, where there are two.
            let bound = if P::ETA == 2 { 15 } else { 9 };
            let nibble = |i: usize| {
                let shift = if ct_qemu::extreme() { 0 } else { 1 + i % 3 };
                match i % 7 {
                    0 if ct_qemu::extreme() => 15,
                    0 => bound as u8,
                    _ => ((i * i + shift) % bound) as u8,
                }
            };
            let buf: [u8; 2 * SHAKE_256_R_BYTES] =
                core::array::from_fn(|i| nibble(2 * i) | nibble(2 * i + 1) << 4);
            let mut packed = [0u8; 128];
            let s = ct_qemu::traced(|| {
                let mut seed = [0u8; 66];
                seed[..64].copy_from_slice(&secret);
                let mut xof = Shake256x8::new(&[seed; 8]);
                let mut squeezed = [[0u8; 2 * SHAKE_256_R_BYTES]; 8];
                xof.squeeze(&mut squeezed);
                core::hint::black_box(squeezed);

                let mut s = Poly::ZERO;
                assert_eq!(rej_eta::<P>(&mut s, 0, &buf), N);
                pack_eta::<P>(&mut packed[..P::ETA_PACKED], &s);
                s
            });

            let c = sample_in_ball::<P>(&[7; 64][..P::CTILDE_LEN]);
            let norm = ct_qemu::traced(|| {
                let mut h = Shake256Sponge::new();
                h.absorb(&secret[..SEED_LEN]);
                h.absorb(&secret[SEED_LEN..]);
                h.absorb(&[3; MU_LEN]);
                let mut rho_prime = [0u8; 64];
                Shake256::new(&h).read(&mut rho_prime);
                let mut y = [Poly::ZERO; MAX_L];
                let mut masks = [[0u8; MASK_BYTES]; 8];
                squeeze_masks(&rho_prime, 0, P::L, &mut masks);
                unpack_masks::<P>(&masks, 0, &mut y[..P::L]);

                let [w0, ..] = &mut y;
                let (mut s_hat, mut tmp) = (s, Poly::ZERO);
                low::mldsa_ntt(&mut s_hat);
                low::mldsa_pointwise(&mut tmp, &c, &s_hat);
                low::mldsa_intt(&mut tmp);
                sub(w0, &tmp);
                low::mldsa_reduce(w0);
                let mut norm = low::mldsa_chknorm(w0, const { P::GAMMA2 - P::BETA } as u64);
                low::mldsa_reduce(&mut tmp);
                norm |= low::mldsa_chknorm(&tmp, P::GAMMA2 as u64);
                add(w0, &tmp);
                norm
            });
            core::hint::black_box((norm, packed));
        }

        check::<MlDsa44>();
        check::<MlDsa65>();
        check::<MlDsa87>();
    }
}

#[cfg(test)]
mod test;
