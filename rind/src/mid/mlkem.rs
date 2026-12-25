// Written for Graviola by Joe Birr-Pixton, 2026.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ML-KEM as standardised by FIPS-203, at each of its parameter sets.

// The loops here count indices, rather than zip iterators or call closures,
// since their proof is about Aeneas's translation, which takes neither.
#![allow(
    clippy::needless_range_loop,
    reason = "Aeneas translates no iterator adapter"
)]

use alloc::boxed::Box;
use core::fmt;
use core::marker::PhantomData;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::{
    low::{MlkemPoly as Poly, ct_copy, ct_equal_word, ct_select_i16},
    mid::{
        rng::{RandomSource, SystemRandom},
        sha3,
    },
};

mod sample_ntt;

/// ML-KEM-512, as standardised by FIPS-203.
#[derive(Debug)]
pub enum MlKem512 {}

/// ML-KEM-768, as standardised by FIPS-203.
#[derive(Debug)]
pub enum MlKem768 {}

/// ML-KEM-1024, as standardised by FIPS-203.
#[derive(Debug)]
pub enum MlKem1024 {}

/// A FIPS-203 parameter set: its rank `K`, noise `ETA1`, and compression
/// widths `DU` and `DV`, with the arrays they size, which stable Rust cannot
/// compute from the constants.
///
/// Its bounds, like [`FixedArray`]'s, let a generic caller rely on the auto
/// traits every key and ciphertext has.
pub trait Params:
    fmt::Debug + Sized + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static
{
    #[doc(hidden)]
    const K: usize;
    #[doc(hidden)]
    const ETA1: usize;
    #[doc(hidden)]
    const DU: usize;
    #[doc(hidden)]
    const DV: usize;
    /// `K` polynomials.
    #[doc(hidden)]
    type Vector: Vector;
    /// `K * K` polynomials, row by row.
    #[doc(hidden)]
    type Matrix: FixedArray<Poly>;
    /// An encoded encapsulation key: `384 * K + 32` bytes.
    #[doc(hidden)]
    type EncapKeyBytes: FixedArray<u8>;
    /// A ciphertext: `32 * (DU * K + DV)` bytes.
    #[doc(hidden)]
    type CiphertextBytes: FixedArray<u8>;
    /// An expanded decapsulation key: `768 * K + 96` bytes.
    #[doc(hidden)]
    type DecapKeyBytes: FixedArray<u8>;
    /// FIPS-203's name for the set.
    #[cfg(test)]
    const NAME: &'static str;

    // The algorithms at this parameter set. As methods of each set's impl,
    // they compile in rind, not in each generic caller, so `admin/ct-vartime`
    // sees them, and the MXCSR mitigation they hold, from what rind exports.
    // Each takes an `Internal`, which only rind can make.
    #[doc(hidden)]
    fn keygen(_: Internal, seed: &[u8; 64]) -> DecapKey<Self>;
    #[doc(hidden)]
    fn decaps(
        _: Internal,
        key: &DecapKey<Self>,
        ek: &EncapKey<Self>,
        c: &Ciphertext<Self>,
    ) -> SharedSecret;
    #[doc(hidden)]
    fn parse(_: Internal, input: &Self::EncapKeyBytes) -> Result<EncapKey<Self>, Error>;
    #[doc(hidden)]
    fn parse_decap_key(_: Internal, dk: &Self::DecapKeyBytes) -> Result<DecapKey<Self>, Error>;
    #[doc(hidden)]
    fn encaps(_: Internal, key: &EncapKey<Self>, m: Message) -> (SharedSecret, Ciphertext<Self>);
}

/// Proof that a call to a [`Params`] method comes from rind: no other crate
/// can make one, though a generic caller can name the methods.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Internal(());

// Each set's `Params` methods, each holding Intel's MXCSR mitigation over the
// arithmetic it runs.
macro_rules! algorithms {
    () => {
        #[inline(never)]
        fn keygen(_: Internal, seed: &[u8; 64]) -> DecapKey<Self> {
            let _mcdt = low::Mcdt::enter();
            DecapKey::keygen_mitigated(seed)
        }

        #[inline(never)]
        fn decaps(
            _: Internal,
            key: &DecapKey<Self>,
            ek: &EncapKey<Self>,
            c: &Ciphertext<Self>,
        ) -> SharedSecret {
            let _mcdt = low::Mcdt::enter();
            key.decaps_mitigated(ek, c)
        }

        #[inline(never)]
        fn parse(_: Internal, input: &Self::EncapKeyBytes) -> Result<EncapKey<Self>, Error> {
            let _mcdt = low::Mcdt::enter();
            EncapKey::parse_mitigated(input)
        }

        #[inline(never)]
        fn parse_decap_key(_: Internal, dk: &Self::DecapKeyBytes) -> Result<DecapKey<Self>, Error> {
            let _mcdt = low::Mcdt::enter();
            DecapKey::parse_mitigated(dk)
        }

        #[inline(never)]
        fn encaps(
            _: Internal,
            key: &EncapKey<Self>,
            m: Message,
        ) -> (SharedSecret, Ciphertext<Self>) {
            let _mcdt = low::Mcdt::enter();
            key.encaps_mitigated(m)
        }
    };
}

impl Params for MlKem512 {
    const K: usize = 2;
    const ETA1: usize = 3;
    const DU: usize = 10;
    const DV: usize = 4;
    type Vector = [Poly; 2];
    type Matrix = [Poly; 4];
    type EncapKeyBytes = [u8; 800];
    type CiphertextBytes = [u8; 768];
    type DecapKeyBytes = [u8; 1632];
    #[cfg(test)]
    const NAME: &'static str = "ML-KEM-512";
    algorithms!();
}

impl Params for MlKem768 {
    const K: usize = 3;
    const ETA1: usize = 2;
    const DU: usize = 10;
    const DV: usize = 4;
    type Vector = [Poly; 3];
    type Matrix = [Poly; 9];
    type EncapKeyBytes = [u8; 1184];
    type CiphertextBytes = [u8; 1088];
    type DecapKeyBytes = [u8; 2400];
    #[cfg(test)]
    const NAME: &'static str = "ML-KEM-768";
    algorithms!();
}

impl Params for MlKem1024 {
    const K: usize = 4;
    const ETA1: usize = 2;
    const DU: usize = 11;
    const DV: usize = 5;
    type Vector = [Poly; 4];
    type Matrix = [Poly; 16];
    type EncapKeyBytes = [u8; 1568];
    type CiphertextBytes = [u8; 1568];
    type DecapKeyBytes = [u8; 3168];
    #[cfg(test)]
    const NAME: &'static str = "ML-KEM-1024";
    algorithms!();
}

/// A fixed-size array, of a length a [`Params`] picks.
pub trait FixedArray<T>:
    Clone
    + fmt::Debug
    + AsRef<[T]>
    + AsMut<[T]>
    + Send
    + Sync
    + Unpin
    + UnwindSafe
    + RefUnwindSafe
    + 'static
{
    /// Every element `value`.
    #[doc(hidden)]
    fn filled(value: T) -> Self;

    /// `slice`, if it is this array's length.
    #[doc(hidden)]
    fn from_slice(slice: &[T]) -> Option<Self>;
}

impl<T, const L: usize> FixedArray<T> for [T; L]
where
    T: Copy + fmt::Debug + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static,
{
    fn filled(value: T) -> Self {
        [value; L]
    }

    fn from_slice(slice: &[T]) -> Option<Self> {
        slice.try_into().ok()
    }
}

/// `K` polynomials, with the arrays of their mulcaches and encodings.
pub trait Vector: FixedArray<Poly> {
    /// `K` mulcaches.
    #[doc(hidden)]
    type MulCache: FixedArray<low::MlkemMulCache>;
    /// `K` encoded polynomials.
    #[doc(hidden)]
    type Encoded: FixedArray<[u8; 384]>;
}

impl Vector for [Poly; 2] {
    type MulCache = [low::MlkemMulCache; 2];
    type Encoded = [[u8; 384]; 2];
}

impl Vector for [Poly; 3] {
    type MulCache = [low::MlkemMulCache; 3];
    type Encoded = [[u8; 384]; 3];
}

impl Vector for [Poly; 4] {
    type MulCache = [low::MlkemMulCache; 4];
    type Encoded = [[u8; 384]; 4];
}

/// A parameter set's `K` encoded polynomials.
type Encoded<P> = <<P as Params>::Vector as Vector>::Encoded;

/// pyca/verified-garbage's encapsulation, for ML-KEM-768 where it runs.
///
/// It measured faster than rind's at every tier it runs on, parsing the key
/// included: see `low::mlkem768_vg`.
fn vg_encaps<P: Params>() -> Option<low::mlkem768_vg::Encaps> {
    match P::K {
        3 => low::mlkem768_vg::Encaps::check(),
        _ => None,
    }
}

/// pyca/verified-garbage's key generation and decapsulation, for ML-KEM-768
/// where they run.
fn vg_key_pair<P: Params>() -> Option<low::mlkem768_vg::KeyPair> {
    match P::K {
        3 => low::mlkem768_vg::KeyPair::check(),
        _ => None,
    }
}

/// `bytes` as the array of ML-KEM-768's size that VG's routines take, which
/// it is whenever [`vg_encaps`] or [`vg_key_pair`] gave a routine.
fn vg_array<const L: usize>(bytes: &[u8]) -> &[u8; L] {
    bytes
        .try_into()
        .expect("only ML-KEM-768 runs VG's routines")
}

/// A VG routine's result, or `None`, as when the routine reached its
/// `SampleNTT` bound, in a test that forces rind's fallback.
fn vg_ran<T>(result: Option<T>) -> Option<T> {
    #[cfg(test)]
    if tests::FORCE_FALLBACK.get() {
        return None;
    }
    result
}

/// An ML-KEM decapsulation key: the fields of FIPS 203's encoding,
/// `dkPKE || ek || H(ek) || z`.
///
/// One from rind's key generation decapsulates with rind's arithmetic, and
/// its encapsulation key holds its decoded form, until
/// [`Self::split_encapsulation_key`] moves it to the key it returns. One
/// from VG's, where it runs, decapsulates with VG's routine, and its
/// encapsulation key holds none.
#[doc(hidden)]
pub struct DecapKey<P: Params> {
    ek_pke: EncapKey<P>,
    dk_pke: Encoded<P>,
    z: [u8; 32],
}

impl<P: Params> DecapKey<P> {
    /// Generate a random [`DecapKey`] (which contains the corresponding
    /// [`EncapKey`]), and the seed `d || z` it came from.
    ///
    /// This fails only if random material generation fails.
    pub(crate) fn generate() -> Result<(Self, [u8; 64]), Error> {
        let _entry = low::Entry::new_secret();
        let mut seed = [0u8; 64];
        SystemRandom.fill(&mut seed)?;
        Ok((Self::keygen_internal(&seed), seed))
    }

    /// FIPS 203's `ML-KEM.KeyGen_internal`, from the seed `d || z`.
    pub(crate) fn from_seed(seed: &[u8; 64]) -> Self {
        let _entry = low::Entry::new_secret();
        Self::keygen_internal(seed)
    }

    /// Decapsulate ciphertext `c`, yielding a [`SharedSecret`].
    pub(crate) fn decaps(&self, c: &Ciphertext<P>) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        P::decaps(Internal(()), self, &self.ek_pke, c)
    }

    /// [`Self::decaps`] of a key that [`Self::split_encapsulation_key`]
    /// gave `ek`, which holds the decoded form it moved out of this key.
    pub(crate) fn decaps_with(&self, ek: &EncapKey<P>, c: &Ciphertext<P>) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        P::decaps(Internal(()), self, ek, c)
    }

    /// Wipes and frees the encapsulation key's decoded form, so that a
    /// holder's drop can wipe the rest of the key's value.
    pub(crate) fn free_decoded(&mut self) {
        self.ek_pke.free_decoded();
    }

    /// Return the corresponding [`EncapKey`]: without its decoded form where
    /// VG encapsulates, which needs none.
    pub(crate) fn encapsulation_key(&self) -> EncapKey<P> {
        let _entry = low::Entry::new_public();
        match vg_encaps::<P>() {
            Some(_) => EncapKey {
                bytes: self.ek_pke.bytes.clone(),
                h_ek: self.ek_pke.h_ek,
                hashed: self.ek_pke.hashed,
                decoded: None,
                expanded: low::ReuseCache::new(),
            },
            None => self.ek_pke.clone(),
        }
    }

    /// [`Self::encapsulation_key`], but moving the decoded form, where the
    /// returned key holds one, out of this key rather than copying it, so
    /// that a key pair holds it once. Decapsulate with
    /// [`Self::decaps_with`] and the returned key.
    pub(crate) fn split_encapsulation_key(&mut self) -> EncapKey<P> {
        let _entry = low::Entry::new_public();
        let decoded = match vg_encaps::<P>() {
            Some(_) => None,
            None => self.ek_pke.decoded.take(),
        };
        EncapKey {
            bytes: self.ek_pke.bytes.clone(),
            h_ek: self.ek_pke.h_ek,
            hashed: self.ek_pke.hashed,
            decoded,
            expanded: low::ReuseCache::new(),
        }
    }

    /// FIPS 203's encoding of the key, `dkPKE || ek || H(ek) || z`, as VG's
    /// decapsulation takes it.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K + 32 fits in usize"
    )]
    fn encode(&self) -> P::DecapKeyBytes {
        let mut out = P::DecapKeyBytes::filled(0);
        let (dk_pke, rest) = out.as_mut().split_at_mut(P::K * 384);
        let (ek, rest) = rest.split_at_mut(P::K * 384 + 32);
        let (h_ek, z) = rest.split_at_mut(32);
        dk_pke.copy_from_slice(self.dk_pke.as_ref().as_flattened());
        ek.copy_from_slice(self.ek_pke.bytes.as_ref());
        h_ek.copy_from_slice(&self.ek_pke.h_ek);
        z.copy_from_slice(&self.z);
        out
    }

    /// The fields of FIPS 203's encoding `dk`, with the encapsulation key's
    /// decoded form if `decode`, trusting the `H(ek)` it holds.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K + 32 fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "dk is 768 * K + 96 bytes, so ek is the 384 * K + 32 of EncapKeyBytes, and h_ek and z are 32 each"
    )]
    fn decode(dk: &P::DecapKeyBytes, decode: bool) -> Self {
        let (dk_pke, rest) = dk.as_ref().split_at(P::K * 384);
        let (ek, rest) = rest.split_at(P::K * 384 + 32);
        let (h_ek, z) = rest.split_at(32);
        let mut encoded = Encoded::<P>::filled([0; 384]);
        encoded.as_mut().as_flattened_mut().copy_from_slice(dk_pke);
        let bytes = P::EncapKeyBytes::from_slice(ek).unwrap();
        Self {
            ek_pke: EncapKey {
                decoded: if decode {
                    Some(Decoded::new(&bytes))
                } else {
                    None
                },
                bytes,
                h_ek: h_ek.try_into().unwrap(),
                hashed: true,
                expanded: low::ReuseCache::new(),
            },
            dk_pke: encoded,
            z: z.try_into().unwrap(),
        }
    }

    /// FIPS 203's encoding of the key, `dkPKE || ek || H(ek) || z`.
    pub(crate) fn as_bytes(&self) -> P::DecapKeyBytes {
        let _entry = low::Entry::new_secret();
        self.encode()
    }

    /// Decode a key encoded as [`Self::as_bytes()`] encodes it, or `None` if
    /// its `H(ek)` is not that of its encapsulation key. Like FIPS 203's
    /// decapsulation input check (section 7.3), it checks nothing else: an
    /// embedded encapsulation key that fails its modulus check decodes
    /// reduced mod q. It decapsulates with rind's arithmetic, since VG's
    /// takes only a key VG generated.
    ///
    /// ACVP's tests check this alone; a key from outside rind goes through
    /// [`Self::parse`].
    #[cfg(test)]
    pub(crate) fn from_bytes(dk: &P::DecapKeyBytes) -> Option<Self> {
        let _entry = low::Entry::new_public();
        // Its arithmetic runs multiplies Intel's MXCSR mitigation covers.
        let _mcdt = low::Mcdt::enter();
        Self::from_bytes_mitigated(dk)
    }

    /// [`Self::from_bytes`], under the caller's MXCSR mitigation.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K + 32 fits in usize"
    )]
    fn from_bytes_mitigated(dk: &P::DecapKeyBytes) -> Option<Self> {
        let (_, rest) = dk.as_ref().split_at(P::K * 384);
        let (ek, rest) = rest.split_at(P::K * 384 + 32);
        let (h_ek, _) = rest.split_at(32);
        let mut h = sha3::Sha3_256Context::new();
        h.update(ek);
        let expected: &[u8] = &h.finish();
        if h_ek != expected {
            return None;
        }
        Some(Self::decode(dk, true))
    }

    /// Parses FIPS 203's encoding `dk` of a key from outside rind: refused
    /// unless it passes the decapsulation input check (section 7.3), whose
    /// `H(ek)` must be its encapsulation key's, and the modulus check, on
    /// its encapsulation key (section 7.2) and on its secret vector, whose
    /// every coefficient must be below q, as Wycheproof holds such a key to.
    pub(crate) fn parse(dk: &P::DecapKeyBytes) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        P::parse_decap_key(Internal(()), dk)
    }

    /// [`Self::parse`], under the caller's MXCSR mitigation.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K fits in usize"
    )]
    fn parse_mitigated(dk: &P::DecapKeyBytes) -> Result<Self, Error> {
        // Only the harness needs a writable encoding. Keep the caller's
        // decapsulation key borrowed in ordinary builds.
        #[cfg(any(test, feature = "__ctgrind"))]
        let dk = &{
            let mut dk = dk.clone();
            let (_, rest) = dk.as_mut().split_at_mut(P::K * 384);
            #[expect(
                clippy::indexing_slicing,
                reason = "rest holds the public vector, rho, H(ek) and z"
            )]
            low::ct::public_slice(&mut rest[..P::K * 384 + 64]);
            dk
        };
        let (dk_pke, rest) = dk.as_ref().split_at(P::K * 384);
        let (t_hat, _) = rest.split_at(P::K * 384);
        // One verdict for both, revealed whole; `t_hat`'s is public anyway.
        if low::ct::into_public(Self::reduced(t_hat) & Self::reduced(dk_pke)) != 1 {
            return Err(KeyFormatError::MlKemModulus.into());
        }
        match Self::from_bytes_mitigated(dk) {
            Some(key) => Ok(key),
            None => Err(KeyFormatError::MismatchedPublicKey.into()),
        }
    }

    /// 1 if every coefficient of the vector whose 12-bit encoding is
    /// `bytes` is below q, so that `ByteEncode_12(ByteDecode_12(bytes))` is
    /// `bytes`, else 0, compared in constant time since `bytes` may be
    /// secret, and kept secret for the caller to reveal.
    fn reduced(bytes: &[u8]) -> u64 {
        let mut encoded = Encoded::<P>::filled([0; 384]);
        encoded.as_mut().as_flattened_mut().copy_from_slice(bytes);
        let decoded = Coeffs::<P::Vector, Ntt>::from_bytes(&encoded);
        ct_equal_word(decoded.to_bytes().as_ref().as_flattened(), bytes)
    }

    pub(crate) fn keygen_internal(seed: &[u8; 64]) -> Self {
        P::keygen(Internal(()), seed)
    }

    /// [`Self::keygen_internal`], under the caller's MXCSR mitigation.
    #[expect(
        clippy::unwrap_used,
        reason = "VG's 2400-byte key is ML-KEM-768's DecapKeyBytes, the only set VG runs for, and the 64-byte seed splits at 32 into two 32-byte halves"
    )]
    fn keygen_mitigated(seed: &[u8; 64]) -> Self {
        if let Some(vg) = vg_key_pair::<P>() {
            #[cfg(any(test, feature = "__ctgrind"))]
            let seed = &low::ct::into_secret(*seed);
            // `None` with probability below 2^-261: rind's arithmetic then
            // computes the same key.
            if let Some(dk) = vg_ran(vg.keygen(seed)) {
                let mut key = Self::decode(&P::DecapKeyBytes::from_slice(&dk).unwrap(), false);
                // The encapsulation key and its hash are public, marked by
                // value in the key itself: see `low::ct_binsec`.
                key.ek_pke.bytes = low::ct::into_public(key.ek_pke.bytes.clone());
                key.ek_pke.h_ek = low::ct::into_public(key.ek_pke.h_ek);
                return key;
            }
        }

        // Preliminaries: split seed into d and z.
        let (d, z) = seed.split_at(32);
        let d = low::ct::into_secret(d.try_into().unwrap());

        // 1. (ekPKE, dkPKE) <- K-PKE.KeyGen(d)
        // 2. ek <- ekPKE
        let (ek_pke, dk_pke) = Self::kpke_keygen(&d);

        // 3. dk <- (dkPKE || ek || H(ek) || z)
        // 4. return (ek, dk)
        Self {
            dk_pke,
            ek_pke,
            z: low::ct::into_secret(z.try_into().unwrap()),
        }
    }

    /// [`Self::decaps`], under the caller's MXCSR mitigation, with `ek`,
    /// this key's encapsulation key, whose decoded form serves where this
    /// key's own has moved to it.
    fn decaps_mitigated(&self, ek: &EncapKey<P>, c: &Ciphertext<P>) -> SharedSecret {
        if let Some(decoded) = &self.ek_pke.decoded {
            return self.decaps_rind(decoded, c);
        }
        if let Some(decoded) = &ek.decoded {
            return self.decaps_rind(decoded, c);
        }
        // A key VG generated, which VG's routine decapsulates where it runs.
        let dk = self.encode();
        if let Some(vg) = vg_key_pair::<P>() {
            // Never `None`: VG's key generation sampled the same matrix
            // without reaching its bound. rind's arithmetic would compute the
            // same secret.
            if let Some(k) = vg_ran(vg.decaps(vg_array(dk.as_ref()), vg_array(c.0.as_ref()))) {
                return SharedSecret(k);
            }
        }
        let key = Self::decode(&dk, true);
        let Some(decoded) = &key.ek_pke.decoded else {
            unreachable!("decoding with its decoded form holds it")
        };
        key.decaps_rind(decoded, c)
    }

    /// FIPS 203's `ML-KEM.Decaps_internal`, on rind's arithmetic over
    /// `decoded`, this key's encapsulation key's decoded form.
    #[expect(
        clippy::unwrap_used,
        reason = "G's 64-byte output splits at 32 into two 32-byte halves"
    )]
    fn decaps_rind(&self, decoded: &Decoded<P>, c: &Ciphertext<P>) -> SharedSecret {
        // Steps 1. - 4. are not relevant for us.
        // 5. m' <- K-PKE.Decrypt(dkPKE, c)
        let m_prime = self.kpke_decrypt(c);

        // 6. (K', r') <- G(m' || h)
        let mut g = sha3::Sha3_512Context::new();
        g.update(&m_prime.0);
        g.update(&self.ek_pke.h_ek);
        let kr_prime = g.finish();
        let (k_prime, r_prime) = kr_prime.split_at(32);
        let mut k_prime = SharedSecret(k_prime.try_into().unwrap());
        let r_prime = KpkeRandomness(r_prime.try_into().unwrap());

        // 7. K‾ <- J(z || c)
        let mut k_bar = SharedSecret([0u8; 32]);
        let mut j = sha3::Shake256Sponge::new();
        j.absorb(&self.z);
        j.absorb(c.0.as_ref());
        j.finish().squeeze(&mut k_bar.0);

        // 8. c' <- K-PKE.Encrypt(ekPKE, m', r')
        let c_prime = decoded.kpke_encrypt(m_prime, r_prime);

        // 9. - 11. if c != c' then K' <- K‾
        // 12. return K'
        ct_copy(
            ct_equal_word(c.0.as_ref(), c_prime.0.as_ref()),
            &mut k_prime.0,
            &k_bar.0,
        );
        k_prime
    }

    /// This is Algorithm 13: K-PKE.KeyGen(d) -> (ek_PKE, dk_PKE)
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "G's 64-byte output splits at 32 into two 32-byte halves"
    )]
    fn kpke_keygen(d: &[u8; 32]) -> (EncapKey<P>, Encoded<P>) {
        // 1. (𝜌, 𝜎) <- G(d || k)
        let mut g = sha3::Sha3_512Context::new();
        g.update(d);
        g.update(&[P::K as u8]);
        let g = g.finish();
        let (rho, sigma) = g.split_at(32);
        // rho seeds the public matrix, so it is public.
        let rho: [u8; 32] = low::ct::into_public(rho.try_into().unwrap());
        let sigma = KpkeRandomness(sigma.try_into().unwrap());

        #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
        if P::K == 3 && low::mlkem_keygen_interleaves() {
            return Self::kpke_keygen_interleaved(&rho, &sigma.0);
        }

        // 3. - 7. The matrix goes straight into the encapsulation key's
        // decoded form, which holds it transposed once `t^` is computed.
        let mut decoded = Decoded::<P>::boxed();
        decoded.transpose_a_hat.sample(&rho, false);

        // 8. - 15.
        let mut s = Coeffs::<P::Vector, Normal>::zero();
        let mut e = Coeffs::<P::Vector, Normal>::zero();
        let mut none: [Poly; 0] = [];
        sample_poly_cbd(P::ETA1, &sigma.0, 0, s.0.as_mut(), e.0.as_mut(), &mut none);

        // 16. ŝ <- NTT(s)
        let mut s_hat = s.ntt();

        // 17. ê <- NTT(e)
        let e_hat = e.ntt();

        // 18. t^ = A^ ∘ ŝ + ê
        let t_hat = decoded.transpose_a_hat.mul_add(&s_hat, &e_hat);

        // 19. ekPKE <- ByteEncode_12(t^) || 𝜌, which is public.
        decoded.t_hat_coeffs = Coeffs(low::ct::into_public(t_hat.0), PhantomData);
        let mut bytes = P::EncapKeyBytes::filled(0);
        let (t_hat_bytes, rho_bytes) = bytes.as_mut().split_at_mut(P::K * 384);
        t_hat_bytes.copy_from_slice(decoded.t_hat_coeffs.to_bytes().as_ref().as_flattened());
        rho_bytes.copy_from_slice(&rho);
        decoded.transpose_a_hat.transpose();
        let encap = EncapKey::new(bytes, Some(decoded));

        s_hat.reduce_in_place();
        let decap = s_hat.to_bytes();

        (encap, decap)
    }

    /// ML-KEM-768 with matrix sampling and public-key hashing in the same
    /// batch of Keccak permutations, using the rows the previous batches
    /// have already encoded.
    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    #[expect(
        clippy::indexing_slicing,
        clippy::unwrap_used,
        reason = "K = 3 gives three rows and 1152 bytes of encoded polynomials, three chunks of 384 bytes"
    )]
    fn kpke_keygen_interleaved(rho: &[u8; 32], sigma: &[u8; 32]) -> (EncapKey<P>, Encoded<P>) {
        let mut decoded = Decoded::<P>::boxed();
        let Decoded {
            t_hat_coeffs,
            transpose_a_hat,
        } = &mut *decoded;
        let rows = transpose_a_hat.0.as_mut().as_chunks_mut::<3>().0;
        let mut noise = [[0; 128]; 2];
        sample_ntt::keygen_row_noise(rho, 0, sigma, &mut noise, &mut rows[0]);

        // s_0 and s_1 from the first row's spare lanes; s_2 and e_0 to e_2
        // from nonces 2 to 5.
        let mut s = Coeffs::<P::Vector, Normal>::zero();
        let mut e = Coeffs::<P::Vector, Normal>::zero();
        let s_polys = s.0.as_mut();
        sample_cbd2(&noise[0], &mut s_polys[0]);
        sample_cbd2(&noise[1], &mut s_polys[1]);
        let mut none: [Poly; 0] = [];
        sample_poly_cbd(2, sigma, 2, &mut s_polys[2..3], e.0.as_mut(), &mut none);
        let mut s_hat = s.ntt();
        *t_hat_coeffs = e.ntt();
        let s_cache = s_hat.mul_cache();

        let mut bytes = P::EncapKeyBytes::filled(0);
        let (encoded, rho_bytes) = bytes.as_mut().split_at_mut(1152);
        let t = t_hat_coeffs.0.as_mut();
        Self::kpke_keygen_row(
            &rows[0],
            &s_hat,
            &s_cache,
            &mut t[0],
            (&mut encoded[..384]).try_into().unwrap(),
        );

        // Each encoded polynomial is 384 bytes and SHA3-256 absorbs blocks
        // of 136 bytes. One completed row supplies two blocks, two rows
        // supply five, and the third row leaves four permutations to do.
        let mut hash = sha3::Sha3_256Context::new();
        sample_ntt::keygen_row_hash(
            rho,
            1,
            &mut hash,
            encoded[..272].as_chunks().0,
            &mut rows[1],
        );
        Self::kpke_keygen_row(
            &rows[1],
            &s_hat,
            &s_cache,
            &mut t[1],
            (&mut encoded[384..768]).try_into().unwrap(),
        );

        sample_ntt::keygen_row_hash(
            rho,
            2,
            &mut hash,
            encoded[272..680].as_chunks().0,
            &mut rows[2],
        );
        Self::kpke_keygen_row(
            &rows[2],
            &s_hat,
            &s_cache,
            &mut t[2],
            (&mut encoded[768..]).try_into().unwrap(),
        );
        rho_bytes.copy_from_slice(rho);
        hash.update(&bytes.as_ref()[680..]);

        let h_ek = hash.finish();
        transpose_a_hat.transpose();
        let encap = EncapKey {
            h_ek,
            hashed: true,
            bytes,
            decoded: Some(decoded),
            expanded: low::ReuseCache::new(),
        };
        s_hat.reduce_in_place();
        (encap, s_hat.to_bytes())
    }

    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    #[expect(
        clippy::indexing_slicing,
        reason = "i < N, the length of each polynomial"
    )]
    fn kpke_keygen_row(
        row: &[Poly; 3],
        s: &Coeffs<P::Vector, Ntt>,
        cache: &Coeffs<<P::Vector as Vector>::MulCache, MulCache>,
        result: &mut Poly,
        encoded: &mut [u8; 384],
    ) {
        let mut term = Coeffs::<Poly, Ntt>::zero();
        basemul(&mut term.0, row, s.0.as_ref(), cache.0.as_ref());
        low::mlkem_tomont(&mut term.0);
        // Indexing the bare coefficients, not the polynomial, keeps `term` out
        // of the state Aeneas's translation threads through the loop.
        let term = &term.0.0;
        for i in 0..N {
            result.0[i] = result.0[i].wrapping_add(term[i]);
        }
        low::mlkem_reduce(result);
        *result = low::ct::into_public(*result);
        low::mlkem_tobytes(encoded, result);
    }

    /// This is Algorithm 15: K-PKE.Decrypt(dk_PKE, c)
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4 and DU is 10 or 11, so 32 * DU * K fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "c is 32 * (DU * K + DV) bytes, so c_2 is 32 * DV: 128 when DV is 4 and 160 when it is 5"
    )]
    fn kpke_decrypt(&self, c: &Ciphertext<P>) -> Message {
        // 1. c_1 <- c[0 ∶ 32 * du * k]
        // 2. c_2 <- c[32 * du * k ∶ 32 * (du * k + dv)]
        let (c_1, c_2) = c.0.as_ref().split_at(32 * P::DU * P::K);

        // 3. u' <- Decompress_du(ByteDecode_du(c1))
        let mut u_prime = Coeffs::<P::Vector, Normal>::zero();
        match P::DU {
            10 => decompress_vector::<10, 320>(c_1, u_prime.0.as_mut()),
            11 => decompress_vector::<11, 352>(c_1, u_prime.0.as_mut()),
            _ => unreachable!(),
        }

        // 4. v' <- Decompress_dv(ByteDecode_dv(c2))
        let mut v_prime = Coeffs::<Poly, Normal>::zero();
        match P::DV {
            4 => decompress::<4, 128>(c_2.try_into().unwrap(), &mut v_prime.0),
            5 => decompress::<5, 160>(c_2.try_into().unwrap(), &mut v_prime.0),
            _ => unreachable!(),
        }

        // 5. s^ <- ByteDecode_12(dk_PKE)
        let s_hat = Coeffs::<P::Vector, Ntt>::from_bytes(&self.dk_pke);

        // 6. w <- v' - NTT-1(transpose(s^) * NTT(u'))
        let u_hat = u_prime.ntt();
        let w = v_prime.sub(&s_hat.dot_and_inverse_ntt(&u_hat, &u_hat.mul_cache()));

        // 7. m <- ByteEncode_1(Compress_1(w))
        w.to_message_bits()
    }
}

// Wiped whole, so no byte of the key survives, padding included. The boxed
// decoded form goes first, since the whole-value wipe nulls its pointer.
impl<P: Params> Drop for DecapKey<P> {
    fn drop(&mut self) {
        self.ek_pke.free_decoded();
        low::zeroise_value(self);
    }
}

// SAFETY: every `Params`' keys are byte arrays, `hashed` is false at zero, and a
// decoded form that is not kept is `None`.
low::zeroable!(unsafe impl<P: Params> Zeroable for DecapKey<P>);

/// An ML-KEM encapsulation key.
#[doc(hidden)]
pub struct EncapKey<P: Params> {
    /// The key as FIPS 203 encodes it, `ByteEncode_12(t^) || 𝜌`.
    bytes: P::EncapKeyBytes,
    /// `H(ek)`, which both encapsulation and decapsulation hash in, if
    /// `hashed`.
    h_ek: [u8; 32],
    /// Whether `h_ek` holds the hash: false only for a key VG parsed, whose
    /// encapsulation hashes it. A flag, not an `Option`, so that the
    /// all-zero value a wipe leaves is a valid one.
    hashed: bool,
    /// What rind's encryption multiplies by: `None` where VG encapsulates,
    /// in a decapsulation key that moved it to its split-off encapsulation
    /// key, and once a key pair holding it is wiped. Boxed, as
    /// ML-KEM-1024's is 10 KiB, so moving a key copies little.
    decoded: Option<Box<Decoded<P>>>,
    /// The decoded form of a parsed ML-KEM-512 or ML-KEM-1024 key, which its
    /// second encapsulation builds: an ephemeral key encapsulates once.
    expanded: low::ReuseCache<Option<Box<Decoded<P>>>>,
}

/// An encapsulation key decoded for rind's arithmetic.
struct Decoded<P: Params> {
    /// `t_hat` decoded, which the modulus check computes anyway.
    t_hat_coeffs: Coeffs<P::Vector, Ntt>,
    /// The transposed matrix, sampled from `𝜌`. Keygen samples it here
    /// untransposed and transposes it once `t^` is computed.
    transpose_a_hat: Coeffs<P::Matrix, Ntt>,
}

impl<P: Params> Clone for Decoded<P> {
    fn clone(&self) -> Self {
        Self {
            t_hat_coeffs: self.t_hat_coeffs.clone(),
            transpose_a_hat: self.transpose_a_hat.clone(),
        }
    }
}

impl<P: Params> Decoded<P> {
    /// `t_hat`'s `384 * K` bytes decoded, each coefficient reduced mod q.
    fn decode_t_hat(t_hat: &[u8]) -> Coeffs<P::Vector, Ntt> {
        let mut encoded = Encoded::<P>::filled([0; 384]);
        encoded.as_mut().as_flattened_mut().copy_from_slice(t_hat);
        Coeffs::<P::Vector, Ntt>::from_bytes(&encoded)
    }

    /// A zero decoded form on the heap, for its owner to fill in place:
    /// built on the stack and moved, its 6 KiB (for ML-KEM-768) cost a
    /// measurable copy. Release builds lower this to an allocation and a
    /// fill, with no copy.
    fn boxed() -> Box<Self> {
        Box::new(Self {
            t_hat_coeffs: Coeffs::<P::Vector, Ntt>::zero(),
            transpose_a_hat: Coeffs::<P::Matrix, Ntt>::zero(),
        })
    }

    /// `bytes` decoded, each coefficient reduced mod q, and its matrix
    /// sampled.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "bytes is 384 * K + 32 bytes, so rho is 32"
    )]
    fn new(bytes: &P::EncapKeyBytes) -> Box<Self> {
        let (t_hat, rho) = bytes.as_ref().split_at(P::K * 384);
        let mut decoded = Self::boxed();
        decoded.t_hat_coeffs = Self::decode_t_hat(t_hat);
        decoded
            .transpose_a_hat
            .sample(rho.try_into().unwrap(), true);
        decoded
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4 and DU is 10 or 11, so 32 * DU * K fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "c is 32 * (DU * K + DV) bytes, so c_2 is 32 * DV: 128 when DV is 4 and 160 when it is 5"
    )]
    fn kpke_encrypt(&self, m: Message, r: KpkeRandomness) -> Ciphertext<P> {
        // 9. - 17. y_i <- SamplePolyCBD_eta1(PRF(r, N)),
        // e_1 <- SamplePolyCBD_eta2(PRF(r, N)), e_2 <- SamplePolyCBD_eta2(PRF(r, N))
        let mut y = Coeffs::<P::Vector, Normal>::zero();
        let mut e_1 = Coeffs::<P::Vector, Normal>::zero();
        let mut e_2 = [Poly::ZERO; 1];
        if P::ETA1 == ETA2 {
            sample_poly_cbd(ETA2, &r.0, 0, y.0.as_mut(), e_1.0.as_mut(), &mut e_2);
        } else {
            let mut none: [Poly; 0] = [];
            let mut none2: [Poly; 0] = [];
            sample_poly_cbd(P::ETA1, &r.0, 0, y.0.as_mut(), &mut none, &mut none2);
            sample_poly_cbd(ETA2, &r.0, P::K as u8, e_1.0.as_mut(), &mut e_2, &mut none);
        }

        let y_hat = y.ntt();
        let y_cache = y_hat.mul_cache();
        let mut u = self
            .transpose_a_hat
            .mul_and_inverse_ntt(&y_hat, &y_cache)
            .add(&e_1);
        u.reduce_in_place();
        encrypt_finish::<P>(&self.t_hat_coeffs, &y_hat, &y_cache, &u, &e_2[0], m)
    }
}

#[inline(always)]
fn encrypt_finish<P: Params>(
    t_hat: &Coeffs<P::Vector, Ntt>,
    y_hat: &Coeffs<P::Vector, Ntt>,
    y_cache: &Coeffs<<P::Vector as Vector>::MulCache, MulCache>,
    u: &Coeffs<P::Vector, Normal>,
    e_2: &Poly,
    m: Message,
) -> Ciphertext<P> {
    // 20. µ <- Decompress_1(ByteDecode_1(m))
    let mu = Coeffs::from_message_bits(m);

    // 21. v <- NTT^-1(transpose(t^) ∘ y^) + e_2 + µ
    //
    // The inverse NTT's output is below 8Q in magnitude, so the sums fit
    // an i16 and one reduction serves.
    let mut v = t_hat
        .dot_and_inverse_ntt(y_hat, y_cache)
        .add(e_2)
        .add(&mu.0);
    low::mlkem_reduce(&mut v.0);

    let mut c = P::CiphertextBytes::filled(0);
    let (c_1, c_2) = c.as_mut().split_at_mut(32 * P::DU * P::K);

    // 22. c_1 <- ByteEncode_du(Compress_du(u))
    match P::DU {
        10 => compress_d10_vector(c_1, u.0.as_ref()),
        11 => compress_d11_vector(c_1, u.0.as_ref()),
        _ => unreachable!(),
    }

    // 23. c_2 <- ByteEncode_dv(Compress_dv(v))
    match P::DV {
        4 => low::mlkem_compress_d4(c_2.try_into().unwrap(), &v.0),
        5 => low::mlkem_compress_d5(c_2.try_into().unwrap(), &v.0),
        _ => unreachable!(),
    }

    // 24. return c <- (c_1 || c_2)
    Ciphertext(c)
}

/// K-PKE.Encrypt of a key kept only as its encoding: a batch of rows of the
/// transposed matrix at a time, on the stack.
fn kpke_encrypt_once<P: Params>(
    bytes: &P::EncapKeyBytes,
    m: Message,
    r: KpkeRandomness,
) -> Ciphertext<P> {
    let (t_hat, rho) = bytes.as_ref().split_at(P::K * 384);
    let rho: &[u8; 32] = rho.try_into().unwrap();
    // 9. - 17. y_i <- SamplePolyCBD_eta1(PRF(r, N)),
    // e_1 <- SamplePolyCBD_eta2(PRF(r, N)), e_2 <- SamplePolyCBD_eta2(PRF(r, N))
    let mut y = Coeffs::<P::Vector, Normal>::zero();
    let mut e_1 = Coeffs::<P::Vector, Normal>::zero();
    let mut e_2 = [Poly::ZERO; 1];
    if P::ETA1 == ETA2 {
        sample_poly_cbd(ETA2, &r.0, 0, y.0.as_mut(), e_1.0.as_mut(), &mut e_2);
    } else {
        let mut none: [Poly; 0] = [];
        let mut none2: [Poly; 0] = [];
        sample_poly_cbd(P::ETA1, &r.0, 0, y.0.as_mut(), &mut none, &mut none2);
        sample_poly_cbd(ETA2, &r.0, P::K as u8, e_1.0.as_mut(), &mut e_2, &mut none);
    }

    let y_hat = y.ntt();
    let y_cache = y_hat.mul_cache();
    let mut u = Coeffs::<P::Vector, Ntt>::zero();
    if P::K == 2 {
        let mut a = [Poly::ZERO; 4];
        mul_rows::<P>(rho, 0, &mut a, &y_hat, &y_cache, &mut u);
    } else {
        let mut a = [Poly::ZERO; 8];
        mul_rows::<P>(rho, 0, &mut a, &y_hat, &y_cache, &mut u);
        mul_rows::<P>(rho, 2, &mut a, &y_hat, &y_cache, &mut u);
    }
    let mut u = u.inverse_ntt().add(&e_1);
    u.reduce_in_place();
    let t_hat = Decoded::<P>::decode_t_hat(t_hat);
    encrypt_finish::<P>(&t_hat, &y_hat, &y_cache, &u, &e_2[0], m)
}

/// Samples the rows of the transposed matrix from `row` that fill `a`, and
/// sets those rows of `out` to their products with `y`.
#[inline(always)]
fn mul_rows<P: Params>(
    rho: &[u8; 32],
    row: usize,
    a: &mut [Poly],
    y: &Coeffs<P::Vector, Ntt>,
    y_cache: &Coeffs<<P::Vector as Vector>::MulCache, MulCache>,
    out: &mut Coeffs<P::Vector, Ntt>,
) {
    sample_ntt::sample_rows(rho, P::K, row, a);
    let mut i = 0;
    while (i + 1) * P::K <= a.len() {
        for j in i * P::K..(i + 1) * P::K {
            low::mlkem_unpack(&mut a[j]);
        }
        basemul(
            &mut out.0.as_mut()[row + i],
            &a[i * P::K..(i + 1) * P::K],
            y.0.as_ref(),
            y_cache.0.as_ref(),
        );
        i += 1;
    }
}

impl<P: Params> EncapKey<P> {
    /// Wipes and frees the decoded form, so that a key pair's drop can wipe
    /// the rest of the key's value.
    pub(crate) fn free_decoded(&mut self) {
        if let Some(mut decoded) = self.decoded.take() {
            low::zeroise(decoded.t_hat_coeffs.0.as_mut());
            low::zeroise(decoded.transpose_a_hat.0.as_mut());
        }
    }
}

impl<P: Params> Clone for EncapKey<P> {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
            h_ek: self.h_ek,
            hashed: self.hashed,
            decoded: self.decoded.clone(),
            expanded: low::ReuseCache::new(),
        }
    }
}

impl<P: Params> EncapKey<P> {
    /// A key decoded for rind's arithmetic, from its encoding `bytes`, which
    /// it hashes.
    fn new(bytes: P::EncapKeyBytes, decoded: Option<Box<Decoded<P>>>) -> Self {
        let mut h = sha3::Sha3_256Context::new();
        h.update(bytes.as_ref());
        Self {
            h_ek: h.finish(),
            hashed: true,
            bytes,
            decoded,
            expanded: low::ReuseCache::new(),
        }
    }

    /// Create a new [`EncapKey`] from bytes.
    pub(crate) fn from_bytes(input: &P::EncapKeyBytes) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        P::parse(Internal(()), input)
    }

    /// [`Self::from_bytes`], under the caller's MXCSR mitigation.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "K is 2, 3 or 4, so 384 * K fits in usize"
    )]
    #[expect(
        clippy::unwrap_used,
        reason = "input is 384 * K + 32 bytes, so rho is 32"
    )]
    fn parse_mitigated(input: &P::EncapKeyBytes) -> Result<Self, Error> {
        // 2. (Modulus check) Perform the computation
        //
        //   test <- ByteEncode_12(ByteDecode_12(ek[0 ∶ 384k]))
        //
        // If test != ek[0 ∶ 384k], then input checking failed.
        if let Some(vg) = vg_encaps::<P>() {
            // VG's encapsulation hashes the key itself, almost for free.
            return match vg.check_ek(vg_array(input.as_ref())) {
                true => Ok(Self {
                    bytes: input.clone(),
                    h_ek: [0; 32],
                    hashed: false,
                    decoded: None,
                    expanded: low::ReuseCache::new(),
                }),
                false => Err(KeyFormatError::MlKemModulus.into()),
            };
        }
        let (t_hat, rho) = input.as_ref().split_at(P::K * 384);
        let t_hat_coeffs = Decoded::<P>::decode_t_hat(t_hat);
        let encoded: Encoded<P> = t_hat_coeffs.to_bytes();
        if t_hat != encoded.as_ref().as_flattened() {
            return Err(KeyFormatError::MlKemModulus.into());
        }
        if P::K != 3 {
            return Ok(Self::new(input.clone(), None));
        }
        let mut decoded = Decoded::boxed();
        decoded.t_hat_coeffs = t_hat_coeffs;
        decoded
            .transpose_a_hat
            .sample(rho.try_into().unwrap(), true);
        Ok(Self::new(input.clone(), Some(decoded)))
    }

    /// Encapsulate a random shared secret, returning the shared secret and a ciphertext.
    ///
    /// The ciphertext can be returned to the holder of the [`DecapKey`] who can then
    /// derive the same [`SharedSecret`].
    pub(crate) fn encaps(&self) -> Result<(SharedSecret, Ciphertext<P>), Error> {
        let _entry = low::Entry::new_secret();
        let mut m = Message([0; 32]);
        SystemRandom.fill(&mut m.0)?;
        Ok(self.encaps_internal(m))
    }

    /// The [`EncapKey`] as FIPS 203 encodes it.
    pub(crate) fn as_bytes(&self) -> &P::EncapKeyBytes {
        &self.bytes
    }

    pub(crate) fn encaps_internal(&self, m: Message) -> (SharedSecret, Ciphertext<P>) {
        P::encaps(Internal(()), self, m)
    }

    /// [`Self::encaps_internal`], under the caller's MXCSR mitigation.
    #[expect(
        clippy::unwrap_used,
        reason = "VG's 1088-byte ciphertext is ML-KEM-768's CiphertextBytes, the only set VG runs for"
    )]
    fn encaps_mitigated(&self, mut m: Message) -> (SharedSecret, Ciphertext<P>) {
        low::ct::secret_slice(&mut m.0);

        if let Some(decoded) = &self.decoded {
            return self.encaps_rind(decoded, m);
        }
        // A key VG parsed, or a key pair's where VG encapsulates.
        if let Some(vg) = vg_encaps::<P>() {
            let h_ek = self.hashed.then_some(&self.h_ek);
            // `None` with probability below 2^-261: rind's arithmetic then
            // computes the same secret.
            if let Some((k, c)) = vg_ran(vg.encaps(vg_array(self.bytes.as_ref()), h_ek, &m.0)) {
                let c = P::CiphertextBytes::from_slice(&c).unwrap();
                return (SharedSecret(k), Ciphertext(low::ct::into_public(c)));
            }
        }
        if P::K != 3 {
            if let Some(Some(kept)) = self
                .expanded
                .get_or_build(|| Some(Decoded::new(&self.bytes)))
            {
                return self.encaps_rind(kept, m);
            }
            let (k, r) = self.encaps_secrets(&m);
            let c = kpke_encrypt_once::<P>(&self.bytes, m, r);
            return (k, Ciphertext(low::ct::into_public(c.0)));
        }
        let decoded = Decoded::new(&self.bytes);
        Self::new(self.bytes.clone(), Some(decoded.clone())).encaps_rind(&decoded, m)
    }

    /// FIPS 203's `ML-KEM.Encaps_internal`, on rind's arithmetic over
    /// `decoded`, this key's decoded form, with its hash known.
    #[expect(
        clippy::unwrap_used,
        reason = "G's 64-byte output splits at 32 into two 32-byte halves"
    )]
    #[inline(always)]
    fn encaps_secrets(&self, m: &Message) -> (SharedSecret, KpkeRandomness) {
        // 1. (K, r) <- G(m || H(ek))
        let mut g = sha3::Sha3_512Context::new();
        g.update(&m.0);
        g.update(&self.h_ek);
        let kr = g.finish();
        let (k, r) = kr.split_at(32);
        let k = SharedSecret(k.try_into().unwrap());
        let r = KpkeRandomness(r.try_into().unwrap());
        (k, r)
    }

    fn encaps_rind(&self, decoded: &Decoded<P>, m: Message) -> (SharedSecret, Ciphertext<P>) {
        let (k, r) = self.encaps_secrets(&m);
        // 2. c <- K-PKE.Encrypt(ek, m, r)
        let c = decoded.kpke_encrypt(m, r);
        (k, Ciphertext(low::ct::into_public(c.0)))
    }
}

/// The rank of a square matrix of `len` polynomials, found without the
/// division `isqrt` compiles to, which the variable-time scan refuses.
fn rank(len: usize) -> usize {
    match len {
        4 => 2,
        9 => 3,
        16 => 4,
        _ => unreachable!(),
    }
}

/// An ML-KEM ciphertext.
#[doc(hidden)]
pub struct Ciphertext<P: Params>(P::CiphertextBytes);

impl<P: Params> Ciphertext<P> {
    /// The ciphertext `bytes`, if they are the parameter set's length.
    pub(crate) fn from_slice(bytes: &[u8]) -> Option<Self> {
        Some(Self(P::CiphertextBytes::from_slice(bytes)?))
    }
}

impl<P: Params> Clone for Ciphertext<P> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<P: Params> fmt::Debug for Ciphertext<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Ciphertext").field(&self.0).finish()
    }
}

impl<P: Params> AsRef<[u8]> for Ciphertext<P> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

/// A K-PKE message.
#[doc(hidden)]
pub struct Message(pub(crate) [u8; 32]);

/// K-PKE randomness input: `sigma` for key generation, `r` for encryption.
struct KpkeRandomness([u8; 32]);

/// An ML-KEM shared secret.
#[doc(hidden)]
pub struct SharedSecret([u8; 32]);

impl AsRef<[u8; 32]> for SharedSecret {
    fn as_ref(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        low::zeroise(&mut self.0);
    }
}

/// Tracks what the values in a `Coeffs` mean.
trait Domain {}

/// Coefficients in normal domain.
struct Normal;
impl Domain for Normal {}

/// Coefficients in NTT domain.
struct Ntt;
impl Domain for Ntt {}

/// Multiplication cache values.
struct MulCache;
impl Domain for MulCache {}

/// Polynomial coefficients: one polynomial, or an array of them.
///
/// Arithmetic on coefficients, here and in the compression and sampling
/// helpers, wraps: their bounds rule out overflow, and a debug build's
/// overflow check would branch on secret values.
struct Coeffs<V, D: Domain>(V, PhantomData<D>);

impl<V: Clone, D: Domain> Clone for Coeffs<V, D> {
    fn clone(&self) -> Self {
        Self(self.0.clone(), PhantomData)
    }
}

impl<V: FixedArray<Poly>, D: Domain> Coeffs<V, D> {
    fn zero() -> Self {
        Self(V::filled(Poly::ZERO), PhantomData)
    }

    /// Reduce coefficients into [0, Q)
    #[expect(clippy::indexing_slicing, reason = "i < polys.len()")]
    fn reduce_in_place(&mut self) {
        let polys = self.0.as_mut();
        for i in 0..polys.len() {
            low::mlkem_reduce(&mut polys[i]);
        }
    }
}

impl<D: Domain> Coeffs<Poly, D> {
    fn zero() -> Self {
        Self(Poly::ZERO, PhantomData)
    }
}

impl<M: FixedArray<Poly>> Coeffs<M, Ntt> {
    /// FIPS-203's `SampleNTT` of the matrix `A^` from `rho`, or of its
    /// transpose, over this matrix, in place, since it is the bulk of a
    /// decoded key, which lives on the heap.
    #[expect(clippy::indexing_slicing, reason = "i < polys.len()")]
    fn sample(&mut self, rho: &[u8; 32], transposed: bool) {
        let polys = self.0.as_mut();
        sample_ntt::sample_ntt(rho, transposed, polys);
        for i in 0..polys.len() {
            low::mlkem_unpack(&mut polys[i]);
        }
    }

    // a * s + e
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "i < k <= 4, so i * k + k <= 16"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "a holds k * k polynomials and rows k, for i < k, and c < N, a polynomial's length"
    )]
    fn mul_add<V: Vector>(&self, s: &Coeffs<V, Ntt>, e: &Coeffs<V, Ntt>) -> Coeffs<V, Ntt> {
        let mut r = e.clone();

        let s_precomp = s.mul_cache();

        let mut term = Coeffs::<Poly, Ntt>::zero();

        let a = self.0.as_ref();
        let k = rank(a.len());
        let rows = r.0.as_mut();
        for i in 0..k {
            basemul(
                &mut term.0,
                &a[i * k..i * k + k],
                s.0.as_ref(),
                s_precomp.0.as_ref(),
            );
            low::mlkem_tomont(&mut term.0);

            let row = &mut rows[i];
            // Indexing the bare coefficients, not the polynomial, keeps `term` out
            // of the state Aeneas's translation threads through the loop.
            let coeffs = &term.0.0;
            for c in 0..N {
                row.0[c] = row.0[c].wrapping_add(coeffs[c]);
            }
        }

        r.reduce_in_place();
        r
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "i, j < k <= 4, so i * k + j < 16"
    )]
    fn transpose(&mut self) {
        let polys = self.0.as_mut();
        let k = rank(polys.len());

        for i in 0..k {
            for j in 0..i {
                polys.swap(i * k + j, j * k + i);
            }
        }
    }

    /// This is `NTT-1(self * y)`, given `y`'s mulcache `y_cache`.
    ///
    /// The inverse NTT takes any `i16`, so the products go in unreduced.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "i < k <= 4, so i * k + k <= 16"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "a holds k * k polynomials and rows k, for i < k"
    )]
    fn mul_and_inverse_ntt<V: Vector>(
        &self,
        y: &Coeffs<V, Ntt>,
        y_cache: &Coeffs<V::MulCache, MulCache>,
    ) -> Coeffs<V, Normal> {
        let mut r = Coeffs::<V, Ntt>::zero();

        let a = self.0.as_ref();
        let k = rank(a.len());
        let rows = r.0.as_mut();
        for i in 0..k {
            basemul(
                &mut rows[i],
                &a[i * k..i * k + k],
                y.0.as_ref(),
                y_cache.0.as_ref(),
            );
        }

        r.inverse_ntt()
    }
}

impl<V: Vector> Coeffs<V, Ntt> {
    /// This is `ByteDecode_12(bytes)`.
    #[expect(
        clippy::indexing_slicing,
        reason = "i < polys.len() = bytes.len(), both K"
    )]
    fn from_bytes(bytes: &V::Encoded) -> Self {
        let mut r = Self::zero();

        let polys = r.0.as_mut();
        let bytes = bytes.as_ref();
        for i in 0..polys.len() {
            low::mlkem_frombytes(&mut polys[i], &bytes[i]);
            low::mlkem_reduce(&mut polys[i]);
        }

        r
    }

    /// This is `ByteEncode_12(self)`
    #[expect(
        clippy::indexing_slicing,
        reason = "i < out.len() = polys.len(), both K"
    )]
    fn to_bytes(&self) -> V::Encoded {
        let mut r = V::Encoded::filled([0; 384]);

        let out = r.as_mut();
        let polys = self.0.as_ref();
        for i in 0..out.len() {
            low::mlkem_tobytes(&mut out[i], &polys[i]);
        }

        r
    }

    /// This is `NTT-1(self * s)`, given `s`'s mulcache `s_cache`.
    fn dot_and_inverse_ntt(
        &self,
        s: &Self,
        s_cache: &Coeffs<V::MulCache, MulCache>,
    ) -> Coeffs<Poly, Normal> {
        let mut r = Coeffs::<Poly, Ntt>::zero();

        basemul(&mut r.0, self.0.as_ref(), s.0.as_ref(), s_cache.0.as_ref());
        // nb. no need for a tomont here, as `inverse_ntt` incorporates that

        r.inverse_ntt()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "i < out.len() = polys.len(), both K"
    )]
    fn mul_cache(&self) -> Coeffs<V::MulCache, MulCache> {
        let mut r = Coeffs(V::MulCache::filled(low::MlkemMulCache::ZERO), PhantomData);

        let out = r.0.as_mut();
        let polys = self.0.as_ref();
        for i in 0..out.len() {
            low::mlkem_mulcache_compute(&mut out[i], &polys[i]);
        }

        r
    }

    #[expect(clippy::indexing_slicing, reason = "i < polys.len()")]
    fn inverse_ntt(mut self) -> Coeffs<V, Normal> {
        let polys = self.0.as_mut();
        for i in 0..polys.len() {
            low::mlkem_intt(&mut polys[i]);
        }
        Coeffs(self.0, PhantomData)
    }
}

impl Coeffs<Poly, Ntt> {
    fn inverse_ntt(mut self) -> Coeffs<Poly, Normal> {
        low::mlkem_intt(&mut self.0);
        Coeffs(self.0, PhantomData)
    }
}

/// The scalar product of the vectors `a` and `b`, given `b`'s mulcache `bt`,
/// in the NTT domain.
#[expect(
    clippy::unwrap_used,
    reason = "a and b hold k polynomials and bt k mulcaches, for the k = bt.len() that picks the routine"
)]
fn basemul(r: &mut Poly, a: &[Poly], b: &[Poly], bt: &[low::MlkemMulCache]) {
    match bt.len() {
        2 => low::mlkem_basemul_k2(
            r,
            a.try_into().unwrap(),
            b.try_into().unwrap(),
            bt.try_into().unwrap(),
        ),
        3 => low::mlkem_basemul_k3(
            r,
            a.try_into().unwrap(),
            b.try_into().unwrap(),
            bt.try_into().unwrap(),
        ),
        4 => low::mlkem_basemul_k4(
            r,
            a.try_into().unwrap(),
            b.try_into().unwrap(),
            bt.try_into().unwrap(),
        ),
        _ => unreachable!(),
    }
}

/// `Decompress_D(ByteDecode_D(bytes))` into `out`, for `bytes` of `L = 32 * D`
/// bytes: each `D` bytes yield eight `D`-bit values, little-endian bit order,
/// and each value `y` becomes `round((q / 2^D) * y)`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "D is 4, 5, 10 or 11 and i < N / 8 = 32, j < 8, so D * i + D <= 32 * D, 8 * i + j < N, and y * Q + 2^(D - 1) < 2^23"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "L = 32 * D and i < 32, so D * i + D <= L, and 8 * i + j < N"
)]
fn decompress<const D: usize, const L: usize>(bytes: &[u8; L], out: &mut Poly) {
    debug_assert_eq!(L, 32 * D);
    for i in 0..N / 8 {
        let mut bits = [0u8; 16];
        bits[..D].copy_from_slice(&bytes[D * i..D * i + D]);
        let bits = u128::from_le_bytes(bits);
        for j in 0..8 {
            let y = ((bits >> (D * j)) as u32) & ((1 << D) - 1);
            out.0[8 * i + j] = ((y * Q as u32 + (1 << (D - 1))) >> D) as i16;
        }
    }
}

/// [`decompress`] of each `L` bytes of `bytes` into each of `polys`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "L <= 352 and i < polys.len() <= 4"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "bytes is c_1, L * K bytes for the K polys, so L * i + L <= bytes.len()"
)]
#[expect(clippy::unwrap_used, reason = "the range is L bytes long")]
fn decompress_vector<const D: usize, const L: usize>(bytes: &[u8], polys: &mut [Poly]) {
    for i in 0..polys.len() {
        decompress::<D, L>(bytes[L * i..L * i + L].try_into().unwrap(), &mut polys[i]);
    }
}

/// `ByteEncode_10(Compress_10(poly))` of each of `polys` into each 320 bytes
/// of `out`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < polys.len() <= 4, so 320 * i + 320 <= 1280"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "out is c_1, 320 * K bytes for the K polys"
)]
#[expect(clippy::unwrap_used, reason = "the range is 320 bytes long")]
fn compress_d10_vector(out: &mut [u8], polys: &[Poly]) {
    for i in 0..polys.len() {
        let out = (&mut out[320 * i..320 * i + 320]).try_into().unwrap();
        low::mlkem_compress_d10(out, &polys[i]);
    }
}

/// `ByteEncode_11(Compress_11(poly))` of each of `polys` into each 352 bytes
/// of `out`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < polys.len() <= 4, so 352 * i + 352 <= 1408"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "out is c_1, 352 * K bytes for the K polys"
)]
#[expect(clippy::unwrap_used, reason = "the range is 352 bytes long")]
fn compress_d11_vector(out: &mut [u8], polys: &[Poly]) {
    for i in 0..polys.len() {
        let out = (&mut out[352 * i..352 * i + 352]).try_into().unwrap();
        low::mlkem_compress_d11(out, &polys[i]);
    }
}

/// `Compress_1(x)`, for `x` in `[0, Q)`.
#[expect(
    clippy::manual_range_contains,
    reason = "Aeneas's library has no `Range::contains`"
)]
fn compress_1(x: i16) -> u8 {
    let public = low::ct::into_public(x);
    debug_assert!(0 <= public && public < Q);
    let x = (x as u64) << 1;
    let x = x.wrapping_add(Q_HALF as u64);
    let x = x.wrapping_mul(80635);
    let x = x >> 28;
    (x & 1) as u8
}

impl<V: FixedArray<Poly>> Coeffs<V, Normal> {
    /// K-wise NTT
    #[expect(clippy::indexing_slicing, reason = "i < polys.len()")]
    fn ntt(mut self) -> Coeffs<V, Ntt> {
        let polys = self.0.as_mut();
        for i in 0..polys.len() {
            low::mlkem_ntt(&mut polys[i]);
        }
        Coeffs(self.0, PhantomData)
    }
}

impl Coeffs<Poly, Normal> {
    /// This is `Decompress_1(ByteDecode_1(m))`
    ///
    /// `ByteDecode_1` is just `BytesToBits`.
    /// `Decompress_1` maps set bits to Q/2.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "i < 32 and bit < 8, so i * 8 + bit < N = 256"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "i < 32, the message's length, and i * 8 + bit < N"
    )]
    fn from_message_bits(m: Message) -> Self {
        // The loop overwrites every coefficient. A zero fill would compile
        // to a call to the C library's `memset` on x86_64, outside the
        // checked object; this fill is not one repeated byte, so it stays
        // inline stores on every target.
        let mut r = Self(Poly([Q_HALF; N]), PhantomData);

        for i in 0..32 {
            for bit in 0..8 {
                r.0.0[i * 8 + bit] = ct_select_i16(m.0[i] >> bit & 1, Q_HALF, 0);
            }
        }

        r
    }

    /// This is `ByteEncode_1(Compress_1(m))`
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "i < 32 and bit < 8, so i * 8 + bit < N = 256"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "i < 32, the message's length, and i * 8 + bit < N"
    )]
    fn to_message_bits(&self) -> Message {
        let mut r = Message([0; 32]);

        for i in 0..32 {
            let mut byte = 0;
            for bit in 0..8 {
                byte |= compress_1(self.0.0[i * 8 + bit]) << bit;
            }
            r.0[i] = byte;
        }

        r
    }
}

impl Coeffs<Poly, Normal> {
    /// Simple addition, leaving the sum unreduced
    #[expect(clippy::indexing_slicing, reason = "c < N, both polynomials' length")]
    fn add(mut self, term: &Poly) -> Self {
        // Indexing the bare coefficients, not the polynomial, keeps `term` out
        // of the state Aeneas's translation threads through the loop.
        let term = &term.0;
        for c in 0..N {
            self.0.0[c] = self.0.0[c].wrapping_add(term[c]);
        }
        self
    }

    /// Simple subtraction
    #[expect(clippy::indexing_slicing, reason = "c < N, both polynomials' length")]
    fn sub(mut self, term: &Self) -> Self {
        // Indexing the bare coefficients, not the polynomial, keeps `term` out
        // of the state Aeneas's translation threads through the loop.
        let term = &term.0.0;
        for c in 0..N {
            self.0.0[c] = self.0.0[c].wrapping_sub(term[c]);
        }
        low::mlkem_reduce(&mut self.0);
        self
    }
}

impl<V: FixedArray<Poly>> Coeffs<V, Normal> {
    /// Simple addition, leaving the sum unreduced
    #[expect(
        clippy::indexing_slicing,
        reason = "i < polys.len() = terms.len(), both V, and c < N"
    )]
    fn add(mut self, term: &Self) -> Self {
        let polys = self.0.as_mut();
        let terms = term.0.as_ref();
        for i in 0..polys.len() {
            for c in 0..N {
                polys[i].0[c] = polys[i].0[c].wrapping_add(terms[i].0[c]);
            }
        }
        self
    }
}

/// `SamplePolyCBD_eta(PRF_eta(sigma, n))` into each polynomial of `a`, then
/// of `b`, then of `c`, with `n` counting from `first`, up to eight
/// polynomials at a time.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a, b, and c hold at most 2 * K + 1 <= 9 polynomials and first <= K (0, 2, or K), so the counts and first + done stay below 18"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "t < count <= 8, poly < a.len() picks a, poly < a.len() + b.len() picks b, and otherwise c"
)]
#[expect(
    clippy::unwrap_used,
    reason = "each arm's count is the length of the slices it takes, and each 272-byte sample holds 192"
)]
fn sample_poly_cbd(
    eta: usize,
    sigma: &[u8; 32],
    first: u8,
    a: &mut [Poly],
    b: &mut [Poly],
    c: &mut [Poly],
) {
    let total = a.len() + b.len() + c.len();
    let mut done = 0;
    while done < total {
        let count = if total - done < 8 { total - done } else { 8 };
        let n = first + done as u8;
        match eta {
            2 => {
                let mut inputs = [[0; 40]; 8];
                for t in 0..count {
                    inputs[t][..32].copy_from_slice(sigma);
                    inputs[t][32] = n + t as u8;
                    inputs[t][33] = sha3::SHAKE_PAD_BYTE;
                }

                let mut samples = [[0; 128]; 8];
                match count {
                    1 => sha3::shake256_batch::<1>(
                        inputs[..1].try_into().unwrap(),
                        (&mut samples[..1]).try_into().unwrap(),
                    ),
                    2 => sha3::shake256_batch::<2>(
                        inputs[..2].try_into().unwrap(),
                        (&mut samples[..2]).try_into().unwrap(),
                    ),
                    3 => sha3::shake256_batch::<3>(
                        inputs[..3].try_into().unwrap(),
                        (&mut samples[..3]).try_into().unwrap(),
                    ),
                    4 => sha3::shake256_batch::<4>(
                        inputs[..4].try_into().unwrap(),
                        (&mut samples[..4]).try_into().unwrap(),
                    ),
                    5 => sha3::shake256_batch::<5>(
                        inputs[..5].try_into().unwrap(),
                        (&mut samples[..5]).try_into().unwrap(),
                    ),
                    6 => sha3::shake256_batch::<6>(
                        inputs[..6].try_into().unwrap(),
                        (&mut samples[..6]).try_into().unwrap(),
                    ),
                    7 => sha3::shake256_batch::<7>(
                        inputs[..7].try_into().unwrap(),
                        (&mut samples[..7]).try_into().unwrap(),
                    ),
                    _ => sha3::shake256_batch(&inputs, &mut samples),
                }

                for t in 0..count {
                    let poly = done + t;
                    if poly < a.len() {
                        sample_cbd2(&samples[t], &mut a[poly]);
                    } else if poly < a.len() + b.len() {
                        sample_cbd2(&samples[t], &mut b[poly - a.len()]);
                    } else {
                        sample_cbd2(&samples[t], &mut c[poly - a.len() - b.len()]);
                    }
                }
            }
            3 => {
                let mut inputs = [[0; 33]; 8];
                for t in 0..count {
                    inputs[t][..32].copy_from_slice(sigma);
                    inputs[t][32] = n + t as u8;
                }

                // The 192 bytes each polynomial takes span two blocks.
                let mut samples = [[0; 2 * sha3::SHAKE_256_R_BYTES]; 8];
                sha3::Shake256x8::new(&inputs[..count]).squeeze(&mut samples);

                for t in 0..count {
                    let poly = done + t;
                    if poly < a.len() {
                        sample_cbd3(samples[t].first_chunk().unwrap(), &mut a[poly]);
                    } else if poly < a.len() + b.len() {
                        sample_cbd3(samples[t].first_chunk().unwrap(), &mut b[poly - a.len()]);
                    } else {
                        sample_cbd3(
                            samples[t].first_chunk().unwrap(),
                            &mut c[poly - a.len() - b.len()],
                        );
                    }
                }
            }
            _ => unreachable!(),
        }
        done += count;
    }
}

/// FIPS 203's SamplePolyCBD for η = 2 a byte at a time: adding a byte's even
/// bits to its odd bits sums each adjacent pair at once, giving the two
/// coefficients' four 2-bit halves (`MlKemCoding.cbd2_byte` checks all 256).
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < N / 2 = 128, so 2 * i + 1 < N"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "i < 128 = buf.len(), and 2 * i + 1 < N"
)]
fn sample_cbd2(buf: &[u8; 128], out: &mut Poly) {
    for i in 0..N / 2 {
        let b = buf[i];
        let d = (b & 0x55).wrapping_add((b >> 1) & 0x55);
        out.0[2 * i] = ((d & 3) as i16).wrapping_sub(((d >> 2) & 3) as i16);
        out.0[2 * i + 1] = (((d >> 4) & 3) as i16).wrapping_sub((d >> 6) as i16);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < N / 4 = 64 and j < 4, so 3 * i + 2 < 192, 4 * i + j < N, and 6 * j + 3 < 32"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "i < 64, so 3 * i + 2 < 192 = buf.len() and 4 * i + j < N"
)]
fn sample_cbd3(buf: &[u8; 192], out: &mut Poly) {
    for i in 0..N / 4 {
        let t = u32::from_le_bytes([buf[3 * i], buf[3 * i + 1], buf[3 * i + 2], 0]);
        let d = (t & 0x0024_9249)
            .wrapping_add((t >> 1) & 0x0024_9249)
            .wrapping_add((t >> 2) & 0x0024_9249);

        for j in 0..4 {
            let a = ((d >> (6 * j)) & 0x7) as i16;
            let b = ((d >> (6 * j + 3)) & 0x7) as i16;
            out.0[4 * i + j] = a.wrapping_sub(b);
        }
    }
}

/// Every parameter set's noise for `e_1` and `e_2`.
const ETA2: usize = 2;

const Q: i16 = 3329;
const Q_HALF: i16 = (Q + 1) / 2;
const N: usize = 256;

#[cfg(test)]
mod test;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::test::{Acvp, acvp};

    std::thread_local! {
        /// Whether [`vg_ran`] discards this thread's VG results.
        pub(super) static FORCE_FALLBACK: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    }

    // Splitting a key pair moves its decoded form to the encapsulation key,
    // where VG does not encapsulate, so the pair holds it once; both halves
    // still encapsulate and decapsulate as the whole key does.
    #[test]
    fn split_moves_decoded() {
        fn check<P: Params>() {
            let seed = core::array::from_fn(|i| i as u8);
            let secret = |k: SharedSecret| low::ct::into_public(*k.as_ref());
            let whole = DecapKey::<P>::keygen_internal(&seed);
            let mut dk = DecapKey::<P>::keygen_internal(&seed);
            let rind_keygen = dk.ek_pke.decoded.is_some();
            let ek = dk.split_encapsulation_key();
            assert_eq!(ek.as_bytes().as_ref(), whole.ek_pke.as_bytes().as_ref());
            if vg_encaps::<P>().is_none() {
                assert!(dk.ek_pke.decoded.is_none());
                assert_eq!(ek.decoded.is_some(), rind_keygen);
            } else {
                assert!(ek.decoded.is_none());
                assert_eq!(dk.ek_pke.decoded.is_some(), rind_keygen);
            }
            for i in 0..3u8 {
                let (k, c) = ek.encaps_internal(Message([i; 32]));
                let k = secret(k);
                assert_eq!(secret(dk.decaps_with(&ek, &c)), k);
                assert_eq!(secret(whole.decaps(&c)), k);
            }
        }
        check::<MlKem512>();
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    // Where a VG routine reaches its `SampleNTT` bound, rind's arithmetic
    // computes the same key, ciphertext, and secret: for a key pair VG or
    // rind generated, an encapsulation key with its hash, and one VG parsed,
    // which has none. Where VG runs no routine, both sides are rind's, so it
    // asserts that VG generated and parsed the keys wherever it runs.
    #[test]
    fn fallback_matches_vg() {
        let seed = core::array::from_fn(|i| i as u8);
        let m = || Message([0xa5; 32]);
        let secret = |k: SharedSecret| low::ct::into_public(*k.as_ref());
        let dk = DecapKey::<MlKem768>::keygen_internal(&seed);
        let ek = dk.encapsulation_key();
        let parsed = EncapKey::<MlKem768>::from_bytes(ek.as_bytes()).unwrap();
        // Only VG's routines leave a key without its decoded form.
        assert_eq!(
            dk.ek_pke.decoded.is_none(),
            vg_key_pair::<MlKem768>().is_some()
        );
        assert_eq!(parsed.decoded.is_none(), vg_encaps::<MlKem768>().is_some());
        let (k, c) = ek.encaps_internal(m());
        let k = secret(k);
        assert_eq!(secret(dk.decaps(&c)), k);

        FORCE_FALLBACK.set(true);
        let rind = DecapKey::<MlKem768>::keygen_internal(&seed);
        assert!(rind.ek_pke.decoded.is_some());
        assert_eq!(
            low::ct::into_public(rind.as_bytes()),
            low::ct::into_public(dk.as_bytes())
        );
        assert_eq!(rind.encapsulation_key().as_bytes(), ek.as_bytes());
        for ek in [&ek, &parsed] {
            let (k_ek, c_ek) = ek.encaps_internal(m());
            assert_eq!((secret(k_ek), c_ek.as_ref()), (k, c.as_ref()));
        }
        assert_eq!(secret(dk.decaps(&c)), k);
        assert_eq!(secret(rind.decaps(&c)), k);
        FORCE_FALLBACK.set(false);
    }

    fn acvp_seed(test: &serde_json::Value) -> [u8; 64] {
        [test.hex("d"), test.hex("z")].concat().try_into().unwrap()
    }

    #[test]
    fn acvp_key_gen() {
        fn check<P: Params>(group: &serde_json::Value) {
            for test in group.tests() {
                let dk = DecapKey::<P>::keygen_internal(&acvp_seed(test));
                assert_eq!(
                    dk.encapsulation_key().as_bytes().as_ref(),
                    &test.hex("ek")[..]
                );
                assert_eq!(
                    low::ct::into_public(dk.as_bytes()).as_ref(),
                    &test.hex("dk")[..]
                );
            }
        }

        let mut sets = Vec::new();
        for group in acvp("ML-KEM-keyGen-FIPS203") {
            let set = group.str("parameterSet");
            match set {
                "ML-KEM-512" => check::<MlKem512>(&group),
                "ML-KEM-768" => check::<MlKem768>(&group),
                "ML-KEM-1024" => check::<MlKem1024>(&group),
                other => panic!("unexpected parameter set {other}"),
            }
            sets.push(set.to_string());
        }
        sets.sort();
        sets.dedup();
        assert_eq!(sets, ["ML-KEM-1024", "ML-KEM-512", "ML-KEM-768"]);
    }

    #[test]
    fn acvp_encap_decap() {
        fn check<P: Params>(group: &serde_json::Value) {
            for test in group.tests() {
                let ek = || {
                    EncapKey::<P>::from_bytes(
                        &P::EncapKeyBytes::from_slice(&test.hex("ek")).unwrap(),
                    )
                };
                let dk = || {
                    DecapKey::<P>::from_bytes(
                        &P::DecapKeyBytes::from_slice(&test.hex("dk")).unwrap(),
                    )
                };
                let ciphertext = || Ciphertext::<P>::from_slice(&test.hex("c")).unwrap();
                match (group.str("function"), group.str("keyFormat")) {
                    ("decapsulation", "seed") => {
                        let dk = DecapKey::<P>::keygen_internal(&acvp_seed(test));
                        assert_eq!(
                            low::ct::into_public(dk.as_bytes()).as_ref(),
                            &test.hex("dk")[..]
                        );
                        assert_eq!(
                            low::ct::into_public(*dk.decaps(&ciphertext()).as_ref()),
                            &test.hex("k")[..]
                        );
                    }
                    ("decapsulation", "expanded") => {
                        let k = dk().unwrap().decaps(&ciphertext());
                        assert_eq!(low::ct::into_public(*k.as_ref()), &test.hex("k")[..]);
                    }
                    ("decapsulationKeyCheck", "expanded") => {
                        assert_eq!(
                            dk().is_some(),
                            test.flag("testPassed"),
                            "{}",
                            test.str("reason")
                        );
                    }
                    ("encapsulationKeyCheck", "none") => {
                        assert_eq!(
                            ek().is_ok(),
                            test.flag("testPassed"),
                            "{}",
                            test.str("reason")
                        );
                    }
                    other => panic!("unexpected function {other:?}"),
                }
            }
        }

        let mut sets = Vec::new();
        for group in acvp("ML-KEM-encapDecap-FIPS203-tr1") {
            // `high::kem::acvp_encapsulation_through_the_public_message`
            // replays the encapsulation groups through `kem::Message`.
            if group.str("function") == "encapsulation" {
                continue;
            }
            let set = group.str("parameterSet");
            match set {
                "ML-KEM-512" => check::<MlKem512>(&group),
                "ML-KEM-768" => check::<MlKem768>(&group),
                "ML-KEM-1024" => check::<MlKem1024>(&group),
                other => panic!("unexpected parameter set {other}"),
            }
            sets.push(set.to_string());
        }
        sets.sort();
        sets.dedup();
        assert_eq!(sets, ["ML-KEM-1024", "ML-KEM-512", "ML-KEM-768"]);
    }

    #[test]
    fn shared_secret_debug() {
        assert_eq!(format!("{:?}", SharedSecret([0u8; 32])), "SharedSecret(..)");
    }

    #[test]
    fn pairwise() {
        fn check<P: Params>() {
            let (d, _) = DecapKey::<P>::generate().unwrap();
            let (ess, ct) = d.encapsulation_key().encaps().unwrap();
            let dss = d.decaps(&ct);
            assert_eq!(low::ct::into_public(ess.0), low::ct::into_public(dss.0));
        }
        check::<MlKem512>();
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    #[test]
    fn encaps_modulus_test() {
        fn check<P: Params>() {
            assert_eq!(
                EncapKey::<P>::from_bytes(&P::EncapKeyBytes::filled(0xff)).err(),
                Some(KeyFormatError::MlKemModulus.into())
            );
        }
        check::<MlKem512>();
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    #[test]
    fn decaps_input_check_skips_the_modulus_check() {
        // A decapsulation key whose embedded encapsulation key holds the
        // coefficient q, with that key's hash: FIPS 203's section 7.3 checks
        // only the hash, and ByteDecode_12 reduces q to 0.
        fn check<P: Params>() {
            let mut dk = DecapKey::<P>::keygen_internal(&[0x5a; 64]).as_bytes();
            let dk = dk.as_mut();
            dk[P::K * 384] = 0x01;
            dk[P::K * 384 + 1] = (dk[P::K * 384 + 1] & 0xf0) | 0x0d;
            let ek = P::EncapKeyBytes::from_slice(&dk[P::K * 384..P::K * 768 + 32]).unwrap();
            assert!(EncapKey::<P>::from_bytes(&ek).is_err());
            let mut h = sha3::Sha3_256Context::new();
            h.update(ek.as_ref());
            let h = h.finish();
            dk[P::K * 768 + 32..P::K * 768 + 64].copy_from_slice(&h);
            let key =
                DecapKey::<P>::from_bytes(&P::DecapKeyBytes::from_slice(dk).unwrap()).unwrap();
            assert_eq!(key.ek_pke.h_ek, h);
            assert_eq!(
                key.ek_pke.decoded.as_ref().unwrap().t_hat_coeffs.0.as_ref()[0].0[0],
                0
            );
        }
        check::<MlKem512>();
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    // Each width's decompression undoes compression to within FIPS-203's
    // bound, `round(q / 2^(D + 1))`, and recompresses to the same bits.
    #[test]
    fn decompress_inverts_compress() {
        fn check<const D: usize, const L: usize>(compress: fn(&mut [u8], &Poly)) {
            for start in (0..Q as usize + 7).step_by(N - 7) {
                let poly = Poly(core::array::from_fn(|i| ((start + i) % Q as usize) as i16));
                let mut bytes = [0; 32 * 11];
                compress(&mut bytes[..32 * D], &poly);
                let mut out = Poly::ZERO;
                decompress::<D, L>(bytes[..32 * D].try_into().unwrap(), &mut out);
                let mut again = [0; 32 * 11];
                compress(&mut again[..32 * D], &out);
                assert_eq!(bytes, again, "d{D}, from {start}");
                for (x, y) in poly.0.iter().zip(out.0.iter()) {
                    let diff = (x - y).rem_euclid(Q);
                    let diff = diff.min(Q - diff);
                    assert!(
                        diff <= (Q as i32 + (1 << D)) as i16 / (2 << D),
                        "d{D}, {x} {y}"
                    );
                }
            }
        }
        check::<4, 128>(|r, a| low::mlkem_compress_d4(r.try_into().unwrap(), a));
        check::<5, 160>(|r, a| low::mlkem_compress_d5(r.try_into().unwrap(), a));
        check::<10, 320>(|r, a| low::mlkem_compress_d10(r.try_into().unwrap(), a));
        check::<11, 352>(|r, a| low::mlkem_compress_d11(r.try_into().unwrap(), a));
    }

    // The two-block noise of ML-KEM-512's `eta1 = 3` matches the bitwise
    // definition of `SamplePolyCBD`.
    #[test]
    fn cbd3_matches_definition() {
        let buf: [u8; 192] = core::array::from_fn(|i| (i as u8).wrapping_mul(167) ^ 0x5a);
        let mut got = Poly::ZERO;
        sample_cbd3(&buf, &mut got);
        let bit = |i: usize| ((buf[i / 8] >> (i % 8)) & 1) as i16;
        for (i, coeff) in got.0.iter().enumerate() {
            let x: i16 = (0..3).map(|j| bit(6 * i + j)).sum();
            let y: i16 = (0..3).map(|j| bit(6 * i + 3 + j)).sum();
            assert_eq!(*coeff, x - y, "{i}");
        }
    }

    // What valgrind cannot run, for `admin/ct-qemu`: the Keccak kernels
    // aarch64 runs with SHA3, which valgrind hides, under qemu-aarch64's
    // `max` CPU, and the portable backend on loongarch64, which valgrind has
    // no port for. Encapsulating a secret message takes the one-, two-, and
    // four-way kernels, and decapsulation runs them on the secret key, for a
    // ciphertext it accepts and one it rejects. Each key keeps one public
    // key, so the public matrix is fixed between runs: the first is fixed
    // whole, the second takes its implicit-rejection secret `z` from the
    // seed, and the third, loaded from its encoding, also takes another
    // key's secret vector but in the extreme run, so the ciphertext it
    // decapsulates is accepted in one run and implicitly rejected in the
    // other. Every parameter set runs, for ML-KEM-512's two-block noise. On
    // aarch64, interleaved ML-KEM-768 key generation also runs traced with a
    // fixed public `rho` and seed-dependent `sigma` so matrix rejection
    // sampling traces identically while secret noise varies.
    #[cfg(any(rind_backend = "aarch64", rind_backend = "portable"))]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_mlkem() {
        use crate::low::ct_qemu;

        fn check<P: Params>(seed: &[u8]) {
            let dk = DecapKey::<P>::keygen_internal(&[0x5a; 64]);
            let m = Message(core::array::from_fn(|i| seed[i % seed.len()]));
            let (_, c) = ct_qemu::traced(|| dk.ek_pke.encaps_internal(m));
            ct_qemu::traced(|| dk.decaps(&c));
            let mut c = c.0;
            c.as_mut()[0] ^= 1;
            ct_qemu::traced(|| dk.decaps(&Ciphertext(c.clone())));

            let dk = DecapKey::<P>::keygen_internal(&core::array::from_fn(|i| match i {
                ..32 => 0x5a,
                _ => seed[i % seed.len()],
            }));
            let (_, c) = dk.ek_pke.encaps_internal(Message([0xa5; 32]));
            ct_qemu::traced(|| dk.decaps(&c));
            let mut c = c.0;
            c.as_mut()[0] ^= 1;
            ct_qemu::traced(|| dk.decaps(&Ciphertext(c.clone())));

            let mut bytes = dk.as_bytes();
            // Built in both runs, so each lays out the heap alike.
            let other =
                DecapKey::<P>::keygen_internal(&core::array::from_fn(|i| seed[i % seed.len()]));
            if !ct_qemu::extreme() {
                let dk_pke = P::K * 384;
                bytes.as_mut()[..dk_pke].copy_from_slice(&other.as_bytes().as_ref()[..dk_pke]);
            }
            let (_, c) = dk.ek_pke.encaps_internal(Message([0xa5; 32]));
            let dk = ct_qemu::traced(|| DecapKey::<P>::parse(&bytes).unwrap());
            ct_qemu::traced(|| dk.decaps(&c));
        }

        #[cfg(rind_backend = "aarch64")]
        assert!(std::arch::is_aarch64_feature_detected!("sha3"), "SHA3");
        let seed = ct_qemu::seed().to_le_bytes();
        check::<MlKem512>(&seed);
        check::<MlKem768>(&seed);
        check::<MlKem1024>(&seed);

        // Interleaved ML-KEM-768 keygen on non-Apple aarch64 with SHA3:
        // keep public `rho` fixed so matrix rejection sampling traces alike
        // while secret `sigma` varies with the seed.
        #[cfg(rind_backend = "aarch64")]
        {
            assert!(low::mlkem_keygen_interleaves());
            let rho = [0x5a; 32];
            let sigma = core::array::from_fn(|i| seed[i % seed.len()]);
            ct_qemu::traced(|| DecapKey::<MlKem768>::kpke_keygen_interleaved(&rho, &sigma));
        }
    }

    // Valgrind and BINSEC run no AVX-512, so neither reaches
    // pyca/verified-garbage's ML-KEM-768 key generation and decapsulation,
    // nor its AVX-512 encapsulation. Each routine's leakage is VG's proven
    // contract, which `Rind.X86_64.VgMlKem768Ct` imports; these check the
    // Rust around them, as it runs where the CPU has AVX-512: the tests
    // force the routines' CPU check, and `admin/ct-binsec` stubs each
    // routine by its contract (`CONTRACTS`), so that its outputs are fresh
    // secrets and a secret `ρ` it is given fails. The region generates a key
    // from a secret seed, encapsulates a secret message to its public key,
    // with the key's hash, and to the same key parsed, without it, and
    // decapsulates the ciphertext. A VG routine fails only at a `SampleNTT`
    // bound reached on `ρ`, which is public, so the stubs succeed; with
    // `fallback`, encapsulation and decapsulation then discard what they
    // returned, and run rind's arithmetic on the key VG generated.
    #[cfg(rind_backend = "x86_64")]
    fn mlkem768_vg(fallback: bool) {
        use low::ct::into_secret;

        low::force_vg_contracts();
        let parsed = EncapKey::<MlKem768>::from_bytes(
            DecapKey::<MlKem768>::keygen_internal(&[1; 64])
                .encapsulation_key()
                .as_bytes(),
        )
        .unwrap();
        low::ct_binsec::checked(|| {
            let dk = DecapKey::<MlKem768>::keygen_internal(&into_secret([1; 64]));
            assert!(dk.ek_pke.decoded.is_none(), "VG's key generation ran");
            FORCE_FALLBACK.set(fallback);
            let m = || Message(into_secret([2; 32]));
            let (_, c) = dk.encapsulation_key().encaps_internal(m());
            core::hint::black_box(parsed.encaps_internal(m()));
            let k = dk.decaps(&c);
            FORCE_FALLBACK.set(false);
            k
        });
    }

    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_mlkem768_vg() {
        mlkem768_vg(false);
    }

    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_mlkem768_vg_fallback() {
        mlkem768_vg(true);
    }
}
