// Ported from the SPHINCS+ team's FIPS 205 code, which its authors placed in
// the public domain.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SLH-DSA, as FIPS 205 specifies it: a port of the SPHINCS+ team's code
//! (`sphincs/sphincsplus`, branch `bas/fips205`), its `sign.c`, `fors.c`,
//! `wots.c`, and `merkle.c`, with the multi-lane tree hashing of its AVX2
//! builds (`treehashx4` and `treehashx8`), which builds each tree a group of
//! lanes of adjacent nodes at a time, here recursively, as FIPS 205's
//! `xmss_node` and `fors_node` do one node at a time.
//!
//! SHAKE hashes four lanes at once, or eight on x86_64 with AVX-512, whose
//! one-block hashes run XKCP's four-way Keccak-f with AVX2 and rind's
//! eight-way one with AVX-512 (see `mid::sha3::shake256_xn`), and the
//! SHA-2 sets run eight SHA-256 hashes at once, which AVX2 does without the
//! SHA extensions.
//!
//! A signature reveals its randomiser `R`, so the indices the message digest
//! picks, and every tree root each layer signs, which verification
//! recomputes. Signing declassifies them as it derives them; what stays
//! secret is `SK.seed` and `SK.prf`, and the chain values and leaves they
//! derive, which only constant-time hashes touch.

// The algorithms count indices, rather than zip iterators, pass closures,
// return from inside loops, or pick a mutable borrow by a condition, since
// their proof is about Aeneas's translation, which takes none of these.
#![allow(
    clippy::needless_range_loop,
    reason = "Aeneas translates no iterator adapter"
)]

use alloc::boxed::Box;
use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::Error;
use crate::error::KeyFormatError;
use crate::low::{self, Entry, UpdateBlocks};
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::sha2::{Sha256Context, Sha256State, Sha512Context, Sha512State};
use crate::mid::sha3::{Shake256Sponge, shake256_xn};
use crate::mid::util::ByteArray;

/// The largest `n`, the hash output length.
const MAX_N: usize = 32;
/// The largest `len`, the WOTS+ chains per key: `2n + 3` with `lg_w = 4`.
const MAX_LEN: usize = 2 * MAX_N + 3;
/// The largest FORS tree height `a`, and so the tallest tree hashed.
const MAX_A: usize = 14;
/// The largest FORS tree count `k`.
const MAX_K: usize = 35;
/// The largest message digest length `m`.
const MAX_M: usize = 49;
/// The most hashes run at once: eight SHAKE with AVX-512 or eight SHA-256.
const MAX_LANES: usize = 8;
/// The Winternitz parameter `w`, for `lg_w = 4`.
const W: u32 = 16;
// A chain's `w - 1` hashes alternate buffers, which `WotsLeaves` reads its
// end from.
const _: () = assert!(W == 16);

macro_rules! sets {
    ($($(#[$doc:meta])* $set:ident,)*) => {$(
        $(#[$doc])*
        #[derive(Debug)]
        pub enum $set {}
    )*};
}

sets! {
    /// SLH-DSA-SHA2-128s, as standardised by FIPS 205.
    SlhDsaSha2_128s,
    /// SLH-DSA-SHA2-128f, as standardised by FIPS 205.
    SlhDsaSha2_128f,
    /// SLH-DSA-SHA2-192s, as standardised by FIPS 205.
    SlhDsaSha2_192s,
    /// SLH-DSA-SHA2-192f, as standardised by FIPS 205.
    SlhDsaSha2_192f,
    /// SLH-DSA-SHA2-256s, as standardised by FIPS 205.
    SlhDsaSha2_256s,
    /// SLH-DSA-SHA2-256f, as standardised by FIPS 205.
    SlhDsaSha2_256f,
    /// SLH-DSA-SHAKE-128s, as standardised by FIPS 205.
    SlhDsaShake128s,
    /// SLH-DSA-SHAKE-128f, as standardised by FIPS 205.
    SlhDsaShake128f,
    /// SLH-DSA-SHAKE-192s, as standardised by FIPS 205.
    SlhDsaShake192s,
    /// SLH-DSA-SHAKE-192f, as standardised by FIPS 205.
    SlhDsaShake192f,
    /// SLH-DSA-SHAKE-256s, as standardised by FIPS 205.
    SlhDsaShake256s,
    /// SLH-DSA-SHAKE-256f, as standardised by FIPS 205.
    SlhDsaShake256f,
}

/// A FIPS 205 parameter set: its hash family and dimensions, with the arrays
/// its keys fill, which stable Rust cannot size from the constants.
///
/// Its bounds, like [`ByteArray`]'s, let a generic caller rely on the auto
/// traits every key and signature has.
pub trait Params: fmt::Debug + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static {
    /// SHAKE256 rather than SHA-2.
    #[doc(hidden)]
    const SHAKE: bool;
    /// `n`, the hash output length.
    #[doc(hidden)]
    const N: usize;
    /// `h`, the hypertree's height.
    #[doc(hidden)]
    const H: usize;
    /// `d`, the hypertree's layers.
    #[doc(hidden)]
    const D: usize;
    /// `a`, each FORS tree's height.
    #[doc(hidden)]
    const A: usize;
    /// `k`, the FORS trees.
    #[doc(hidden)]
    const K: usize;

    /// `h'`, each XMSS tree's height.
    #[doc(hidden)]
    const HP: usize = Self::H / Self::D;
    /// `len`, the WOTS+ chains per key.
    #[doc(hidden)]
    const LEN: usize = 2 * Self::N + 3;
    /// A FORS signature's length.
    #[doc(hidden)]
    const FORS_LEN: usize = Self::K * (Self::A + 1) * Self::N;
    /// An XMSS signature's length: a WOTS+ signature and an authentication
    /// path.
    #[doc(hidden)]
    const XMSS_LEN: usize = (Self::LEN + Self::HP) * Self::N;
    /// A signature's length.
    #[doc(hidden)]
    const SIG_LEN: usize = Self::N + Self::FORS_LEN + Self::D * Self::XMSS_LEN;

    /// `PK.seed || PK.root`, FIPS 205's public key encoding.
    #[doc(hidden)]
    type PublicKey: ByteArray;
    /// `SK.seed || SK.prf || PK.seed || PK.root`, FIPS 205's private key
    /// encoding.
    #[doc(hidden)]
    type SecretKey: ByteArray;
}

macro_rules! params {
    ($(
        $set:ident: $family:ident, n = $n:literal, h = $h:literal, d = $d:literal,
        a = $a:literal, k = $k:literal, m = $m:literal, sig = $sig:literal;
    )*) => {$(
        impl Params for $set {
            const SHAKE: bool = params!(@shake $family);
            const N: usize = $n;
            const H: usize = $h;
            const D: usize = $d;
            const A: usize = $a;
            const K: usize = $k;
            type PublicKey = [u8; 2 * $n];
            type SecretKey = [u8; 4 * $n];
        }

        // FIPS 205's table 2.
        const _: () = {
            assert!(<$set as Params>::SIG_LEN == $sig);
            assert!(digest_len::<$set>() == $m && $m <= MAX_M);
            assert!($n <= MAX_N && $a <= MAX_A && $k <= MAX_K);
            assert!(<$set as Params>::HP * $d == $h);
            // The trees hash a whole group of lanes at their foot.
            assert!(1 << <$set as Params>::HP >= MAX_LANES && 1 << $a >= MAX_LANES);
            // MGF1's digest takes at most two of SHA-2's blocks.
            assert!($m <= 2 * if $n < 24 { 32 } else { 64 });
        };
    )*};
    (@shake Sha2) => { false };
    (@shake Shake) => { true };
}

params! {
    SlhDsaSha2_128s: Sha2, n = 16, h = 63, d = 7, a = 12, k = 14, m = 30, sig = 7856;
    SlhDsaSha2_128f: Sha2, n = 16, h = 66, d = 22, a = 6, k = 33, m = 34, sig = 17088;
    SlhDsaSha2_192s: Sha2, n = 24, h = 63, d = 7, a = 14, k = 17, m = 39, sig = 16224;
    SlhDsaSha2_192f: Sha2, n = 24, h = 66, d = 22, a = 8, k = 33, m = 42, sig = 35664;
    SlhDsaSha2_256s: Sha2, n = 32, h = 64, d = 8, a = 14, k = 22, m = 47, sig = 29792;
    SlhDsaSha2_256f: Sha2, n = 32, h = 68, d = 17, a = 9, k = 35, m = 49, sig = 49856;
    SlhDsaShake128s: Shake, n = 16, h = 63, d = 7, a = 12, k = 14, m = 30, sig = 7856;
    SlhDsaShake128f: Shake, n = 16, h = 66, d = 22, a = 6, k = 33, m = 34, sig = 17088;
    SlhDsaShake192s: Shake, n = 24, h = 63, d = 7, a = 14, k = 17, m = 39, sig = 16224;
    SlhDsaShake192f: Shake, n = 24, h = 66, d = 22, a = 8, k = 33, m = 42, sig = 35664;
    SlhDsaShake256s: Shake, n = 32, h = 64, d = 8, a = 14, k = 22, m = 47, sig = 29792;
    SlhDsaShake256f: Shake, n = 32, h = 68, d = 17, a = 9, k = 35, m = 49, sig = 49856;
}

/// `m`, the message digest's length: the FORS indices, then the tree and
/// leaf indices.
const fn digest_len<P: Params>() -> usize {
    const { (P::K * P::A).div_ceil(8) + (P::H - P::HP).div_ceil(8) + P::HP.div_ceil(8) }
}

/// The hashes a parameter set runs at once: SHAKE four, or eight where the
/// CPU's Keccak-f takes eight states, and SHA-256 eight.
fn lanes<P: Params>() -> usize {
    if P::SHAKE && !low::sha3_keccak8x_available() {
        4
    } else {
        8
    }
}

/// A key pair: FIPS 205's private key encoding, whose second half is the
/// public key.
///
/// It wipes its whole value on drop.
pub(crate) struct KeyPair<P: Params> {
    secret_key: P::SecretKey,
}

impl<P: Params> KeyPair<P> {
    /// Generates a key pair from the system random source.
    pub(crate) fn generate() -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let n = P::N;
        let mut seeds = [0u8; 3 * MAX_N];
        let (seeds, _) = seeds.split_at_mut(const { 3 * P::N });
        SystemRandom.fill(seeds)?;
        let (sk_seed, rest) = seeds.split_at(n);
        let (sk_prf, pk_seed) = rest.split_at(n);
        Ok(Self::from_seeds(sk_seed, sk_prf, pk_seed))
    }

    /// FIPS 205's `slh_keygen_internal`: the key pair `SK.seed`, `SK.prf`,
    /// and `PK.seed` make, each `n` bytes.
    pub(crate) fn from_seeds(sk_seed: &[u8], sk_prf: &[u8], pk_seed: &[u8]) -> Self {
        let _entry = Entry::new_secret();
        let n = P::N;
        let mut key = Self {
            secret_key: P::SecretKey::zeroed(),
        };
        let (secret, public) = key.secret_key.as_mut().split_at_mut(const { 2 * P::N });
        let (sk_seed_out, sk_prf_out) = secret.split_at_mut(n);
        let (pk_seed_out, pk_root) = public.split_at_mut(n);
        sk_seed_out.copy_from_slice(sk_seed);
        sk_prf_out.copy_from_slice(sk_prf);
        pk_seed_out.copy_from_slice(pk_seed);
        low::ct::secret_slice(secret);
        let (sk_seed, _) = secret.split_at(n);
        let root = top_root::<P>(sk_seed, pk_seed_out);
        pk_root.copy_from_slice(root.split_at(n).0);
        key
    }

    /// Loads FIPS 205's private key encoding, refusing one whose `PK.root`
    /// is not the root its seeds make, so whose signatures its public key
    /// would never verify.
    pub(crate) fn from_secret_key(sk: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let n = P::N;
        if sk.len() != const { 4 * P::N } {
            return Err(KeyFormatError::WrongLength.into());
        }
        let (sk_seed, rest) = sk.split_at(n);
        let (sk_prf, rest) = rest.split_at(n);
        let (pk_seed, pk_root) = rest.split_at(n);
        let key = Self::from_seeds(sk_seed, sk_prf, pk_seed);
        match key.public_key().split_at(n).1 == pk_root {
            true => Ok(key),
            false => Err(KeyFormatError::MismatchedPublicKey.into()),
        }
    }

    /// FIPS 205's private key encoding.
    pub(crate) fn secret_key(&self) -> &P::SecretKey {
        &self.secret_key
    }

    /// FIPS 205's public key encoding, `PK.seed || PK.root`.
    pub(crate) fn public_key(&self) -> &[u8] {
        self.secret_key.as_ref().split_at(const { 2 * P::N }).1
    }

    /// Signs `prefix || message` with fresh randomness: FIPS 205's
    /// `slh_sign_internal`, which pure SLH-DSA calls with the prefix
    /// `0 || len(context) || context`.
    pub(crate) fn sign(&self, prefix: &[u8], message: &[u8]) -> Result<Box<[u8]>, Error> {
        let _entry = Entry::new_secret();
        let mut addrnd = [0u8; MAX_N];
        let (addrnd, _) = addrnd.split_at_mut(P::N);
        SystemRandom.fill(addrnd)?;
        low::ct::secret_slice(addrnd);
        Ok(self.sign_internal(prefix, message, addrnd))
    }

    /// FIPS 205's `slh_sign_internal` with randomness `addrnd`, `n` bytes.
    pub(crate) fn sign_internal(&self, prefix: &[u8], message: &[u8], addrnd: &[u8]) -> Box<[u8]> {
        let _entry = Entry::new_secret();
        let mut signature = alloc::vec![0u8; P::SIG_LEN].into_boxed_slice();
        sign_internal::<P>(
            self.secret_key.as_ref(),
            prefix,
            message,
            addrnd,
            &mut signature,
        );
        low::ct::public_slice(&mut signature);
        signature
    }
}

impl<P: Params> Drop for KeyPair<P> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl<P: Params> low::Zeroable for KeyPair<P> {}

/// Verifies `signature` over `prefix || message` under public key `pk`:
/// FIPS 205's `slh_verify_internal`, which pure SLH-DSA calls with the
/// prefix `0 || len(context) || context`.
pub(crate) fn verify<P: Params>(
    pk: &[u8],
    prefix: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<(), Error> {
    let _entry = Entry::new_public();
    let n = P::N;
    if pk.len() != const { 2 * P::N } || signature.len() != P::SIG_LEN {
        return Err(Error::BadSignature);
    }
    let (pk_seed, pk_root) = pk.split_at(n);
    let hasher = Hasher::<P>::new(pk_seed, [0; MAX_N].split_at(n).0);

    let (r, signature) = signature.split_at(n);
    let (md, tree, idx_leaf) = hash_message::<P>(r, pk_seed, pk_root, prefix, message);

    let mut fors_addr = Address::new(FORS_TREE);
    fors_addr.set_tree(tree);
    fors_addr.set_keypair(idx_leaf);
    let (fors, layers) = signature.split_at(P::FORS_LEN);
    let fors_pk = fors_pk_from_sig::<P>(&hasher, fors, &md, &fors_addr);
    let root = ht_verify::<P>(&hasher, layers, fors_pk, tree, idx_leaf);

    match root.split_at(n).0 == pk_root {
        true => Ok(()),
        false => Err(Error::BadSignature),
    }
}

/// `PK.root`, the root of the top XMSS tree.
fn top_root<P: Params>(sk_seed: &[u8], pk_seed: &[u8]) -> [u8; MAX_N] {
    let hasher = Hasher::<P>::new(pk_seed, sk_seed);
    let mut top_tree_addr = Address::new(TREE);
    let mut wots_addr = Address::new(WOTS_HASH);
    top_tree_addr.set_layer(const { P::D as u32 - 1 });
    wots_addr.set_layer(const { P::D as u32 - 1 });
    // Leaf `u32::MAX` is none, so no signature or authentication path is
    // written.
    let mut unused = [0u8; (MAX_LEN + MAX_A) * MAX_N];
    let mut root = [0u8; MAX_N];
    merkle_sign::<P>(
        &hasher,
        unused.split_at_mut(P::XMSS_LEN).0,
        &mut root,
        &wots_addr,
        &top_tree_addr,
        u32::MAX,
    );
    low::ct::into_public(root)
}

#[expect(
    clippy::indexing_slicing,
    reason = "callers pass room for R and FORS's signature at least"
)]
fn sign_internal<P: Params>(
    sk: &[u8],
    prefix: &[u8],
    message: &[u8],
    addrnd: &[u8],
    signature: &mut [u8],
) {
    let n = P::N;
    let (sk_seed, sk) = sk.split_at(n);
    let (sk_prf, pk) = sk.split_at(n);
    let (pk_seed, pk_root) = pk.split_at(n);
    let hasher = Hasher::<P>::new(pk_seed, sk_seed);

    // `R` is the signature's first `n` bytes.
    let r = low::ct::into_public(prf_msg::<P>(sk_prf, addrnd, prefix, message));
    let (r, _) = r.split_at(n);
    signature[..n].copy_from_slice(r);
    let (md, tree, idx_leaf) = hash_message::<P>(r, pk_seed, pk_root, prefix, message);

    let mut fors_addr = Address::new(FORS_TREE);
    fors_addr.set_tree(tree);
    fors_addr.set_keypair(idx_leaf);
    let (fors, layers) = signature[n..].split_at_mut(P::FORS_LEN);
    // Each root is public: the next layer signs it, and verification
    // recomputes it.
    let fors_pk = low::ct::into_public(fors_sign::<P>(&hasher, fors, &md, &fors_addr));
    ht_sign::<P>(&hasher, layers, fors_pk, tree, idx_leaf);
}

/// FIPS 205's `ht_sign`: signs `root` with the hypertree's XMSS key pair
/// `idx_leaf` of tree `tree` at the bottom layer, then each layer's root
/// with the key pair the tree's index picks a layer up, writing the XMSS
/// signatures to `layers`: `d` of them, or fewer where a test makes room for
/// fewer.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "layer < layers.len() / XMSS_LEN, so (layer + 1) * XMSS_LEN <= layers.len()"
)]
fn ht_sign<P: Params>(
    hasher: &Hasher<P>,
    layers: &mut [u8],
    mut root: [u8; MAX_N],
    mut tree: u64,
    mut idx_leaf: u32,
) {
    let mut wots_addr = Address::new(WOTS_HASH);
    let mut tree_addr = Address::new(TREE);
    for layer in 0..layers.len() / P::XMSS_LEN {
        tree_addr.set_layer(layer as u32);
        tree_addr.set_tree(tree);
        wots_addr.copy_subtree(&tree_addr);
        wots_addr.set_keypair(idx_leaf);
        merkle_sign::<P>(
            hasher,
            &mut layers[layer * P::XMSS_LEN..(layer + 1) * P::XMSS_LEN],
            &mut root,
            &wots_addr,
            &tree_addr,
            idx_leaf,
        );
        root = low::ct::into_public(root);

        idx_leaf = (tree & const { (1 << P::HP) - 1 }) as u32;
        tree >>= P::HP;
    }
}

/// FIPS 205's `ht_verify` but for its last comparison: the hypertree's root
/// that `layers`, `d` XMSS signatures, make for `root` under key pair
/// `idx_leaf` of tree `tree` at the bottom layer.
fn ht_verify<P: Params>(
    hasher: &Hasher<P>,
    mut layers: &[u8],
    mut root: [u8; MAX_N],
    mut tree: u64,
    mut idx_leaf: u32,
) -> [u8; MAX_N] {
    let mut wots_addr = Address::new(WOTS_HASH);
    let mut tree_addr = Address::new(TREE);
    let mut wots_pk_addr = Address::new(WOTS_PK);
    for layer in 0..P::D {
        let (xmss, rest) = layers.split_at(P::XMSS_LEN);
        layers = rest;
        tree_addr.set_layer(layer as u32);
        tree_addr.set_tree(tree);
        wots_addr.copy_subtree(&tree_addr);
        wots_addr.set_keypair(idx_leaf);
        wots_pk_addr.copy_keypair(&wots_addr);

        let (wots, auth_path) = xmss.split_at(const { P::LEN * P::N });
        let mut wots_pk = [0u8; MAX_LEN * MAX_N];
        let (wots_pk, _) = wots_pk.split_at_mut(const { P::LEN * P::N });
        wots_pk_from_sig::<P>(hasher, wots_pk, wots, &root, &wots_addr);
        let leaf = hasher.thash1(wots_pk, &wots_pk_addr);
        root = compute_root::<P>(hasher, &leaf, idx_leaf, 0, auth_path, P::HP, &mut tree_addr);

        idx_leaf = (tree & const { (1 << P::HP) - 1 }) as u32;
        tree >>= P::HP;
    }
    root
}

/// `H_msg(R, PK.seed, PK.root, prefix || message)`, split into the FORS
/// message digest, the hypertree's tree index, and its leaf index.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "m <= MAX_M, and len < m <= 2 * len in the second block's branch (params! asserts m <= 2 * len)"
)]
fn hash_message<P: Params>(
    r: &[u8],
    pk_seed: &[u8],
    pk_root: &[u8],
    prefix: &[u8],
    message: &[u8],
) -> ([u8; MAX_M], u64, u32) {
    let m = digest_len::<P>();
    let mut digest = [0u8; MAX_M];
    if P::SHAKE {
        shake256(&[r, pk_seed, pk_root, prefix, message], &mut digest[..m]);
    } else {
        // MGF1-SHA-X(R || PK.seed || SHA-X(R || PK.seed || PK.root || M), m),
        // whose `m` bytes take one or two blocks.
        let (inner, len) = sha2::<P>(&[r, pk_seed, pk_root, prefix, message]);
        let (block, _) = sha2::<P>(&[r, pk_seed, &inner[..len], &0u32.to_be_bytes()]);
        if m <= len {
            digest[..m].copy_from_slice(&block[..m]);
        } else {
            digest[..len].copy_from_slice(&block[..len]);
            let (block, _) = sha2::<P>(&[r, pk_seed, &inner[..len], &1u32.to_be_bytes()]);
            digest[len..m].copy_from_slice(&block[..m - len]);
        }
    }

    let md_len = const { (P::K * P::A).div_ceil(8) };
    let tree_len = const { (P::H - P::HP).div_ceil(8) };
    let (_, rest) = digest.split_at(md_len);
    let (tree_bytes, rest) = rest.split_at(tree_len);
    let (leaf_bytes, _) = rest.split_at(const { P::HP.div_ceil(8) });
    let tree = to_int(tree_bytes) & const { u64::MAX >> (64 - (P::H - P::HP)) };
    let leaf = to_int(leaf_bytes) & const { (1 << P::HP) - 1 };
    (digest, tree, leaf as u32)
}

/// SHAKE256 of `parts` in turn, filling `output`.
fn shake256(parts: &[&[u8]], output: &mut [u8]) {
    let mut sponge = Shake256Sponge::new();
    absorb(&mut sponge, parts, 0);
    sponge.finish().squeeze(output);
}

// Each of these takes `parts` from `i` in turn, by recursion, which Aeneas
// translates over a slice of borrows where it translates no loop.

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < parts.len()"
)]
fn absorb(sponge: &mut Shake256Sponge, parts: &[&[u8]], i: usize) {
    if i < parts.len() {
        sponge.absorb(parts[i]);
        absorb(sponge, parts, i + 1);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < parts.len()"
)]
fn sha256_update(ctx: &mut Sha256Context, parts: &[&[u8]], i: usize) {
    if i < parts.len() {
        ctx.update(parts[i]);
        sha256_update(ctx, parts, i + 1);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < parts.len()"
)]
fn sha512_update(ctx: &mut Sha512Context, parts: &[&[u8]], i: usize) {
    if i < parts.len() {
        ctx.update(parts[i]);
        sha512_update(ctx, parts, i + 1);
    }
}

/// `PRF_msg(SK.prf, opt_rand, prefix || message)`: `R`, the randomiser.
fn prf_msg<P: Params>(
    sk_prf: &[u8],
    opt_rand: &[u8],
    prefix: &[u8],
    message: &[u8],
) -> [u8; MAX_N] {
    let mut r = [0u8; MAX_N];
    if P::SHAKE {
        shake256(&[sk_prf, opt_rand, prefix, message], r.split_at_mut(P::N).0);
    } else {
        // HMAC-SHA-X(SK.prf, opt_rand || prefix || message), whose key is
        // shorter than a block.
        let block = sha2_block::<P>();
        let inner_pad = hmac_pad(sk_prf, 0x36);
        let outer_pad = hmac_pad(sk_prf, 0x5c);
        let (inner, len) = sha2::<P>(&[inner_pad.split_at(block).0, opt_rand, prefix, message]);
        let (outer, _) = sha2::<P>(&[outer_pad.split_at(block).0, inner.split_at(len).0]);
        r.split_at_mut(P::N)
            .0
            .copy_from_slice(outer.split_at(P::N).0);
    }
    r
}

/// HMAC's key `key`, at most `MAX_N` bytes, XORed into a block of `byte`s.
#[expect(clippy::indexing_slicing, reason = "i < key.len() <= MAX_N < 128")]
fn hmac_pad(key: &[u8], byte: u8) -> [u8; 128] {
    let mut pad = [byte; 128];
    for i in 0..key.len() {
        pad[i] ^= key[i];
    }
    pad
}

/// SHA-256 of `parts`, concatenated, for the sets of security category 1,
/// else SHA-512, and its output length.
fn sha2<P: Params>(parts: &[&[u8]]) -> ([u8; 64], usize) {
    let mut digest = [0u8; 64];
    if P::N < 24 {
        let mut ctx = Sha256Context::new();
        sha256_update(&mut ctx, parts, 0);
        digest[..32].copy_from_slice(&ctx.finish());
        (digest, 32)
    } else {
        let mut ctx = Sha512Context::new();
        sha512_update(&mut ctx, parts, 0);
        digest.copy_from_slice(&ctx.finish());
        (digest, 64)
    }
}

/// The block length of [`sha2`]'s hash.
const fn sha2_block<P: Params>() -> usize {
    if P::N < 24 { 64 } else { 128 }
}

/// `bytes`, at most eight, as a big-endian integer.
#[expect(clippy::indexing_slicing, reason = "i < bytes.len()")]
fn to_int(bytes: &[u8]) -> u64 {
    let mut total = 0u64;
    for i in 0..bytes.len() {
        total = (total << 8) | u64::from(bytes[i]);
    }
    total
}

/// The WOTS+ chain lengths that sign `message`, `n` bytes: its base-16
/// digits, then their checksum's three.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < n <= message.len(), so 2i + 1 < 2n and 2n + 2 < len <= MAX_LEN; each digit's complement is at most 15, so the at most 64 of them sum below 2^10"
)]
fn chain_lengths<P: Params>(message: &[u8]) -> [u8; MAX_LEN] {
    let mut lengths = [0u8; MAX_LEN];
    // Each digit's `w - 1 - digit`, which for a digit below `w = 16` is its
    // complement in four bits, summed.
    let mut checksum = 0u32;
    for i in 0..P::N {
        let (high, low) = (message[i] >> 4, message[i] & 0xf);
        lengths[2 * i] = high;
        lengths[2 * i + 1] = low;
        checksum += u32::from(high ^ 0xf) + u32::from(low ^ 0xf);
    }
    let len1 = const { 2 * P::N };
    lengths[len1] = (checksum >> 8) as u8 & 0xf;
    lengths[len1 + 1] = (checksum >> 4) as u8 & 0xf;
    lengths[len1 + 2] = checksum as u8 & 0xf;
    lengths
}

/// Signs `root` with the WOTS+ key at leaf `idx_leaf` of the XMSS tree
/// `tree_addr` names, writing the signature and the authentication path to
/// `xmss`, and replaces `root` with the tree's root.
///
/// Leaf `u32::MAX` signs nothing, for key generation's root.
#[expect(clippy::indexing_slicing, reason = "j < MAX_LANES")]
fn merkle_sign<P: Params>(
    hasher: &Hasher<P>,
    xmss: &mut [u8],
    root: &mut [u8; MAX_N],
    wots_addr: &Address,
    tree_addr: &Address,
    idx_leaf: u32,
) {
    let (wots_sig, auth_path) = xmss.split_at_mut(const { P::LEN * P::N });
    let mut leaves = Leaves::Wots(WotsLeaves::new(
        wots_addr,
        idx_leaf,
        chain_lengths::<P>(&root[..]),
    ));
    let mut tree_addrs = [Address::new(TREE); MAX_LANES];
    for j in 0..MAX_LANES {
        tree_addrs[j].copy_subtree(tree_addr);
    }
    *root = treehash::<P>(
        hasher,
        &mut leaves,
        auth_path,
        idx_leaf,
        0,
        P::HP as u32,
        &mut tree_addrs,
    );
    if let Leaves::Wots(wots) = &leaves {
        wots_sig.copy_from_slice(wots.sig.split_at(const { P::LEN * P::N }).0);
    }
}

/// What makes a tree's leaves for [`treehash`], a group of lanes at a time.
#[expect(
    clippy::large_enum_variant,
    reason = "one lives on the stack for each tree built"
)]
enum Leaves {
    Wots(WotsLeaves),
    Fors(ForsLeaves),
}

impl Leaves {
    /// The leaves from `leaf_idx`, one a lane, into `leaves`.
    fn leaves<P: Params>(
        &mut self,
        hasher: &Hasher<P>,
        leaves: &mut [[u8; MAX_N]; MAX_LANES],
        leaf_idx: u32,
    ) {
        match self {
            Self::Wots(wots) => wots.leaves(hasher, leaves, leaf_idx),
            Self::Fors(fors) => fors.leaves(hasher, leaves, leaf_idx),
        }
    }
}

/// An XMSS tree's leaves, the WOTS+ public keys, whose chains also sign
/// `steps` for leaf `sign_leaf`, into `sig`.
struct WotsLeaves {
    /// Each lane's WOTS+ hash address, in the tree.
    leaf_addrs: [Address; MAX_LANES],
    /// Each lane's WOTS+ public key compression address, in the tree.
    pk_addrs: [Address; MAX_LANES],
    sign_leaf: u32,
    /// The chain lengths that sign the message.
    steps: [u8; MAX_LEN],
    /// The signature: `len` chains of `n` bytes.
    sig: [u8; MAX_LEN * MAX_N],
}

impl WotsLeaves {
    #[expect(clippy::indexing_slicing, reason = "j < MAX_LANES")]
    fn new(wots_addr: &Address, sign_leaf: u32, steps: [u8; MAX_LEN]) -> Self {
        let mut leaves = Self {
            leaf_addrs: [Address::new(WOTS_HASH); MAX_LANES],
            pk_addrs: [Address::new(WOTS_PK); MAX_LANES],
            sign_leaf,
            steps,
            sig: [0; MAX_LEN * MAX_N],
        };
        for j in 0..MAX_LANES {
            leaves.leaf_addrs[j].copy_subtree(wots_addr);
            leaves.pk_addrs[j].copy_subtree(wots_addr);
        }
        leaves
    }
}

impl WotsLeaves {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "lanes is 4 or 8, j < lanes <= MAX_LANES, leaf_idx + j < 2^h' <= 2^9, chain < len <= MAX_LEN so (chain + 1) * n <= MAX_LEN * MAX_N, and lane = sign_leaf & (lanes - 1) < lanes"
    )]
    fn leaves<P: Params>(
        &mut self,
        hasher: &Hasher<P>,
        leaves: &mut [[u8; MAX_N]; MAX_LANES],
        leaf_idx: u32,
    ) {
        let lanes = lanes::<P>();
        let n = P::N;
        let mask = lanes as u32 - 1;
        // Whether these lanes hold `sign_leaf`, in lane `lane`.
        let signing = (leaf_idx ^ self.sign_leaf) & !mask == 0;
        let lane = (self.sign_leaf & mask) as usize;
        for j in 0..lanes {
            self.leaf_addrs[j].set_keypair(leaf_idx + j as u32);
            self.pk_addrs[j].set_keypair(leaf_idx + j as u32);
        }

        let mut public_keys = [[0u8; MAX_LEN * MAX_N]; MAX_LANES];
        for chain in 0..P::LEN {
            for j in 0..lanes {
                self.leaf_addrs[j].set_chain(chain as u32);
                self.leaf_addrs[j].set_hash(0);
                self.leaf_addrs[j].set_type(WOTS_PRF);
            }
            // Each chain's nodes, F taking them from one buffer to the
            // other: hashing in place would copy them first.
            let mut even = [[0u8; MAX_N]; MAX_LANES];
            let mut odd = [[0u8; MAX_N]; MAX_LANES];
            hasher.prf(lanes, &self.leaf_addrs, &mut even);
            for j in 0..lanes {
                self.leaf_addrs[j].set_type(WOTS_HASH);
            }

            let step = u32::from(self.steps[chain]);
            for k in 0..W - 1 {
                let from = if k % 2 == 0 { &even } else { &odd };
                if signing && k == step {
                    self.sig[chain * n..(chain + 1) * n].copy_from_slice(&from[lane][..n]);
                }
                for j in 0..lanes {
                    self.leaf_addrs[j].set_hash(k);
                }
                if k % 2 == 0 {
                    hasher.f(&even, lanes, &self.leaf_addrs, &mut odd);
                } else {
                    hasher.f(&odd, lanes, &self.leaf_addrs, &mut even);
                }
            }
            // The chains' ends, after `w - 1 = 15` hashes, an odd number.
            let last = &odd;
            if signing && step == W - 1 {
                self.sig[chain * n..(chain + 1) * n].copy_from_slice(&last[lane][..n]);
            }
            for j in 0..lanes {
                public_keys[j][chain * n..(chain + 1) * n].copy_from_slice(&last[j][..n]);
            }
        }

        hasher.thash(
            &public_keys,
            const { P::LEN * P::N },
            lanes,
            &self.pk_addrs,
            leaves,
        );
    }
}

/// A FORS tree's leaves: `F` of each leaf's secret value.
struct ForsLeaves {
    /// Each lane's FORS tree address, at height 0, of the key pair.
    addrs: [Address; MAX_LANES],
}

impl ForsLeaves {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "j < lanes <= MAX_LANES, and leaf_idx + j < k * 2^a <= 35 * 2^14, the FORS leaves"
    )]
    fn leaves<P: Params>(
        &mut self,
        hasher: &Hasher<P>,
        leaves: &mut [[u8; MAX_N]; MAX_LANES],
        leaf_idx: u32,
    ) {
        let lanes = lanes::<P>();
        for j in 0..lanes {
            self.addrs[j].set_tree_index(leaf_idx + j as u32);
            self.addrs[j].set_type(FORS_PRF);
        }
        // The leaves' secret values, which F hashes into the leaves.
        let mut sks = [[0u8; MAX_N]; MAX_LANES];
        hasher.prf(lanes, &self.addrs, &mut sks);
        for j in 0..lanes {
            self.addrs[j].set_type(FORS_TREE);
        }
        hasher.f(&sks, lanes, &self.addrs, leaves);
    }
}

/// The WOTS+ public key a signature `sig` on `message` makes, written to
/// `pk`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "steps and start are digits below w = 16, the counts' length, and each step's count is at most len; first + j < first + size <= len <= MAX_LEN, active <= size <= lanes <= MAX_LANES, chain < len, so (chain + 1) * n <= pk.len(), and k + start < w"
)]
fn wots_pk_from_sig<P: Params>(
    hasher: &Hasher<P>,
    pk: &mut [u8],
    sig: &[u8],
    message: &[u8; MAX_N],
    addr: &Address,
) {
    let n = P::N;
    let lanes = lanes::<P>();
    let start = chain_lengths::<P>(message);
    let mut steps = [0u8; MAX_LEN];
    for chain in 0..P::LEN {
        steps[chain] = W as u8 - 1 - start[chain];
    }
    pk.copy_from_slice(sig);

    // Sorting the chains longest first lets each group of lanes drop its
    // shortest chain as it finishes: `order` is the chains by steps, most
    // first, counting each step's chains first.
    let mut counts = [0usize; W as usize];
    for chain in 0..P::LEN {
        counts[steps[chain] as usize] += 1;
    }
    let mut total = 0;
    for i in 0..W as usize {
        let step = W as usize - 1 - i;
        let count = counts[step];
        counts[step] = total;
        total += count;
    }
    let mut order = [0usize; MAX_LEN];
    for chain in 0..P::LEN {
        let step = steps[chain] as usize;
        order[counts[step]] = chain;
        counts[step] += 1;
    }

    let mut addrs = [*addr; MAX_LANES];
    let mut first = 0;
    while first < P::LEN {
        let size = if P::LEN - first < lanes {
            P::LEN - first
        } else {
            lanes
        };
        // The chains' nodes, F taking them from one buffer to the other.
        let mut even = [[0u8; MAX_N]; MAX_LANES];
        let mut odd = [[0u8; MAX_N]; MAX_LANES];
        for j in 0..size {
            let chain = order[first + j];
            addrs[j].set_chain(chain as u32);
            even[j][..n].copy_from_slice(&pk[chain * n..(chain + 1) * n]);
        }
        // The group's first `active` chains are still hashing; every chain
        // is done after `w - 1` hashes.
        let mut active = size;
        let mut k = 0;
        while active > 0 {
            let from = if k % 2 == 0 { &even } else { &odd };
            while active > 0 && k == u32::from(steps[order[first + active - 1]]) {
                active -= 1;
                let chain = order[first + active];
                pk[chain * n..(chain + 1) * n].copy_from_slice(&from[active][..n]);
            }
            if active > 0 {
                for j in 0..active {
                    addrs[j].set_hash(k + u32::from(start[order[first + j]]));
                }
                if k % 2 == 0 {
                    hasher.f(&even, active, &addrs, &mut odd);
                } else {
                    hasher.f(&odd, active, &addrs, &mut even);
                }
            }
            k += 1;
        }
        first += size;
    }
}

/// The FORS indices `md` encodes: `k` integers of `a` bits, most significant
/// bit first.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "offset < k * a <= 35 * 14, and 7 - (offset & 7) >= 0"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "i < k <= MAX_K, and offset < k * a, so offset >> 3 < ceil(k * a / 8) <= m, md's length"
)]
fn fors_indices<P: Params>(md: &[u8]) -> [u32; MAX_K] {
    let mut indices = [0u32; MAX_K];
    let mut offset = 0;
    for i in 0..P::K {
        for _ in 0..P::A {
            let bit = (md[offset >> 3] >> (7 - (offset & 7))) & 1;
            indices[i] = (indices[i] << 1) | u32::from(bit);
            offset += 1;
        }
    }
    indices
}

/// Signs `md` with the FORS key `fors_addr` names, writing the signature to
/// `sig` and returning the FORS public key.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "j < MAX_LANES; i < k, so (i + 1) * (a + 1) * n <= sig.len() and (i + 1) * n <= k * n <= MAX_K * MAX_N, and index + (i << a) < k * 2^a <= 35 * 2^14"
)]
fn fors_sign<P: Params>(
    hasher: &Hasher<P>,
    sig: &mut [u8],
    md: &[u8],
    fors_addr: &Address,
) -> [u8; MAX_N] {
    let n = P::N;
    let tree_len = const { (P::A + 1) * P::N };
    let mut tree_addrs = [Address::new(FORS_TREE); MAX_LANES];
    let mut leaf_addrs = [Address::new(FORS_TREE); MAX_LANES];
    for j in 0..MAX_LANES {
        tree_addrs[j].copy_keypair(fors_addr);
        leaf_addrs[j].copy_keypair(fors_addr);
    }
    let mut leaves = Leaves::Fors(ForsLeaves { addrs: leaf_addrs });
    let mut sk_addr = Address::new(FORS_PRF);
    sk_addr.copy_keypair(fors_addr);
    let mut roots_addr = Address::new(FORS_ROOTS);
    roots_addr.copy_keypair(fors_addr);

    let indices = fors_indices::<P>(md);
    let mut roots = [0u8; MAX_K * MAX_N];
    for i in 0..P::K {
        let (sk, auth_path) = sig[i * tree_len..(i + 1) * tree_len].split_at_mut(n);
        let index = indices[i];
        let idx_offset = (i as u32) << P::A;
        sk_addr.set_tree_index(index + idx_offset);
        sk.copy_from_slice(hasher.prf1(&sk_addr).split_at(n).0);
        let root = treehash::<P>(
            hasher,
            &mut leaves,
            auth_path,
            index,
            idx_offset,
            P::A as u32,
            &mut tree_addrs,
        );
        roots[i * n..(i + 1) * n].copy_from_slice(root.split_at(n).0);
    }
    hasher.thash1(roots.split_at(const { P::K * P::N }).0, &roots_addr)
}

/// The FORS public key a signature `sig` on `md` makes.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < k, so (i + 1) * (a + 1) * n <= sig.len() and (i + 1) * n <= k * n <= MAX_K * MAX_N, and index + (i << a) < k * 2^a <= 35 * 2^14"
)]
fn fors_pk_from_sig<P: Params>(
    hasher: &Hasher<P>,
    sig: &[u8],
    md: &[u8],
    fors_addr: &Address,
) -> [u8; MAX_N] {
    let n = P::N;
    let tree_len = const { (P::A + 1) * P::N };
    let mut tree_addr = Address::new(FORS_TREE);
    tree_addr.copy_keypair(fors_addr);
    let mut roots_addr = Address::new(FORS_ROOTS);
    roots_addr.copy_keypair(fors_addr);

    let indices = fors_indices::<P>(md);
    let mut roots = [0u8; MAX_K * MAX_N];
    for i in 0..P::K {
        let (sk, auth_path) = sig[i * tree_len..(i + 1) * tree_len].split_at(n);
        let index = indices[i];
        let idx_offset = (i as u32) << P::A;
        tree_addr.set_tree_height(0);
        tree_addr.set_tree_index(index + idx_offset);
        let leaf = hasher.thash1(sk, &tree_addr);
        let root = compute_root::<P>(
            hasher,
            &leaf,
            index,
            idx_offset,
            auth_path,
            P::A,
            &mut tree_addr,
        );
        roots[i * n..(i + 1) * n].copy_from_slice(root.split_at(n).0);
    }
    hasher.thash1(roots.split_at(const { P::K * P::N }).0, &roots_addr)
}

/// The root a leaf and its authentication path make, `tree_height` levels up,
/// at `leaf_idx` of the tree starting at `idx_offset`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "height < tree_height and auth_path is tree_height nodes of n bytes; leaf_idx is below 2^h', or 2^a with idx_offset = i * 2^a for FORS tree i < k, each shifted alike, so the sum is below 35 * 2^14"
)]
fn compute_root<P: Params>(
    hasher: &Hasher<P>,
    leaf: &[u8; MAX_N],
    mut leaf_idx: u32,
    mut idx_offset: u32,
    auth_path: &[u8],
    tree_height: usize,
    addr: &mut Address,
) -> [u8; MAX_N] {
    let n = P::N;
    let mut node = *leaf;
    for height in 0..tree_height {
        let sibling = &auth_path[height * n..(height + 1) * n];
        let mut pair = [0u8; 2 * MAX_N];
        if leaf_idx & 1 == 0 {
            pair[..n].copy_from_slice(&node[..n]);
            pair[n..2 * n].copy_from_slice(sibling);
        } else {
            pair[..n].copy_from_slice(sibling);
            pair[n..2 * n].copy_from_slice(&node[..n]);
        }
        leaf_idx >>= 1;
        idx_offset >>= 1;
        addr.set_tree_height(height as u32 + 1);
        addr.set_tree_index(leaf_idx + idx_offset);
        node = hasher.thash1(&pair[..2 * n], addr);
    }
    node
}

/// Merkle's TreeHash: the root of the tree of height `tree_height` whose
/// leaves `leaves` makes, writing the authentication path of leaf `leaf_idx`
/// to `auth_path` if the tree has it. Node `i` at height `z` has index
/// `(idx_offset >> z) + i` in its address, as FORS's trees, at `idx_offset`,
/// number theirs.
///
/// Below `lane_bits = log2(lanes)` levels from the root, a level holds at
/// least a group of lanes, which [`subtree`] builds; above, each level
/// halves the nodes.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "lane_bits = log2(lanes) <= 3 <= tree_height (params! asserts 2^h' and 2^a reach MAX_LANES), and height <= tree_height <= MAX_A = 14"
)]
fn treehash<P: Params>(
    hasher: &Hasher<P>,
    leaves: &mut Leaves,
    auth_path: &mut [u8],
    leaf_idx: u32,
    idx_offset: u32,
    tree_height: u32,
    addrs: &mut [Address; MAX_LANES],
) -> [u8; MAX_N] {
    let lanes = lanes::<P>();
    let lane_bits = if lanes == 8 { 3 } else { 2 };
    let top = tree_height - lane_bits;
    let mut nodes = subtree::<P>(
        hasher, leaves, auth_path, leaf_idx, idx_offset, top, 0, lanes, addrs,
    );
    let mut width = lanes;
    for height in top + 1..tree_height + 1 {
        width /= 2;
        nodes = combine::<P>(
            hasher,
            &nodes,
            &nodes,
            lanes,
            width,
            height,
            idx_offset >> height,
            addrs,
        );
        auth_node::<P>(auth_path, &nodes, leaf_idx, height, 0, width);
    }
    let [root, ..] = nodes;
    root
}

/// The `lanes` nodes at height `height` from node `first`, a multiple of
/// `lanes`, writing to `auth_path` the nodes of leaf `leaf_idx`'s
/// authentication path among them or below them.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "height > 0 in its branch, and the nodes below a tree's root of height at most MAX_A = 14 number below 2^14, shifted indices included"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "treehash's arguments, with the subtree's place"
)]
fn subtree<P: Params>(
    hasher: &Hasher<P>,
    leaves: &mut Leaves,
    auth_path: &mut [u8],
    leaf_idx: u32,
    idx_offset: u32,
    height: u32,
    first: u32,
    lanes: usize,
    addrs: &mut [Address; MAX_LANES],
) -> [[u8; MAX_N]; MAX_LANES] {
    let nodes = if height == 0 {
        let mut nodes = [[0u8; MAX_N]; MAX_LANES];
        leaves.leaves(hasher, &mut nodes, idx_offset + first);
        nodes
    } else {
        let left = subtree::<P>(
            hasher,
            leaves,
            auth_path,
            leaf_idx,
            idx_offset,
            height - 1,
            2 * first,
            lanes,
            addrs,
        );
        let right = subtree::<P>(
            hasher,
            leaves,
            auth_path,
            leaf_idx,
            idx_offset,
            height - 1,
            2 * first + lanes as u32,
            lanes,
            addrs,
        );
        combine::<P>(
            hasher,
            &left,
            &right,
            lanes,
            lanes,
            height,
            (idx_offset >> height) + first,
            addrs,
        )
    };
    auth_node::<P>(auth_path, &nodes, leaf_idx, height, first, lanes);
    nodes
}

/// `H` of each of the first `parents` pairs of adjacent nodes in `left` and
/// then `right`, `lanes` nodes each: the parents at height `height` from
/// address index `index`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "j < parents <= lanes <= MAX_LANES, so 2 * (j - half) + 1 < lanes when j >= half, and 2j + 1 < lanes otherwise; n <= MAX_N, and index + j is a node of a tree of at most 35 * 2^14"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "both halves, their sizes, and the parents' place"
)]
fn combine<P: Params>(
    hasher: &Hasher<P>,
    left: &[[u8; MAX_N]; MAX_LANES],
    right: &[[u8; MAX_N]; MAX_LANES],
    lanes: usize,
    parents: usize,
    height: u32,
    index: u32,
    addrs: &mut [Address; MAX_LANES],
) -> [[u8; MAX_N]; MAX_LANES] {
    let n = P::N;
    let half = lanes / 2;
    let mut pairs = [[0u8; 2 * MAX_N]; MAX_LANES];
    for j in 0..parents {
        let (side, k) = if j < half {
            (left, 2 * j)
        } else {
            (right, 2 * (j - half))
        };
        pairs[j][..n].copy_from_slice(&side[k][..n]);
        pairs[j][n..2 * n].copy_from_slice(&side[k + 1][..n]);
        addrs[j].set_tree_height(height);
        addrs[j].set_tree_index(index + j as u32);
    }
    let mut out = [[0u8; MAX_N]; MAX_LANES];
    hasher.thash(&pairs, 2 * n, parents, addrs, &mut out);
    out
}

/// Writes to `auth_path` the node of leaf `leaf_idx`'s authentication path
/// at height `height`, if it is one of the `width` nodes in `nodes` from
/// node `first`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "sibling - first < width <= MAX_LANES after the check, and a leaf's sibling at its tree's height is none of a level's nodes, so height < tree_height, auth_path's nodes of n bytes"
)]
fn auth_node<P: Params>(
    auth_path: &mut [u8],
    nodes: &[[u8; MAX_N]; MAX_LANES],
    leaf_idx: u32,
    height: u32,
    first: u32,
    width: usize,
) {
    let n = P::N;
    let sibling = (leaf_idx >> height) ^ 1;
    if sibling >= first && sibling - first < width as u32 {
        let h = height as usize;
        auth_path[h * n..(h + 1) * n].copy_from_slice(&nodes[(sibling - first) as usize][..n]);
    }
}

// ADRS's types.
const WOTS_HASH: u8 = 0;
const WOTS_PK: u8 = 1;
const TREE: u8 = 2;
const FORS_TREE: u8 = 3;
const FORS_ROOTS: u8 = 4;
const WOTS_PRF: u8 = 5;
const FORS_PRF: u8 = 6;

/// ADRS, the 32-byte address that tweaks each hash.
#[derive(Clone, Copy)]
struct Address([u8; 32]);

impl Address {
    fn new(kind: u8) -> Self {
        let mut addr = Self([0; 32]);
        addr.set_type(kind);
        addr
    }

    fn set_layer(&mut self, layer: u32) {
        self.0[0..4].copy_from_slice(&layer.to_be_bytes());
    }

    fn set_tree(&mut self, tree: u64) {
        self.0[8..16].copy_from_slice(&tree.to_be_bytes());
    }

    fn set_type(&mut self, kind: u8) {
        self.0[19] = kind;
    }

    /// Copies the layer and tree from `from`.
    fn copy_subtree(&mut self, from: &Self) {
        self.0[..16].copy_from_slice(&from.0[..16]);
    }

    fn set_keypair(&mut self, keypair: u32) {
        self.0[20..24].copy_from_slice(&keypair.to_be_bytes());
    }

    /// Copies the layer, tree, and key pair from `from`.
    fn copy_keypair(&mut self, from: &Self) {
        self.copy_subtree(from);
        self.0[20..24].copy_from_slice(&from.0[20..24]);
    }

    fn set_chain(&mut self, chain: u32) {
        self.0[24..28].copy_from_slice(&chain.to_be_bytes());
    }

    fn set_hash(&mut self, hash: u32) {
        self.0[28..32].copy_from_slice(&hash.to_be_bytes());
    }

    fn set_tree_height(&mut self, height: u32) {
        self.set_chain(height);
    }

    fn set_tree_index(&mut self, index: u32) {
        self.set_hash(index);
    }

    /// ADRSc, the 22-byte form the SHA-2 sets hash: the layer's, type's,
    /// and tree's low bytes, and the last 12.
    fn compressed(&self) -> [u8; 22] {
        let mut c = [0u8; 22];
        c[0] = self.0[3];
        c[1..9].copy_from_slice(&self.0[8..16]);
        c[9] = self.0[19];
        c[10..].copy_from_slice(&self.0[20..]);
        c
    }
}

/// The keyed hashes F, H, `T_l`, and PRF, for one key's `PK.seed` and
/// `SK.seed`.
struct Hasher<P: Params> {
    pk_seed: [u8; MAX_N],
    sk_seed: [u8; MAX_N],
    /// SHA-256 after the block `PK.seed || 0`, which every F, PRF, and
    /// category 1 H and `T_l` start with.
    sha256: Sha256State,
    /// SHA-512 after the block `PK.seed || 0`, which categories 3 and 5's H
    /// and `T_l` start with.
    sha512: Sha512State,
    _params: core::marker::PhantomData<P>,
}

impl<P: Params> Hasher<P> {
    fn new(pk_seed: &[u8], sk_seed: &[u8]) -> Self {
        let n = P::N;
        let mut hasher = Self {
            pk_seed: [0; MAX_N],
            sk_seed: [0; MAX_N],
            sha256: Sha256State::new(),
            sha512: Sha512State::new(),
            _params: core::marker::PhantomData,
        };
        hasher.pk_seed.split_at_mut(n).0.copy_from_slice(pk_seed);
        hasher.sk_seed.split_at_mut(n).0.copy_from_slice(sk_seed);
        if !P::SHAKE {
            let mut block = [0u8; 128];
            block.split_at_mut(n).0.copy_from_slice(pk_seed);
            hasher.sha256.update_blocks(&block[..64]);
            if P::N >= 24 {
                hasher.sha512.update_blocks(&block);
            }
        }
        hasher
    }

    /// `T_l(PK.seed, ADRS, M)` of one input.
    fn thash1(&self, input: &[u8], addr: &Address) -> [u8; MAX_N] {
        let n = P::N;
        let mut out = [0u8; MAX_N];
        if P::SHAKE {
            // SHAKE256(PK.seed || ADRS || M)
            shake256(
                &[self.pk_seed.split_at(n).0, &addr.0, input],
                out.split_at_mut(n).0,
            );
        } else if input.len() <= 2 * MAX_N {
            // F and H fill a small buffer, which zeroing costs little
            // against.
            self.sha2_one::<{ 22 + 2 * MAX_N }>(input, addr, &mut out);
        } else {
            self.sha2_one::<{ 22 + MAX_LEN * MAX_N }>(input, addr, &mut out);
        }
        out
    }

    /// `PRF(PK.seed, SK.seed, ADRS)` of one address: F with `SK.seed` as its
    /// message.
    fn prf1(&self, addr: &Address) -> [u8; MAX_N] {
        self.thash1(self.sk_seed.split_at(P::N).0, addr)
    }

    /// `PRF(PK.seed, SK.seed, ADRS)` of the first `lanes` of `addrs`.
    fn prf(&self, lanes: usize, addrs: &[Address; MAX_LANES], out: &mut [[u8; MAX_N]; MAX_LANES]) {
        self.thash(&[self.sk_seed; MAX_LANES], P::N, lanes, addrs, out);
    }

    /// F of each of the first `lanes` of `nodes`, into `out`. Callers
    /// alternate two buffers rather than hash in place, whose copy of the
    /// nodes costs a `memcpy` call per hash.
    fn f(
        &self,
        nodes: &[[u8; MAX_N]; MAX_LANES],
        lanes: usize,
        addrs: &[Address; MAX_LANES],
        out: &mut [[u8; MAX_N]; MAX_LANES],
    ) {
        self.thash(nodes, P::N, lanes, addrs, out);
    }

    /// `T_l(PK.seed, ADRS, M)`, F and H as its one- and two-block cases, of
    /// the first `len` bytes of each of the first `lanes` of `inputs`, one to
    /// `lanes::<P>()`, under its item of `addrs`, writing `n` bytes to the
    /// start of its item of `out`, whose rest it may change.
    fn thash<const S: usize>(
        &self,
        inputs: &[[u8; S]; MAX_LANES],
        len: usize,
        lanes: usize,
        addrs: &[Address; MAX_LANES],
        out: &mut [[u8; MAX_N]; MAX_LANES],
    ) {
        if lanes == 1 {
            // Verification's paths up the trees, and the trees' last levels,
            // hash one lane at a time, which one state does with less to
            // set up.
            out[0] = self.thash1(&inputs[0][..len], &addrs[0]);
        } else if P::SHAKE {
            // The parts of each lane's input, as an array, whose borrows
            // Aeneas translates where a loop filling it would not be.
            let (pk_seed, _) = self.pk_seed.split_at(P::N);
            let parts: [[&[u8]; 3]; MAX_LANES] = [
                [pk_seed, &addrs[0].0, &inputs[0][..len]],
                [pk_seed, &addrs[1].0, &inputs[1][..len]],
                [pk_seed, &addrs[2].0, &inputs[2][..len]],
                [pk_seed, &addrs[3].0, &inputs[3][..len]],
                [pk_seed, &addrs[4].0, &inputs[4][..len]],
                [pk_seed, &addrs[5].0, &inputs[5][..len]],
                [pk_seed, &addrs[6].0, &inputs[6][..len]],
                [pk_seed, &addrs[7].0, &inputs[7][..len]],
            ];
            shake256_xn(parts.split_at(lanes).0, out);
        } else if const { S <= 2 * MAX_N } {
            // `S` bounds `len`, and branching on it at compile time builds
            // only the copy of `sha2_lanes` each width runs.
            self.sha2_lanes::<{ 22 + 2 * MAX_N }, S>(inputs, len, lanes, addrs, out);
        } else {
            self.sha2_lanes::<{ 22 + MAX_LEN * MAX_N }, S>(inputs, len, lanes, addrs, out);
        }
    }

    /// SHA-X(PK.seed || 0 || ADRSc || M), from the state after its first
    /// block, of one input of at most `CAP - 22` bytes.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "thash1 picked CAP >= 22 + input.len(), and n <= MAX_N <= 32, each digest's length"
    )]
    fn sha2_one<const CAP: usize>(&self, input: &[u8], addr: &Address, out: &mut [u8; MAX_N]) {
        let n = P::N;
        let total = 22 + input.len();
        let mut buffer = [0u8; CAP];
        buffer[..22].copy_from_slice(&addr.compressed());
        buffer[22..total].copy_from_slice(input);
        if P::N >= 24 && input.len() > n {
            out[..n].copy_from_slice(&self.sha512.finish_with(&buffer[..total])[..n]);
        } else {
            out[..n].copy_from_slice(&self.sha256.finish_with(&buffer[..total])[..n]);
        }
    }

    /// [`Self::sha2_one`] of each of the first `lanes` of `inputs`, the
    /// first `len` bytes of each, at most `CAP - 22`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "thash picked CAP >= 22 + len with len <= S, j < lanes <= MAX_LANES, and n <= MAX_N <= 32, each digest's length"
    )]
    fn sha2_lanes<const CAP: usize, const S: usize>(
        &self,
        inputs: &[[u8; S]; MAX_LANES],
        len: usize,
        lanes: usize,
        addrs: &[Address; MAX_LANES],
        out: &mut [[u8; MAX_N]; MAX_LANES],
    ) {
        let n = P::N;
        let total = 22 + len;
        let mut buffers = [[0u8; CAP]; MAX_LANES];
        for j in 0..lanes {
            buffers[j][..22].copy_from_slice(&addrs[j].compressed());
            buffers[j][22..total].copy_from_slice(&inputs[j][..len]);
        }
        if P::N >= 24 && len > n {
            for j in 0..lanes {
                out[j][..n].copy_from_slice(&self.sha512.finish_with(&buffers[j][..total])[..n]);
            }
        } else {
            // As an array, whose borrows Aeneas translates where a loop
            // filling it would not be.
            let messages: [&[u8]; MAX_LANES] = [
                &buffers[0][..total],
                &buffers[1][..total],
                &buffers[2][..total],
                &buffers[3][..total],
                &buffers[4][..total],
                &buffers[5][..total],
                &buffers[6][..total],
                &buffers[7][..total],
            ];
            let digests = self.sha256.finish_x8(messages.split_at(lanes).0);
            for j in 0..lanes {
                out[j][..n].copy_from_slice(&digests[j][..n]);
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::test::{Acvp, CTGRIND_DEBUG, acvp};

    /// Runs `$f::<P>($args)` for the parameter set ACVP names `$set`.
    macro_rules! by_set {
        ($set:expr, $f:ident($($arg:expr),*)) => {
            match $set {
                "SLH-DSA-SHA2-128s" => $f::<SlhDsaSha2_128s>($($arg),*),
                "SLH-DSA-SHA2-128f" => $f::<SlhDsaSha2_128f>($($arg),*),
                "SLH-DSA-SHA2-192s" => $f::<SlhDsaSha2_192s>($($arg),*),
                "SLH-DSA-SHA2-192f" => $f::<SlhDsaSha2_192f>($($arg),*),
                "SLH-DSA-SHA2-256s" => $f::<SlhDsaSha2_256s>($($arg),*),
                "SLH-DSA-SHA2-256f" => $f::<SlhDsaSha2_256f>($($arg),*),
                "SLH-DSA-SHAKE-128s" => $f::<SlhDsaShake128s>($($arg),*),
                "SLH-DSA-SHAKE-128f" => $f::<SlhDsaShake128f>($($arg),*),
                "SLH-DSA-SHAKE-192s" => $f::<SlhDsaShake192s>($($arg),*),
                "SLH-DSA-SHAKE-192f" => $f::<SlhDsaShake192f>($($arg),*),
                "SLH-DSA-SHAKE-256s" => $f::<SlhDsaShake256s>($($arg),*),
                "SLH-DSA-SHAKE-256f" => $f::<SlhDsaShake256f>($($arg),*),
                other => panic!("unexpected parameter set {other}"),
            }
        };
    }

    /// Whether the parameter set ACVP names `set` is tested in this build.
    fn runs(set: &str) -> bool {
        !CTGRIND_DEBUG || set.ends_with("128f")
    }

    /// How many tests of each keyGen and sigGen group run: the s sets build
    /// trees for seconds in a debug build, so only SLOW_TESTS takes every
    /// test; otherwise each group gives its first.
    fn per_group() -> usize {
        match std::env::var_os("SLOW_TESTS") {
            Some(_) => usize::MAX,
            None => 1,
        }
    }

    /// The prefix a test's message is signed under: none under the
    /// internal interface, or pure SLH-DSA's for its context under the
    /// external one.
    fn acvp_prefix(group: &serde_json::Value, test: &serde_json::Value) -> Vec<u8> {
        match group.str("signatureInterface") {
            "internal" => Vec::new(),
            "external" => {
                let context = test.hex("context");
                let mut prefix = vec![0, u8::try_from(context.len()).unwrap()];
                prefix.extend(context);
                prefix
            }
            other => panic!("unexpected interface {other}"),
        }
    }

    #[test]
    fn acvp_key_gen() {
        fn check<P: Params>(test: &serde_json::Value) {
            let key = KeyPair::<P>::from_seeds(
                &test.hex("skSeed"),
                &test.hex("skPrf"),
                &test.hex("pkSeed"),
            );
            assert_eq!(
                key.public_key(),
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
            let loaded = KeyPair::<P>::from_secret_key(&test.hex("sk")).unwrap();
            assert_eq!(loaded.public_key(), test.hex("pk"));
        }
        for group in acvp("SLH-DSA-keyGen-FIPS205") {
            if !runs(group.str("parameterSet")) {
                continue;
            }
            for test in group.tests().iter().take(per_group()) {
                by_set!(group.str("parameterSet"), check(test));
            }
        }
        if per_group() == 1 {
            crate::test::skipped("every keyGen test past each group's first without SLOW_TESTS");
        }
    }

    /// Checks ACVP's sigGen tests of the parameter set ACVP names `set`. Each
    /// set is its own test, so nextest runs them in parallel and bounds each
    /// alone: the SHAKE s sets sign for minutes in a debug build.
    fn acvp_sig_gen(set: &str) {
        fn check<P: Params>(group: &serde_json::Value, test: &serde_json::Value) {
            let key = KeyPair::<P>::from_secret_key(&test.hex("sk")).unwrap();
            assert_eq!(key.public_key(), test.hex("pk"));
            let prefix = acvp_prefix(group, test);
            let addrnd = test.hex("additionalRandomness");
            let signature = key.sign_internal(&prefix, &test.hex("message"), &addrnd);
            assert_eq!(
                *signature,
                test.hex("signature"),
                "tcId {}",
                test.int("tcId")
            );
        }
        // Before reading the vectors, which valgrind takes long over.
        if !runs(set) {
            crate::test::skipped("every set but the 128f ones in ctgrind's debug build");
            return;
        }
        let mut groups = 0;
        for group in acvp("SLH-DSA-sigGen-FIPS205") {
            let name = group.str("parameterSet");
            assert!(SETS.contains(&name), "no sigGen test runs {name}");
            if name != set {
                continue;
            }
            groups += 1;
            for test in group.tests().iter().take(per_group()) {
                by_set!(name, check(&group, test));
            }
        }
        assert!(groups > 0, "ACVP has no sigGen group for {set}");
        if per_group() == 1 {
            crate::test::skipped("every sigGen test past each group's first without SLOW_TESTS");
        }
    }

    /// The parameter sets the `acvp_sig_gen_*` tests below cover, one each.
    const SETS: [&str; 12] = [
        "SLH-DSA-SHA2-128s",
        "SLH-DSA-SHA2-128f",
        "SLH-DSA-SHA2-192s",
        "SLH-DSA-SHA2-192f",
        "SLH-DSA-SHA2-256s",
        "SLH-DSA-SHA2-256f",
        "SLH-DSA-SHAKE-128s",
        "SLH-DSA-SHAKE-128f",
        "SLH-DSA-SHAKE-192s",
        "SLH-DSA-SHAKE-192f",
        "SLH-DSA-SHAKE-256s",
        "SLH-DSA-SHAKE-256f",
    ];

    #[test]
    fn acvp_sig_gen_sha2_128s() {
        acvp_sig_gen("SLH-DSA-SHA2-128s");
    }

    #[test]
    fn acvp_sig_gen_sha2_128f() {
        acvp_sig_gen("SLH-DSA-SHA2-128f");
    }

    #[test]
    fn acvp_sig_gen_sha2_192s() {
        acvp_sig_gen("SLH-DSA-SHA2-192s");
    }

    #[test]
    fn acvp_sig_gen_sha2_192f() {
        acvp_sig_gen("SLH-DSA-SHA2-192f");
    }

    #[test]
    fn acvp_sig_gen_sha2_256s() {
        acvp_sig_gen("SLH-DSA-SHA2-256s");
    }

    #[test]
    fn acvp_sig_gen_sha2_256f() {
        acvp_sig_gen("SLH-DSA-SHA2-256f");
    }

    #[test]
    fn acvp_sig_gen_shake_128s() {
        acvp_sig_gen("SLH-DSA-SHAKE-128s");
    }

    #[test]
    fn acvp_sig_gen_shake_128f() {
        acvp_sig_gen("SLH-DSA-SHAKE-128f");
    }

    #[test]
    fn acvp_sig_gen_shake_192s() {
        acvp_sig_gen("SLH-DSA-SHAKE-192s");
    }

    #[test]
    fn acvp_sig_gen_shake_192f() {
        acvp_sig_gen("SLH-DSA-SHAKE-192f");
    }

    #[test]
    fn acvp_sig_gen_shake_256s() {
        acvp_sig_gen("SLH-DSA-SHAKE-256s");
    }

    #[test]
    fn acvp_sig_gen_shake_256f() {
        acvp_sig_gen("SLH-DSA-SHAKE-256f");
    }

    #[test]
    fn acvp_sig_ver() {
        fn check<P: Params>(group: &serde_json::Value, test: &serde_json::Value) {
            let prefix = acvp_prefix(group, test);
            let result = verify::<P>(
                &test.hex("pk"),
                &prefix,
                &test.hex("message"),
                &test.hex("signature"),
            );
            assert_eq!(
                result.is_ok(),
                test.flag("testPassed"),
                "tcId {}: {}",
                test.int("tcId"),
                test.str("reason"),
            );
        }
        for group in acvp("SLH-DSA-sigVer-FIPS205") {
            if !runs(group.str("parameterSet")) {
                continue;
            }
            for test in group.tests() {
                by_set!(group.str("parameterSet"), check(&group, test));
            }
        }
    }

    #[test]
    fn sign_verify_round_trip() {
        fn check<P: Params>() {
            let key = KeyPair::<P>::generate().unwrap();
            let pk = key.public_key();
            let signature = key.sign(&[0, 0], b"message").unwrap();
            assert_eq!(signature.len(), P::SIG_LEN);
            verify::<P>(pk, &[0, 0], b"message", &signature).unwrap();
            assert_eq!(
                verify::<P>(pk, &[0, 0], b"massage", &signature),
                Err(Error::BadSignature)
            );
            assert_eq!(
                verify::<P>(pk, &[0, 0], b"message", &signature[1..]),
                Err(Error::BadSignature)
            );

            // A private key whose `PK.root` is not its seeds' is refused.
            let mut sk = low::ct::into_public(key.secret_key().clone());
            sk.as_mut()[4 * P::N - 1] ^= 1;
            assert_eq!(
                KeyPair::<P>::from_secret_key(sk.as_ref()).err(),
                Some(KeyFormatError::MismatchedPublicKey.into())
            );
        }
        check::<SlhDsaSha2_128f>();
        check::<SlhDsaShake128f>();
        if CTGRIND_DEBUG {
            return;
        }
        check::<SlhDsaSha2_192f>();
        check::<SlhDsaSha2_256f>();
        check::<SlhDsaShake192f>();
        check::<SlhDsaShake256f>();
    }

    // SLH-DSA-SHA2-128f's key load, which rebuilds the top XMSS tree, and
    // its signing through the bottom one: `R`, FORS, and the first layer of
    // the hypertree, since BINSEC cannot finish all 22 in a scheduled run's
    // time. Each layer runs the same `merkle_sign` on a public root. The
    // other parameter sets run this code with other heights, or SHAKE, which
    // `ct_binsec_digest` and ML-DSA check.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_slhdsa() {
        type P = SlhDsaSha2_128f;
        let sk = low::ct::into_public(*KeyPair::<P>::generate().unwrap().secret_key());
        low::ct_binsec::checked(|| {
            let key = KeyPair::<P>::from_secret_key(sk.as_ref()).unwrap();
            // As `KeyPair::sign` holds one.
            let _entry = Entry::new_secret();
            let mut addrnd = [3u8; P::N];
            low::ct::secret_slice(&mut addrnd);
            // Room for one layer, so `sign_internal` signs no further.
            let mut signature = alloc::vec![0u8; P::N + P::FORS_LEN + P::XMSS_LEN];
            sign_internal::<P>(
                key.secret_key().as_ref(),
                &[0, 0],
                &[2; 40],
                &addrnd,
                &mut signature,
            );
            core::hint::black_box(signature);
        });
    }
}
