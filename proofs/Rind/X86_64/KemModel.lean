module
public import Rind.X86_64.MlKem.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mlkem

/-!
# The KEM API and ML-KEM's parameter sets, modelled by hand

`high::kem`'s `Algorithm` trait, its `impl<P: Params> Algorithm for P`, and the
generic keys, ciphertexts, and secrets over them require auto traits (`Plain`),
as do `mid::mlkem`'s `Params`, `FixedArray`, and `Vector`, whose impls hold
each parameter set's constants and Intel's MXCSR mitigation (`algorithms!`). Aeneas
cannot translate an auto trait's built-in impl (UPSTREAM.md), so the
translation stops at the `_mitigated` functions those impls call, and this
file models the Rust above them: `mid::mlkem`'s array and parameter-set
impls, the key methods that call a `Params` method, and `high::kem`, its
generic API over a `high.kem.Algorithm` record, which X-Wing's
`Rind.X86_64.XWingModel` methods can fill too. `admin/prove` fails unless this
quote is still that Rust, so a change to it is a change to this model:

```rust
pub trait Algorithm: sealed::Sealed + fmt::Debug + Sized + Plain {
    /// A decapsulation key.
    #[doc(hidden)]
    type DecapKey: Plain;
    /// An encapsulation key.
    #[doc(hidden)]
    type EncapKey: Plain + Clone;
    /// A ciphertext.
    #[doc(hidden)]
    type Ciphertext: Plain + Clone + fmt::Debug + AsRef<[u8]>;
    /// A shared secret.
    #[doc(hidden)]
    type SharedSecret: Plain + AsRef<[u8; 32]>;
    /// A decapsulation key's seed.
    #[doc(hidden)]
    type Seed: FixedArray<u8>;

    // The operations, each taking an `Internal`, which only rind can make, so
    // that no other crate calls them. Each algorithm's compile in rind, not in
    // each generic caller, as `Params`'s do.
    #[doc(hidden)]
    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error>;
    #[doc(hidden)]
    fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error>;
    /// The key's encapsulation key, which may take what the key holds
    /// decoded, so that a key pair holds it once: `decapsulate` takes it
    /// back with the key.
    #[doc(hidden)]
    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey;
    #[doc(hidden)]
    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret;
    #[doc(hidden)]
    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error>;
    #[doc(hidden)]
    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8];
    #[doc(hidden)]
    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error>;
    #[doc(hidden)]
    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error>;
    /// Wipes and frees what a key holds only decoded, so that its holder's
    /// drop can wipe the rest of its value.
    #[doc(hidden)]
    fn free_decoded(_: Internal, key: &mut Self::EncapKey);
    /// The same for a decapsulation key.
    #[doc(hidden)]
    fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey);
}

pub trait MlKem:
    Params
    + Algorithm<
        DecapKey = mlkem::DecapKey<Self>,
        EncapKey = mlkem::EncapKey<Self>,
        Ciphertext = mlkem::Ciphertext<Self>,
        SharedSecret = mlkem::SharedSecret,
    >
{
}

impl<P: Params> Algorithm for P {
    type DecapKey = mlkem::DecapKey<P>;
    type EncapKey = mlkem::EncapKey<P>;
    type Ciphertext = mlkem::Ciphertext<P>;
    type SharedSecret = mlkem::SharedSecret;
    /// FIPS 203's `d || z`.
    type Seed = [u8; 64];

    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error> {
        mlkem::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error> {
        Ok(mlkem::DecapKey::from_seed(seed))
    }

    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey {
        key.split_encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps_with(public, ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        let bytes = P::EncapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        mlkem::EncapKey::from_bytes(&bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes().as_ref()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error> {
        mlkem::Ciphertext::from_slice(bytes).ok_or(Error::WrongLength)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }

    fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey) {
        key.free_decoded();
    }
}

pub struct DecapsulationKey<A: Algorithm> {
    key: A::DecapKey,
    public: EncapsulationKey<A>,
    seed: SeedSlot<A>,
}

struct SeedSlot<A: Algorithm> {
    bytes: A::Seed,
    /// Whether `bytes` holds a seed: a `u64` rather than a `bool` or a
    /// word, so the key has no padding (asserted below), even on 32-bit
    /// targets where a `u64` aligns to eight bytes.
    held: u64,
}

impl<A: Algorithm> DecapsulationKey<A> {
    fn from_parts(mut key: A::DecapKey, seed: Option<A::Seed>) -> Self {
        Self {
            public: EncapsulationKey {
                key: A::public_key(Internal(()), &mut key),
            },
            key,
            seed: SeedSlot {
                held: seed.is_some().into(),
                bytes: seed.unwrap_or_else(|| A::Seed::filled(0)),
            },
        }
    }

    /// Generates a decapsulation key from the system random source.
    pub fn generate() -> Result<Self, Error> {
        let (key, seed) = A::generate(Internal(()))?;
        Ok(Self::from_parts(key, Some(seed)))
    }

    /// Expands a seed into its key: 64 bytes for ML-KEM, FIPS 203's
    /// `d || z`, as `ML-KEM.KeyGen_internal` takes it, and 32 for X-Wing,
    /// MLKEM768-P256, and MLKEM1024-P384, the draft's private key.
    ///
    /// Fails with [`Error::KeyRejected`] for any other length, and for a
    /// hybrid seed whose NIST scalar sampling rejects every candidate.
    pub fn from_seed(seed: &[u8]) -> Result<Self, Error> {
        let seed = A::Seed::from_slice(seed).ok_or(KeyFormatError::WrongLength)?;
        Ok(Self::from_parts(
            A::from_seed(Internal(()), &seed)?,
            Some(seed),
        ))
    }

    /// Returns the seed [`Self::from_seed`] loads, unless the key was loaded
    /// from ML-KEM's expanded form, which has none. An X-Wing key always has
    /// one.
    pub fn to_seed(&self) -> Option<Seed<A>> {
        if self.seed.held == 0 {
            return None;
        }
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        Some(Seed(self.seed.bytes.clone()))
    }

    /// Returns the encapsulation key to send to the peer.
    pub fn public_key(&self) -> &EncapsulationKey<A> {
        &self.public
    }

    /// Recovers the secret the peer encapsulated in `ciphertext`.
    ///
    /// A tampered ciphertext yields an unrelated secret (ML-KEM's implicit
    /// rejection, which X-Wing keeps), so the peer learns nothing until the
    /// secret is used.
    pub fn decapsulate(&self, ciphertext: &Ciphertext<A>) -> SharedSecret<A> {
        SharedSecret(A::decapsulate(
            Internal(()),
            &self.key,
            &self.public.key,
            &ciphertext.0,
        ))
    }
}

impl<A: MlKem> DecapsulationKey<A> {
    /// Parses FIPS 203's expanded encoding of an ML-KEM decapsulation key,
    /// `dkPKE || ek || H(ek) || z`, as [`Self::to_bytes`] writes it.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, a coefficient
    /// not below q, or an `H(ek)` that is not its encapsulation key's
    /// (FIPS 203's decapsulation input check). Prefer [`Self::from_seed`]:
    /// a key loaded so has no seed to give back.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        let bytes = A::DecapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        mlkem::DecapKey::parse(&bytes).map(|key| Self::from_parts(key, None))
    }

    /// Encodes the key as FIPS 203's expanded form, which [`Self::new`]
    /// parses.
    pub fn to_bytes(&self) -> DecapsulationKeyBytes<A> {
        DecapsulationKeyBytes(self.key.as_bytes())
    }
}

pub struct Seed<A: Algorithm>(A::Seed);

impl<A: Algorithm> AsRef<[u8]> for Seed<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

pub struct DecapsulationKeyBytes<A: MlKem>(A::DecapKeyBytes);

impl<A: MlKem> AsRef<[u8]> for DecapsulationKeyBytes<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

pub struct EncapsulationKey<A: Algorithm> {
    key: A::EncapKey,
}

impl<A: Algorithm> EncapsulationKey<A> {
    /// Parses a peer's encapsulation key.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, if its
    /// ML-KEM key fails FIPS-203's modulus check, or, for MLKEM768-P256 and
    /// MLKEM1024-P384, if the traditional half is not an uncompressed point
    /// on the curve.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_encapsulation_key(Internal(()), bytes).map(|key| Self { key })
    }

    /// Encapsulates a fresh random secret, returning the ciphertext to send
    /// to the key's holder and the secret.
    pub fn encapsulate(&self) -> Result<(Ciphertext<A>, SharedSecret<A>), Error> {
        let (secret, ciphertext) = A::encapsulate(Internal(()), &self.key)?;
        Ok((Ciphertext(ciphertext), SharedSecret(secret)))
    }
}

impl<A: Algorithm> AsRef<[u8]> for EncapsulationKey<A> {
    fn as_ref(&self) -> &[u8] {
        A::encapsulation_key_bytes(Internal(()), &self.key)
    }
}

pub struct Message([u8; 32]);

impl Message {
    /// Takes 32 fresh random bytes, zeroing `bytes` so the caller keeps no
    /// copy to reuse.
    pub fn from_random_bytes(bytes: &mut [u8; 32]) -> Self {
        // Copies and wipes the secret bytes with the CPU's secret-data
        // protections on.
        let _entry = low::Entry::new_secret();
        let message = Self(*bytes);
        low::zeroise(bytes);
        message
    }

    /// Encapsulates the secret this message determines to `key`, returning
    /// the ciphertext to send to the key's holder and the secret, as
    /// [`EncapsulationKey::encapsulate`] does with its own message.
    pub fn encapsulate<A: MlKem>(
        self,
        key: &EncapsulationKey<A>,
    ) -> (Ciphertext<A>, SharedSecret<A>) {
        let _entry = low::Entry::new_secret();
        // The copy is a stack temporary, which stays unwiped as the one
        // `EncapsulationKey::encapsulate` draws does; `self` wipes on drop.
        let (secret, ciphertext) = key.key.encaps_internal(mlkem::Message(self.0));
        (Ciphertext(ciphertext), SharedSecret(secret))
    }
}

pub struct Ciphertext<A: Algorithm>(A::Ciphertext);

impl<A: Algorithm> Ciphertext<A> {
    /// Takes a ciphertext the peer sent.
    ///
    /// Fails with [`Error::WrongLength`] unless it is the algorithm's
    /// length. MLKEM768-P256 and MLKEM1024-P384 also fail with
    /// [`Error::KeyRejected`] when the traditional half is not an
    /// uncompressed point on the curve.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_ciphertext(Internal(()), bytes).map(Self)
    }
}

impl<A: Algorithm> AsRef<[u8]> for Ciphertext<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

pub struct SharedSecret<A: Algorithm>(A::SharedSecret);

impl<A: Algorithm> AsRef<[u8]> for SharedSecret<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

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

    pub(crate) fn generate() -> Result<(Self, [u8; 64]), Error> {
        let _entry = low::Entry::new_secret();
        let mut seed = [0u8; 64];
        SystemRandom.fill(&mut seed)?;
        Ok((Self::keygen_internal(&seed), seed))
    }

    pub(crate) fn from_seed(seed: &[u8; 64]) -> Self {
        let _entry = low::Entry::new_secret();
        Self::keygen_internal(seed)
    }

    pub(crate) fn decaps(&self, c: &Ciphertext<P>) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        P::decaps(Internal(()), self, &self.ek_pke, c)
    }

    pub(crate) fn decaps_with(&self, ek: &EncapKey<P>, c: &Ciphertext<P>) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        P::decaps(Internal(()), self, ek, c)
    }

    pub(crate) fn as_bytes(&self) -> P::DecapKeyBytes {
        let _entry = low::Entry::new_secret();
        self.encode()
    }

    pub(crate) fn parse(dk: &P::DecapKeyBytes) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        P::parse_decap_key(Internal(()), dk)
    }

    pub(crate) fn keygen_internal(seed: &[u8; 64]) -> Self {
        P::keygen(Internal(()), seed)
    }

    pub(crate) fn from_bytes(input: &P::EncapKeyBytes) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        P::parse(Internal(()), input)
    }

    pub(crate) fn encaps(&self) -> Result<(SharedSecret, Ciphertext<P>), Error> {
        let _entry = low::Entry::new_secret();
        let mut m = Message([0; 32]);
        SystemRandom.fill(&mut m.0)?;
        Ok(self.encaps_internal(m))
    }

    pub(crate) fn as_bytes(&self) -> &P::EncapKeyBytes {
        &self.bytes
    }

    pub(crate) fn encaps_internal(&self, m: Message) -> (SharedSecret, Ciphertext<P>) {
        P::encaps(Internal(()), self, m)
    }

impl<P: Params> Ciphertext<P> {
    /// The ciphertext `bytes`, if they are the parameter set's length.
    pub(crate) fn from_slice(bytes: &[u8]) -> Option<Self> {
        P::CiphertextBytes::from_slice(bytes).map(Self)
    }
}

impl<P: Params> AsRef<[u8]> for Ciphertext<P> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl AsRef<[u8; 32]> for SharedSecret {
    fn as_ref(&self) -> &[u8; 32] {
        &self.0
    }
}

```

The model departs from the Rust in these ways, and adds no axiom:

- Every `Internal` argument holds nothing, so each method drops it. Generic
  callers' trait bounds (`Sealed`, `Debug`, `Plain`, and `FixedArray`'s and
  `Params`' auto traits) are left out: they constrain types, not values.
- `low::Mcdt::enter` and its drop load and restore MXCSR, which no Lean value
  holds, so each `Params` method is its `_mitigated` function alone.
- `Params`' methods take the impl itself (`Self`), which a Lean record of the
  impl cannot hold. Each method of a set's `params`, such as `MlKem768.params`,
  calls its `_mitigated` function at the set's `base`, the record of the impl's
  constants and types' impls, whose method fields are never read:
  `admin/prove` fails if the translation of a function reads a `Params` method
  field, so the `_mitigated` functions, which read the rest, return the same at
  either record.
- `FixedArray` and `Clone` of an array of `Copy` elements copy it, and
  `from_slice` is `try_into`, which accepts exactly a slice of the array's
  length. The `Debug` impls only format, which no theorem reads, so they
  write nothing.
- A newtype, such as `Ciphertext<A>` or `Seed<A>`, is the value it wraps, as
  the translation renders `mid::mlkem::Ciphertext`.
- The test-only `assert_secret_held` compiles to nothing.
- `Clone`, `Debug`, the `Drop` impls, which wipe and free, `Message`'s
  wiping of the caller's bytes, and `Algorithm::free_decoded` and
  `Algorithm::free_decap_decoded`, which only drops call, are left out, as the
  translation leaves out every drop.
-/

namespace rind.x86_64

/-! ## `mid::mlkem`'s parameter set -/

/-- ML-KEM-768's marker type, `mid::mlkem::MlKem768`, an empty enum. -/
inductive mid.mlkem.MlKem768 : Type

/-- `Debug` of a value that only formats it. -/
def mid.mlkem.debug (T : Type) : core.fmt.Debug T := { fmt := fun _ f => ok (.Ok (), f) }

/-- `FixedArray<T>` for `[T; L]`. -/
def mid.mlkem.FixedArray.array (T : Type) (L : Usize) : mid.mlkem.FixedArray (Std.Array T L) T where
  corecloneCloneInst := { clone := fun a => ok a, clone_from := fun _ a => ok a }
  corefmtDebugInst := mid.mlkem.debug _
  coreconvertAsRefSelfSliceInst := Array.Insts.CoreConvertAsRefSlice T L
  coreconvertAsMutSelfSliceInst := Array.Insts.CoreConvertAsMutSlice T L
  corepanicunwind_safeUnwindSafeInst := {}
  corepanicunwind_safeRefUnwindSafeInst := {}
  filled v := ok (Std.Array.repeat L v)
  from_slice s := if h : s.length = L.val then ok (some (Std.Array.make L s.val h)) else ok none

/-- One polynomial's coefficients, `Poly`. -/
abbrev mid.mlkem.Poly := low.generic.mlkem.MlkemPoly

/-- ML-KEM-768's arrays: its vector, mulcaches, encoded vector, matrix,
encapsulation key, ciphertext, and decapsulation key. -/
abbrev mid.mlkem.MlKem768.Vec := Std.Array mid.mlkem.Poly 3#usize
abbrev mid.mlkem.MlKem768.Cache := Std.Array low.generic.mlkem.MlkemMulCache 3#usize
abbrev mid.mlkem.MlKem768.Enc := Std.Array (Std.Array U8 384#usize) 3#usize
abbrev mid.mlkem.MlKem768.Mat := Std.Array mid.mlkem.Poly 9#usize
abbrev mid.mlkem.MlKem768.EkBytes := Std.Array U8 1184#usize
abbrev mid.mlkem.MlKem768.CtBytes := Std.Array U8 1088#usize
abbrev mid.mlkem.MlKem768.DkBytes := Std.Array U8 2400#usize

/-- `impl Params for MlKem768`'s record type. -/
abbrev mid.mlkem.MlKem768.Params :=
  mid.mlkem.Params mid.mlkem.MlKem768 mid.mlkem.MlKem768.Vec mid.mlkem.MlKem768.Mat
    mid.mlkem.MlKem768.EkBytes mid.mlkem.MlKem768.CtBytes mid.mlkem.MlKem768.DkBytes
    mid.mlkem.MlKem768.Cache mid.mlkem.MlKem768.Enc

/-- ML-KEM-768's decapsulation key, `mid::mlkem::DecapKey<MlKem768>`. -/
abbrev mid.mlkem.MlKem768.DecapKey :=
  mid.mlkem.DecapKey mid.mlkem.MlKem768 mid.mlkem.MlKem768.Vec mid.mlkem.MlKem768.Mat
    mid.mlkem.MlKem768.EkBytes mid.mlkem.MlKem768.CtBytes mid.mlkem.MlKem768.DkBytes
    mid.mlkem.MlKem768.Cache mid.mlkem.MlKem768.Enc

/-- `impl Vector for [Poly; 3]`. -/
def mid.mlkem.Vector.array3 :
    mid.mlkem.Vector mid.mlkem.MlKem768.Vec mid.mlkem.MlKem768.Cache mid.mlkem.MlKem768.Enc where
  FixedArraySelfMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_MulCacheMlkemMulCacheInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncodedArrayU8384Inst := mid.mlkem.FixedArray.array _ _

/-- `impl Params for MlKem768`'s constants and its types' impls. Its methods,
which no function the translation holds calls, are `MlKem768.params`'. -/
def mid.mlkem.MlKem768.base : mid.mlkem.MlKem768.Params where
  K := ok 3#usize
  ETA1 := ok 2#usize
  DU := ok 10#usize
  DV := ok 4#usize
  corefmtDebugInst := mid.mlkem.debug _
  corepanicunwind_safeUnwindSafeInst := {}
  corepanicunwind_safeRefUnwindSafeInst := {}
  VectorInst := mid.mlkem.Vector.array3
  FixedArraySelf_MatrixMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_CiphertextBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_DecapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  keygen _ _ := fail .panic
  decaps _ _ _ _ := fail .panic
  parse _ _ := fail .panic
  parse_decap_key _ _ := fail .panic
  encaps _ _ _ := fail .panic

/-- `impl Params for MlKem768`: `base`, with `algorithms!`'s methods. -/
def mid.mlkem.MlKem768.params : mid.mlkem.MlKem768.Params :=
  { mid.mlkem.MlKem768.base with
    keygen := fun _ seed => mid.mlkem.DecapKey.keygen_mitigated mid.mlkem.MlKem768.base seed
    decaps := fun _ key ek c => mid.mlkem.DecapKey.decaps_mitigated mid.mlkem.MlKem768.base key ek c
    parse := fun _ input => mid.mlkem.EncapKey.parse_mitigated mid.mlkem.MlKem768.base input
    parse_decap_key := fun _ dk => mid.mlkem.DecapKey.parse_mitigated mid.mlkem.MlKem768.base dk
    encaps := fun _ key m => mid.mlkem.EncapKey.encaps_mitigated mid.mlkem.MlKem768.base key m }

/-- ML-KEM-512's marker type, `mid::mlkem::MlKem512`, an empty enum. -/
inductive mid.mlkem.MlKem512 : Type

/-- ML-KEM-512's arrays: its vector, mulcaches, encoded vector, matrix,
encapsulation key, ciphertext, and decapsulation key. -/
abbrev mid.mlkem.MlKem512.Vec := Std.Array mid.mlkem.Poly 2#usize
abbrev mid.mlkem.MlKem512.Cache := Std.Array low.generic.mlkem.MlkemMulCache 2#usize
abbrev mid.mlkem.MlKem512.Enc := Std.Array (Std.Array U8 384#usize) 2#usize
abbrev mid.mlkem.MlKem512.Mat := Std.Array mid.mlkem.Poly 4#usize
abbrev mid.mlkem.MlKem512.EkBytes := Std.Array U8 800#usize
abbrev mid.mlkem.MlKem512.CtBytes := Std.Array U8 768#usize
abbrev mid.mlkem.MlKem512.DkBytes := Std.Array U8 1632#usize

/-- `impl Params for MlKem512`'s record type. -/
abbrev mid.mlkem.MlKem512.Params :=
  mid.mlkem.Params mid.mlkem.MlKem512 mid.mlkem.MlKem512.Vec mid.mlkem.MlKem512.Mat
    mid.mlkem.MlKem512.EkBytes mid.mlkem.MlKem512.CtBytes mid.mlkem.MlKem512.DkBytes
    mid.mlkem.MlKem512.Cache mid.mlkem.MlKem512.Enc

/-- ML-KEM-512's decapsulation key, `mid::mlkem::DecapKey<MlKem512>`. -/
abbrev mid.mlkem.MlKem512.DecapKey :=
  mid.mlkem.DecapKey mid.mlkem.MlKem512 mid.mlkem.MlKem512.Vec mid.mlkem.MlKem512.Mat
    mid.mlkem.MlKem512.EkBytes mid.mlkem.MlKem512.CtBytes mid.mlkem.MlKem512.DkBytes
    mid.mlkem.MlKem512.Cache mid.mlkem.MlKem512.Enc

/-- `impl Vector for [Poly; 2]`. -/
def mid.mlkem.Vector.array2 :
    mid.mlkem.Vector mid.mlkem.MlKem512.Vec mid.mlkem.MlKem512.Cache mid.mlkem.MlKem512.Enc where
  FixedArraySelfMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_MulCacheMlkemMulCacheInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncodedArrayU8384Inst := mid.mlkem.FixedArray.array _ _

/-- `impl Params for MlKem512`'s constants and its types' impls. Its methods,
which no function the translation holds calls, are `MlKem512.params`'. -/
def mid.mlkem.MlKem512.base : mid.mlkem.MlKem512.Params where
  K := ok 2#usize
  ETA1 := ok 3#usize
  DU := ok 10#usize
  DV := ok 4#usize
  corefmtDebugInst := mid.mlkem.debug _
  corepanicunwind_safeUnwindSafeInst := {}
  corepanicunwind_safeRefUnwindSafeInst := {}
  VectorInst := mid.mlkem.Vector.array2
  FixedArraySelf_MatrixMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_CiphertextBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_DecapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  keygen _ _ := fail .panic
  decaps _ _ _ _ := fail .panic
  parse _ _ := fail .panic
  parse_decap_key _ _ := fail .panic
  encaps _ _ _ := fail .panic

/-- `impl Params for MlKem512`: `base`, with `algorithms!`'s methods. -/
def mid.mlkem.MlKem512.params : mid.mlkem.MlKem512.Params :=
  { mid.mlkem.MlKem512.base with
    keygen := fun _ seed => mid.mlkem.DecapKey.keygen_mitigated mid.mlkem.MlKem512.base seed
    decaps := fun _ key ek c => mid.mlkem.DecapKey.decaps_mitigated mid.mlkem.MlKem512.base key ek c
    parse := fun _ input => mid.mlkem.EncapKey.parse_mitigated mid.mlkem.MlKem512.base input
    parse_decap_key := fun _ dk => mid.mlkem.DecapKey.parse_mitigated mid.mlkem.MlKem512.base dk
    encaps := fun _ key m => mid.mlkem.EncapKey.encaps_mitigated mid.mlkem.MlKem512.base key m }

/-- ML-KEM-1024's marker type, `mid::mlkem::MlKem1024`, an empty enum. -/
inductive mid.mlkem.MlKem1024 : Type

/-- ML-KEM-1024's arrays: its vector, mulcaches, encoded vector, matrix,
encapsulation key, ciphertext, and decapsulation key. -/
abbrev mid.mlkem.MlKem1024.Vec := Std.Array mid.mlkem.Poly 4#usize
abbrev mid.mlkem.MlKem1024.Cache := Std.Array low.generic.mlkem.MlkemMulCache 4#usize
abbrev mid.mlkem.MlKem1024.Enc := Std.Array (Std.Array U8 384#usize) 4#usize
abbrev mid.mlkem.MlKem1024.Mat := Std.Array mid.mlkem.Poly 16#usize
abbrev mid.mlkem.MlKem1024.EkBytes := Std.Array U8 1568#usize
abbrev mid.mlkem.MlKem1024.CtBytes := Std.Array U8 1568#usize
abbrev mid.mlkem.MlKem1024.DkBytes := Std.Array U8 3168#usize

/-- `impl Params for MlKem1024`'s record type. -/
abbrev mid.mlkem.MlKem1024.Params :=
  mid.mlkem.Params mid.mlkem.MlKem1024 mid.mlkem.MlKem1024.Vec mid.mlkem.MlKem1024.Mat
    mid.mlkem.MlKem1024.EkBytes mid.mlkem.MlKem1024.CtBytes mid.mlkem.MlKem1024.DkBytes
    mid.mlkem.MlKem1024.Cache mid.mlkem.MlKem1024.Enc

/-- ML-KEM-1024's decapsulation key, `mid::mlkem::DecapKey<MlKem1024>`. -/
abbrev mid.mlkem.MlKem1024.DecapKey :=
  mid.mlkem.DecapKey mid.mlkem.MlKem1024 mid.mlkem.MlKem1024.Vec mid.mlkem.MlKem1024.Mat
    mid.mlkem.MlKem1024.EkBytes mid.mlkem.MlKem1024.CtBytes mid.mlkem.MlKem1024.DkBytes
    mid.mlkem.MlKem1024.Cache mid.mlkem.MlKem1024.Enc

/-- `impl Vector for [Poly; 4]`. -/
def mid.mlkem.Vector.array4 :
    mid.mlkem.Vector mid.mlkem.MlKem1024.Vec mid.mlkem.MlKem1024.Cache mid.mlkem.MlKem1024.Enc where
  FixedArraySelfMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_MulCacheMlkemMulCacheInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncodedArrayU8384Inst := mid.mlkem.FixedArray.array _ _

/-- `impl Params for MlKem1024`'s constants and its types' impls. Its methods,
which no function the translation holds calls, are `MlKem1024.params`'. -/
def mid.mlkem.MlKem1024.base : mid.mlkem.MlKem1024.Params where
  K := ok 4#usize
  ETA1 := ok 2#usize
  DU := ok 11#usize
  DV := ok 5#usize
  corefmtDebugInst := mid.mlkem.debug _
  corepanicunwind_safeUnwindSafeInst := {}
  corepanicunwind_safeRefUnwindSafeInst := {}
  VectorInst := mid.mlkem.Vector.array4
  FixedArraySelf_MatrixMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_CiphertextBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_DecapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  keygen _ _ := fail .panic
  decaps _ _ _ _ := fail .panic
  parse _ _ := fail .panic
  parse_decap_key _ _ := fail .panic
  encaps _ _ _ := fail .panic

/-- `impl Params for MlKem1024`: `base`, with `algorithms!`'s methods. -/
def mid.mlkem.MlKem1024.params : mid.mlkem.MlKem1024.Params :=
  { mid.mlkem.MlKem1024.base with
    keygen := fun _ seed => mid.mlkem.DecapKey.keygen_mitigated mid.mlkem.MlKem1024.base seed
    decaps := fun _ key ek c => mid.mlkem.DecapKey.decaps_mitigated mid.mlkem.MlKem1024.base key ek c
    parse := fun _ input => mid.mlkem.EncapKey.parse_mitigated mid.mlkem.MlKem1024.base input
    parse_decap_key := fun _ dk => mid.mlkem.DecapKey.parse_mitigated mid.mlkem.MlKem1024.base dk
    encaps := fun _ key m => mid.mlkem.EncapKey.encaps_mitigated mid.mlkem.MlKem1024.base key m }

/-! ## `mid::mlkem`'s keys' methods -/

section
variable {X Vec Mat Ek Ct Dk Cache Enc : Type}
  (P : mid.mlkem.Params X Vec Mat Ek Ct Dk Cache Enc)

/-- `DecapKey::keygen_internal`. -/
def mid.mlkem.DecapKey.keygen_internal (seed : Std.Array U8 64#usize) :
    Result (mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc) :=
  P.keygen () seed

/-- `DecapKey::generate`. -/
def mid.mlkem.DecapKey.generate :
    Result (core.result.Result (mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc × Std.Array U8 64#usize)
      error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (s, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8))
  let (r, _, s1) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e)
  | .Ok () =>
    let seed := back s1
    let key ← mid.mlkem.DecapKey.keygen_internal P seed
    ok (.Ok (key, seed))

/-- `DecapKey::from_seed`. -/
def mid.mlkem.DecapKey.from_seed (seed : Std.Array U8 64#usize) :
    Result (mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc) := do
  let _ ← low.entry.Entry.new_secret
  mid.mlkem.DecapKey.keygen_internal P seed

/-- `DecapKey::decaps`. -/
def mid.mlkem.DecapKey.decaps (self : mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc) (c : Ct) :
    Result mid.mlkem.SharedSecret := do
  let _ ← low.entry.Entry.new_secret
  P.decaps () self self.ek_pke c

/-- `DecapKey::decaps_with`. -/
def mid.mlkem.DecapKey.decaps_with (self : mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc)
    (ek : mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc) (c : Ct) : Result mid.mlkem.SharedSecret := do
  let _ ← low.entry.Entry.new_secret
  P.decaps () self ek c

/-- `DecapKey::as_bytes`. -/
def mid.mlkem.DecapKey.as_bytes (self : mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc) : Result Dk := do
  let _ ← low.entry.Entry.new_secret
  mid.mlkem.DecapKey.encode P self

/-- `DecapKey::parse`. -/
def mid.mlkem.DecapKey.parse (dk : Dk) :
    Result (core.result.Result (mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc) error.Error) := do
  let _ ← low.entry.Entry.new_secret
  P.parse_decap_key () dk

/-- `EncapKey::from_bytes`. -/
def mid.mlkem.EncapKey.from_bytes (input : Ek) :
    Result (core.result.Result (mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc) error.Error) := do
  let _ ← low.entry.Entry.new_public
  P.parse () input

/-- `EncapKey::encaps_internal`. -/
def mid.mlkem.EncapKey.encaps_internal (self : mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc)
    (m : mid.mlkem.Message) : Result (mid.mlkem.SharedSecret × Ct) :=
  P.encaps () self m

/-- `EncapKey::encaps`. -/
def mid.mlkem.EncapKey.encaps (self : mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc) :
    Result (core.result.Result (mid.mlkem.SharedSecret × Ct) error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (s, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 32#usize 0#u8))
  let (r, _, s1) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e)
  | .Ok () =>
    let res ← mid.mlkem.EncapKey.encaps_internal P self (back s1)
    ok (.Ok res)

/-- `EncapKey::as_bytes`. -/
def mid.mlkem.EncapKey.as_bytes (self : mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc) : Result Ek :=
  ok self.bytes

/-- `Ciphertext::from_slice`. -/
def mid.mlkem.Ciphertext.from_slice (bytes : Slice U8) : Result (Option Ct) :=
  P.FixedArraySelf_CiphertextBytesU8Inst.from_slice bytes

/-- `Ciphertext::as_ref`. -/
def mid.mlkem.Ciphertext.as_ref (self : Ct) : Result (Slice U8) :=
  P.FixedArraySelf_CiphertextBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref self

end

/-! ## `high::kem` -/

/-- `high::kem::Algorithm`: an algorithm's types, with `Seed`'s `FixedArray`
impl and the `AsRef` impls the API reads, and its methods. -/
structure high.kem.Algorithm where
  DecapKey : Type
  EncapKey : Type
  Ciphertext : Type
  SharedSecret : Type
  Seed : Type
  SeedInst : mid.mlkem.FixedArray Seed U8
  ciphertext_as_ref : Ciphertext → Result (Slice U8)
  shared_secret_as_ref : SharedSecret → Result (Std.Array U8 32#usize)
  generate : Result (core.result.Result (DecapKey × Seed) error.Error)
  from_seed : Seed → Result (core.result.Result DecapKey error.Error)
  public_key : DecapKey → Result (EncapKey × DecapKey)
  decapsulate : DecapKey → EncapKey → Ciphertext → Result SharedSecret
  parse_encapsulation_key : Slice U8 → Result (core.result.Result EncapKey error.Error)
  encapsulation_key_bytes : EncapKey → Result (Slice U8)
  encapsulate : EncapKey → Result (core.result.Result (SharedSecret × Ciphertext) error.Error)
  parse_ciphertext : Slice U8 → Result (core.result.Result Ciphertext error.Error)

/-- `impl<P: Params> Algorithm for P`. Reducible, so that the API's types,
which name the impl's, unify with the `Params` impl's. -/
@[reducible] def high.kem.mlkem {X Vec Mat Ek Ct Dk Cache Enc : Type} (P : mid.mlkem.Params X Vec Mat Ek Ct Dk Cache Enc) :
    high.kem.Algorithm where
  DecapKey := mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc
  EncapKey := mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc
  Ciphertext := Ct
  SharedSecret := mid.mlkem.SharedSecret
  Seed := Std.Array U8 64#usize
  SeedInst := mid.mlkem.FixedArray.array U8 64#usize
  ciphertext_as_ref := mid.mlkem.Ciphertext.as_ref P
  shared_secret_as_ref s := ok s
  generate := mid.mlkem.DecapKey.generate P
  from_seed seed := do
    let key ← mid.mlkem.DecapKey.from_seed P seed
    ok (.Ok key)
  public_key := mid.mlkem.DecapKey.split_encapsulation_key P
  decapsulate := mid.mlkem.DecapKey.decaps_with P
  parse_encapsulation_key bytes := do
    let o ← P.FixedArraySelf_EncapKeyBytesU8Inst.from_slice bytes
    match o with
    | none => do
      let e ← error.Error.Insts.CoreConvertFromKeyFormatError.from .WrongLength
      ok (.Err e)
    | some b => mid.mlkem.EncapKey.from_bytes P b
  encapsulation_key_bytes key := do
    let b ← mid.mlkem.EncapKey.as_bytes key
    P.FixedArraySelf_EncapKeyBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref b
  encapsulate := mid.mlkem.EncapKey.encaps P
  parse_ciphertext bytes := do
    let o ← mid.mlkem.Ciphertext.from_slice P bytes
    core.option.Option.ok_or o .WrongLength

variable (A : high.kem.Algorithm)

/-- `SeedSlot<A>`. -/
structure high.kem.SeedSlot where
  bytes : A.Seed
  held : U64

/-- `EncapsulationKey<A>`. -/
structure high.kem.EncapsulationKey where
  key : A.EncapKey

/-- `DecapsulationKey<A>`. -/
structure high.kem.DecapsulationKey where
  key : A.DecapKey
  «public» : high.kem.EncapsulationKey A
  seed : high.kem.SeedSlot A

/-- `Ciphertext<A>`. -/
@[reducible] def high.kem.Ciphertext := A.Ciphertext

/-- `SharedSecret<A>`. -/
@[reducible] def high.kem.SharedSecret := A.SharedSecret

/-- `Seed<A>`. -/
@[reducible] def high.kem.Seed := A.Seed

/-- `DecapsulationKey::from_parts`. -/
def high.kem.DecapsulationKey.from_parts (key : A.DecapKey) (seed : Option A.Seed) :
    Result (high.kem.DecapsulationKey A) := do
  let (pk, key) ← A.public_key key
  let bytes ← match seed with
    | some s => ok s
    | none => A.SeedInst.filled 0#u8
  ok { «public» := { key := pk }, key, seed := { held := if seed.isSome then 1#u64 else 0#u64, bytes } }

/-- `DecapsulationKey::generate`. -/
def high.kem.DecapsulationKey.generate :
    Result (core.result.Result (high.kem.DecapsulationKey A) error.Error) := do
  let r ← A.generate
  match r with
  | .Err e => ok (.Err e)
  | .Ok (key, seed) => do
    let k ← high.kem.DecapsulationKey.from_parts A key (some seed)
    ok (.Ok k)

/-- `DecapsulationKey::from_seed`. -/
def high.kem.DecapsulationKey.from_seed (seed : Slice U8) :
    Result (core.result.Result (high.kem.DecapsulationKey A) error.Error) := do
  let o ← A.SeedInst.from_slice seed
  match o with
  | none => do
    let e ← error.Error.Insts.CoreConvertFromKeyFormatError.from .WrongLength
    ok (.Err e)
  | some s => do
    let r ← A.from_seed s
    match r with
    | .Err e => ok (.Err e)
    | .Ok key => do
      let k ← high.kem.DecapsulationKey.from_parts A key (some s)
      ok (.Ok k)

/-- `DecapsulationKey::to_seed`. -/
def high.kem.DecapsulationKey.to_seed (self : high.kem.DecapsulationKey A) :
    Result (Option (high.kem.Seed A)) :=
  if self.seed.held = 0#u64 then ok none
  else do
    let _ ← low.entry.Entry.new_secret
    let s ← A.SeedInst.corecloneCloneInst.clone self.seed.bytes
    ok (some s)

/-- `DecapsulationKey::public_key`. -/
def high.kem.DecapsulationKey.public_key (self : high.kem.DecapsulationKey A) :
    Result (high.kem.EncapsulationKey A) :=
  ok self.public

/-- `DecapsulationKey::decapsulate`. -/
def high.kem.DecapsulationKey.decapsulate (self : high.kem.DecapsulationKey A)
    (ciphertext : high.kem.Ciphertext A) : Result (high.kem.SharedSecret A) :=
  A.decapsulate self.key self.public.key ciphertext

/-- `Seed::as_ref`. -/
def high.kem.Seed.as_ref (self : high.kem.Seed A) : Result (Slice U8) :=
  A.SeedInst.coreconvertAsRefSelfSliceInst.as_ref self

/-- `EncapsulationKey::new`. -/
def high.kem.EncapsulationKey.new (bytes : Slice U8) :
    Result (core.result.Result (high.kem.EncapsulationKey A) error.Error) := do
  let r ← A.parse_encapsulation_key bytes
  match r with
  | .Err e => ok (.Err e)
  | .Ok key => ok (.Ok { key })

/-- `EncapsulationKey::encapsulate`. -/
def high.kem.EncapsulationKey.encapsulate (self : high.kem.EncapsulationKey A) :
    Result (core.result.Result (high.kem.Ciphertext A × high.kem.SharedSecret A) error.Error) := do
  let r ← A.encapsulate self.key
  match r with
  | .Err e => ok (.Err e)
  | .Ok (secret, ciphertext) => ok (.Ok (ciphertext, secret))

/-- `EncapsulationKey::as_ref`. -/
def high.kem.EncapsulationKey.as_ref (self : high.kem.EncapsulationKey A) : Result (Slice U8) :=
  A.encapsulation_key_bytes self.key

/-- `Ciphertext::new`. -/
def high.kem.Ciphertext.new (bytes : Slice U8) :
    Result (core.result.Result (high.kem.Ciphertext A) error.Error) := do
  let r ← A.parse_ciphertext bytes
  match r with
  | .Err e => ok (.Err e)
  | .Ok c => ok (.Ok c)

/-- `Ciphertext::as_ref`. -/
def high.kem.Ciphertext.as_ref (self : high.kem.Ciphertext A) : Result (Slice U8) :=
  A.ciphertext_as_ref self

/-- `SharedSecret::as_ref`. -/
def high.kem.SharedSecret.as_ref (self : high.kem.SharedSecret A) : Result (Slice U8) := do
  let s ← A.shared_secret_as_ref self
  ok (Std.Array.to_slice s)

/-! ## `high::kem`'s ML-KEM-only methods -/

section
variable {X Vec Mat Ek Ct Dk Cache Enc : Type}
  (P : mid.mlkem.Params X Vec Mat Ek Ct Dk Cache Enc)

/-- `DecapsulationKey::new`. -/
def high.kem.DecapsulationKey.new (bytes : Slice U8) :
    Result (core.result.Result (high.kem.DecapsulationKey (high.kem.mlkem P)) error.Error) := do
  let o ← P.FixedArraySelf_DecapKeyBytesU8Inst.from_slice bytes
  match o with
  | none => do
    let e ← error.Error.Insts.CoreConvertFromKeyFormatError.from .WrongLength
    ok (.Err e)
  | some b => do
    let r ← mid.mlkem.DecapKey.parse P b
    match r with
    | .Err e => ok (.Err e)
    | .Ok key => do
      let k ← high.kem.DecapsulationKey.from_parts (high.kem.mlkem P) key none
      ok (.Ok k)

/-- `DecapsulationKey::to_bytes`. -/
def high.kem.DecapsulationKey.to_bytes (self : high.kem.DecapsulationKey (high.kem.mlkem P)) : Result Dk :=
  mid.mlkem.DecapKey.as_bytes P self.key

/-- `DecapsulationKeyBytes::as_ref`. -/
def high.kem.DecapsulationKeyBytes.as_ref (self : Dk) : Result (Slice U8) :=
  P.FixedArraySelf_DecapKeyBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref self

/-- `Message::from_random_bytes`: the message, whose bytes are `bytes`. -/
def high.kem.Message.from_random_bytes (bytes : Std.Array U8 32#usize) : Result mid.mlkem.Message := do
  let _ ← low.entry.Entry.new_secret
  ok bytes

/-- `Message::encapsulate`. -/
def high.kem.Message.encapsulate (self : mid.mlkem.Message)
    (key : high.kem.EncapsulationKey (high.kem.mlkem P)) : Result (Ct × mid.mlkem.SharedSecret) := do
  let _ ← low.entry.Entry.new_secret
  let (secret, ciphertext) ← mid.mlkem.EncapKey.encaps_internal P key.key self
  ok (ciphertext, secret)

end

end rind.x86_64
