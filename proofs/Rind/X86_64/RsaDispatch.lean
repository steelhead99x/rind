module
public import Rind.PanicFree
public import Rind.X86_64.RsaKey
public import Rind.Der.Keys
-- BEGIN rsa_vg
public import Rind.X86_64.SignatureBuffer
public import Rind.X86_64.RsaSign
public import Rind.RsaPssHacl
-- END rsa_vg
-- mcu: public import Rind.X86_64.SignatureBuffer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# The signature API's RSA keys, modelled by hand

`rsa::PublicKey::verify` reaches each algorithm's verification, and
`rsa::KeyPair::sign` each algorithm's signing, through the function pointer
its `VerificationAlgorithm` or `SigningAlgorithm` holds, `sign` writes the
signature with `Buffer::write`, and a public key keeps its encoding in a
`WaitOnce`, whose atomic state and `UnsafeCell` Aeneas cannot translate
either, so the translation stops below them and this file models the Rust
above them for RSASSA-PKCS1-v1_5 and RSASSA-PSS with SHA-256, SHA-384 and
SHA-512, including any-salt PSS and legacy verification, and for loading
public keys and key pairs. Only the targets whose extraction includes the
private key share the signing sections.
`admin/prove` fails unless this quote, and `SignatureBuffer`'s of `Buffer`,
are still that Rust, so a change to it is a change to this model:

```rust
enum HashId {
    Sha256,
    Sha384,
    Sha512,
}

impl HashId {
    /// The hash's output length, in bytes.
    const fn len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }
}

const MAX_PUBLIC_MODULUS_BITS: usize = 8192;

pub(crate) const MAX_PUBLIC_MODULUS_BYTES: usize = MAX_PUBLIC_MODULUS_BITS / 8;

pub(crate) const MAX_PUBLIC_KEY_LEN: usize = rsa_pub::MAX_PUBLIC_MODULUS_BYTES + 64;

enum RsaPadding {
    /// RSASSA-PKCS1-v1_5.
    Pkcs1,
    /// RSASSA-PSS, with MGF1 on the same hash and a salt of this length.
    Pss(PssSalt),
}

struct RsaScheme {
    padding: RsaPadding,
    hash: HashId,
}

type RsaSign =
    for<'a> fn(&rsa::SigningKey, PssSalt, &'a mut [u8], &[u8]) -> Result<&'a [u8], Error>;

type RsaVerify = fn(&rsa::VerifyingKey, Option<PssSalt>, &[u8], &[u8]) -> Result<(), Error>;

impl RsaScheme {
    const fn pss(hash: HashId, salt: PssSalt) -> Self {
        Self {
            padding: RsaPadding::Pss(salt),
            hash,
        }
    }

    /// The PSS salt length, which PKCS#1 v1.5 ignores.
    const fn salt(self) -> PssSalt {
        match self.padding {
            RsaPadding::Pkcs1 => PssSalt::Hash,
            RsaPadding::Pss(salt) => salt,
        }
    }

    const fn signer(self) -> RsaSign {
        match (self.padding, self.hash) {
            (RsaPadding::Pkcs1, HashId::Sha256) => |key, _, out, m| key.sign_pkcs1_sha256(out, m),
            (RsaPadding::Pkcs1, HashId::Sha384) => |key, _, out, m| key.sign_pkcs1_sha384(out, m),
            (RsaPadding::Pkcs1, HashId::Sha512) => |key, _, out, m| key.sign_pkcs1_sha512(out, m),
            (RsaPadding::Pss(_), HashId::Sha256) => rsa::SigningKey::sign_pss_sha256,
            (RsaPadding::Pss(_), HashId::Sha384) => rsa::SigningKey::sign_pss_sha384,
            (RsaPadding::Pss(_), HashId::Sha512) => rsa::SigningKey::sign_pss_sha512,
        }
    }

    const fn verifier(self) -> RsaVerify {
        match (self.padding, self.hash) {
            (RsaPadding::Pkcs1, HashId::Sha256) => |key, _, s, m| key.verify_pkcs1_sha256(s, m),
            (RsaPadding::Pkcs1, HashId::Sha384) => |key, _, s, m| key.verify_pkcs1_sha384(s, m),
            (RsaPadding::Pkcs1, HashId::Sha512) => |key, _, s, m| key.verify_pkcs1_sha512(s, m),
            (RsaPadding::Pss(_), HashId::Sha256) => rsa::VerifyingKey::verify_pss_sha256,
            (RsaPadding::Pss(_), HashId::Sha384) => rsa::VerifyingKey::verify_pss_sha384,
            (RsaPadding::Pss(_), HashId::Sha512) => rsa::VerifyingKey::verify_pss_sha512,
        }
    }

    /// The smallest modulus whose PSS encoding fits the salt, if over
    /// `min_bits`: RFC 8017 section 9.1.1 needs `ceil((bits - 1) / 8)`
    /// bytes for the hash, the salt, and two more.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a hash is at most 64 bytes and a salt at most 2^16 - 1, so fits stays under 2^20"
    )]
    const fn min_bits(self, min_bits: usize) -> usize {
        let salt = match self.padding {
            RsaPadding::Pkcs1 => return min_bits,
            RsaPadding::Pss(PssSalt::Hash) => self.hash.len(),
            RsaPadding::Pss(PssSalt::Max) => 0,
            RsaPadding::Pss(PssSalt::Len(len)) => len as usize,
        };
        let fits = 8 * (self.hash.len() + salt + 1) + 2;
        if fits > min_bits { fits } else { min_bits }
    }
}

enum RsaVerification {
    Scheme(RsaScheme),
    Pkcs1Sha1,
    PssAnySalt(HashId),
}

impl RsaVerification {
    const fn verifier(self) -> RsaVerify {
        match self {
            Self::Scheme(scheme) => scheme.verifier(),
            Self::Pkcs1Sha1 => |key, _, s, m| key.verify_pkcs1_sha1(s, m),
            Self::PssAnySalt(hash) => RsaScheme::pss(hash, PssSalt::Hash).verifier(),
        }
    }

    /// The PSS salt length to verify, `None` for any.
    fn salt(self) -> Option<PssSalt> {
        match self {
            Self::Scheme(scheme) => Some(scheme.salt()),
            Self::Pkcs1Sha1 | Self::PssAnySalt(_) => None,
        }
    }
}

pub struct VerificationAlgorithm {
    verification: RsaVerification,
    min_bits: usize,
    // The only path to the scheme's code, as ECDSA's algorithms hold theirs.
    verify: RsaVerify,
}

const fn verification(scheme: RsaScheme, min_bits: usize) -> VerificationAlgorithm {
    algorithm(RsaVerification::Scheme(scheme), scheme.min_bits(min_bits))
}

const fn algorithm(verification: RsaVerification, min_bits: usize) -> VerificationAlgorithm {
    VerificationAlgorithm {
        verification,
        min_bits,
        verify: verification.verifier(),
    }
}

pub struct SigningAlgorithm {
    scheme: RsaScheme,
    // The only path to the scheme's code, as `VerificationAlgorithm`'s.
    sign: RsaSign,
}

const fn signing(scheme: RsaScheme) -> SigningAlgorithm {
    SigningAlgorithm {
        scheme,
        sign: scheme.signer(),
    }
}

const PKCS1_SHA256_SCHEME: RsaScheme = RsaScheme {
    padding: RsaPadding::Pkcs1,
    hash: HashId::Sha256,
};

const PKCS1_SHA384_SCHEME: RsaScheme = RsaScheme {
    padding: RsaPadding::Pkcs1,
    hash: HashId::Sha384,
};

const PKCS1_SHA512_SCHEME: RsaScheme = RsaScheme {
    padding: RsaPadding::Pkcs1,
    hash: HashId::Sha512,
};

const PSS_SHA256_SCHEME: RsaScheme = RsaScheme::pss(HashId::Sha256, PssSalt::Hash);

const PSS_SHA384_SCHEME: RsaScheme = RsaScheme::pss(HashId::Sha384, PssSalt::Hash);

const PSS_SHA512_SCHEME: RsaScheme = RsaScheme::pss(HashId::Sha512, PssSalt::Hash);

pub(crate) const MIN_BITS: usize = 2048;

pub struct KeyPairComponents<B> {
    /// The modulus and public exponent, without leading zero bytes.
    pub public_key: PublicKeyComponents<B>,
    /// The private exponent.
    pub d: B,
    /// The first prime factor of the modulus.
    pub p: B,
    /// The second prime factor of the modulus.
    pub q: B,
    /// `d` mod `p - 1`.
    pub dp: B,
    /// `d` mod `q - 1`.
    pub dq: B,
    /// The inverse of `q` mod `p`.
    pub qi: B,
}

pub struct PublicKey {
    key: rsa::VerifyingKey,
    encoding: RsaPublicKeyDer,
}

struct RsaPublicKeyDer(Pkcs1Der, [u64; 0]);

type Pkcs1Der = low::WaitOnce<Buffer<{ rsa::MAX_PUBLIC_KEY_LEN }>>;

impl PublicKey {
    /// Parses a PKCS#1 `RSAPublicKey`, refusing a malformed key before any
    /// signature arrives.
    pub fn from_pkcs1(der: &[u8]) -> Result<Self, Error> {
        Self::from_key(rsa::VerifyingKey::from_pkcs1_der(der)?)
    }

    /// Parses a public key from its `SubjectPublicKeyInfo` DER, naming
    /// `rsaEncryption`, `id-RSAES-OAEP`, or `id-ea-rsa` with `NULL`
    /// parameters or none.
    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::from_key(rsa::VerifyingKey::from_spki_der(der)?)
    }

    /// Loads a public key from its big-endian modulus and exponent, as a
    /// JWK carries them.
    pub fn from_components(
        components: &PublicKeyComponents<impl AsRef<[u8]>>,
    ) -> Result<Self, Error> {
        let key = rsa::VerifyingKey::from_components(components.n.as_ref(), components.e.as_ref())?;
        Self::from_key(key)
    }

    fn from_key(key: rsa::VerifyingKey) -> Result<Self, Error> {
        #[cfg(rind_lazy_der)]
        let encoding = low::WaitOnce::new(Buffer::new());
        #[cfg(not(rind_lazy_der))]
        let encoding = Buffer::write(|output| key.to_pkcs1_der(output))?;
        Ok(Self {
            encoding: RsaPublicKeyDer(encoding, []),
            key,
        })
    }

    /// The PKCS#1 DER, encoded now if no use has yet.
    fn pkcs1_der(&self) -> &Buffer<{ rsa::MAX_PUBLIC_KEY_LEN }> {
        #[cfg(rind_lazy_der)]
        let der = self
            .encoding
            .0
            .get_or_build(|| Buffer::encode(|output| self.key.to_pkcs1_der(output)));
        #[cfg(not(rind_lazy_der))]
        let der = &self.encoding.0;
        der
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo` naming
    /// `rsaEncryption`.
    pub fn to_spki(&self) -> Spki {
        Spki::encode::<{ rsa::MAX_SPKI_LEN }>(|output| self.key.to_spki_der(output))
    }

    /// The modulus's length in bytes, which is also its signatures' length,
    /// so a caller can refuse a small key before it verifies anything.
    pub fn modulus_len(&self) -> usize {
        self.key.modulus_len_bits().div_ceil(8)
    }

    /// The modulus's length in bits, for a caller that enforces its own floor,
    /// such as one mirroring a library that refuses a key under 2048 bits.
    pub fn modulus_bits(&self) -> usize {
        self.key.modulus_len_bits()
    }

    /// Verifies `signature` over `message` with `algorithm`, refusing a
    /// malformed signature, and refusing the key if its modulus is below
    /// the algorithm's floor.
    pub fn verify(
        &self,
        algorithm: &VerificationAlgorithm,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Error> {
        if self.key.modulus_len_bits() < algorithm.min_bits {
            return Err(KeyFormatError::RsaModulus.into());
        }
        (algorithm.verify)(&self.key, algorithm.verification.salt(), signature, message)
    }
}

pub struct Signature(Buffer<MAX_PUBLIC_MODULUS_BYTES>);

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

pub struct KeyPair {
    key: rsa::SigningKey,
    public: PublicKey,
}

impl KeyPair {
    /// Generates a key pair of `size` from the system random source.
    ///
    /// This is slow: about 30 milliseconds for 2048 bits, and 15 seconds or
    /// more for 8192 bits, with no upper bound. Its timing reveals only which
    /// candidate primes it discards.
    pub fn generate(size: RsaKeySize) -> Result<Self, Error> {
        Self::new(rsa::SigningKey::generate(size)?)
    }

    /// Loads a PKCS#8 v1 RSA private key, named `rsaEncryption`,
    /// `id-RSAES-OAEP`, or `id-ea-rsa`.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        Self::new(rsa::SigningKey::from_pkcs8_der(der)?)
    }

    /// Loads a PKCS#1 `RSAPrivateKey`.
    pub fn from_pkcs1(der: &[u8]) -> Result<Self, Error> {
        Self::new(rsa::SigningKey::from_pkcs1_der(der)?)
    }

    /// Loads a private key from its big-endian integers, as a JWK carries
    /// them, refusing one whose integers disagree.
    pub fn from_components(
        components: &KeyPairComponents<impl AsRef<[u8]>>,
    ) -> Result<Self, Error> {
        Self::new(rsa::SigningKey::from_components(&rsa::Components {
            n: components.public_key.n.as_ref(),
            e: components.public_key.e.as_ref(),
            d: components.d.as_ref(),
            p: components.p.as_ref(),
            q: components.q.as_ref(),
            dp: components.dp.as_ref(),
            dq: components.dq.as_ref(),
            qi: components.qi.as_ref(),
        })?)
    }

    fn new(key: rsa::SigningKey) -> Result<Self, Error> {
        let public = PublicKey::from_key(key.public_key())?;
        Ok(Self { key, public })
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// The bit lengths of the primes `p` and `q`, for a loader that sizes
    /// keys by them, as ring does.
    ///
    /// Loading a key already reveals them, as aws-lc treats them as public,
    /// and the encoding's framing shows their byte lengths.
    pub fn prime_bits(&self) -> [usize; 2] {
        self.key.prime_bits()
    }

    /// Signs `message` with `algorithm`, as long as the modulus.
    ///
    /// A PSS salt too long for the modulus is refused as the key's size.
    pub fn sign(&self, algorithm: &SigningAlgorithm, message: &[u8]) -> Result<Signature, Error> {
        Buffer::write(|output| {
            let output = output
                .get_mut(..self.key.modulus_len_bytes())
                .ok_or(Error::WrongLength)?;
            (algorithm.sign)(&self.key, algorithm.scheme.salt(), output, message)
        })
        .map(Signature)
    }

    /// Encodes the private key as PKCS#8.
    pub fn to_pkcs8(&self) -> Pkcs8 {
        Pkcs8::encode::<{ rsa::MAX_PKCS8_LEN }>(|output| self.key.to_pkcs8_der(output))
    }
}

    pub static PKCS1_SHA256: SigningAlgorithm = signing(PKCS1_SHA256_SCHEME);

    pub static PKCS1_SHA384: SigningAlgorithm = signing(PKCS1_SHA384_SCHEME);

    pub static PKCS1_SHA512: SigningAlgorithm = signing(PKCS1_SHA512_SCHEME);

    pub static PSS_SHA256: SigningAlgorithm = signing(PSS_SHA256_SCHEME);

    pub static PSS_SHA384: SigningAlgorithm = signing(PSS_SHA384_SCHEME);

    pub static PSS_SHA512: SigningAlgorithm = signing(PSS_SHA512_SCHEME);

    pub static PKCS1_SHA256: VerificationAlgorithm = verification(PKCS1_SHA256_SCHEME, MIN_BITS);

    pub static PKCS1_SHA384: VerificationAlgorithm = verification(PKCS1_SHA384_SCHEME, MIN_BITS);

    pub static PKCS1_SHA512: VerificationAlgorithm = verification(PKCS1_SHA512_SCHEME, MIN_BITS);

    pub static PSS_SHA256: VerificationAlgorithm = verification(PSS_SHA256_SCHEME, MIN_BITS);

    pub static PSS_SHA384: VerificationAlgorithm = verification(PSS_SHA384_SCHEME, MIN_BITS);

    pub static PSS_SHA512: VerificationAlgorithm = verification(PSS_SHA512_SCHEME, MIN_BITS);

const fn sha1_verification(min_bits: usize) -> VerificationAlgorithm {
    algorithm(RsaVerification::Pkcs1Sha1, min_bits)
}

    pub static PSS_SHA256_ANY_SALT: VerificationAlgorithm =
        algorithm(RsaVerification::PssAnySalt(HashId::Sha256), MIN_BITS);

    pub static PSS_SHA384_ANY_SALT: VerificationAlgorithm =
        algorithm(RsaVerification::PssAnySalt(HashId::Sha384), MIN_BITS);

    pub static PSS_SHA512_ANY_SALT: VerificationAlgorithm =
        algorithm(RsaVerification::PssAnySalt(HashId::Sha512), MIN_BITS);

        pub static PKCS1_SHA1: VerificationAlgorithm = sha1_verification(MIN_BITS);

        pub static PKCS1_1024_SHA1: VerificationAlgorithm = sha1_verification(1024);

        pub static PKCS1_1024_SHA256: VerificationAlgorithm =
            verification(PKCS1_SHA256_SCHEME, 1024);

        pub static PKCS1_1024_SHA512: VerificationAlgorithm =
            verification(PKCS1_SHA512_SCHEME, 1024);

        pub static PKCS1_3072_SHA384: VerificationAlgorithm =
            verification(PKCS1_SHA384_SCHEME, 3072);

```

The model departs from the Rust in these ways, and adds no axiom:

- A `VerificationAlgorithm` is its `min_bits` and its `verify` with its
  `verification.salt()` passed, as `(key, signature, message)`.
  For the six standard SHA-2 statics the floor stays 2048 bits. Even SHA-512 PSS
  with a 64-byte salt needs only 8 · (64 + 64 + 1) + 2 = 1034 bits.
  PKCS#1 v1.5 ignores the salt and PSS uses `Some(PssSalt::Hash)`.
- `RsaVerification::PssAnySalt(hash)` verifies as `RsaScheme::pss(hash, ..)`
  does, with salt `None`, and `Pkcs1Sha1` by
  `|key, _, s, m| key.verify_pkcs1_sha1(s, m)`. The `verify::legacy` statics
  differ from the PKCS#1 v1.5 ones in their floor alone.
- On x86_64 Linux, which has `std` and compare-and-swap, build.rs sets
  `rind_lazy_der` (not in the FIPS module, which this does not model), so
  `Pkcs1Der` is the `WaitOnce` quoted: `from_key` makes it empty, writing
  nothing, and the `Buffer::write` of `to_pkcs1_der` under the other `cfg`
  is not compiled. A `PublicKey` is its `key`: its `encoding`, an empty
  cell at load, which only `pkcs1_der`, and so `AsRef`, fills, holds no
  value any theorem here reads, so it is not modelled. The MCU's copy, whose
  bare-metal `target_os = "none"` build has no `std`, so that build.rs sets
  no `rind_lazy_der`, models the other `cfg`: `from_key` returns the key once `Buffer::write` of
  the translated `to_pkcs1_der` returns its encoding, and that error
  otherwise. The shared DER encoder proof discharges the eager write on
  every key `from_unsigned` loads.
- `PublicKey::from_components` takes the components' `n` and `e` as
  slices, what their `as_ref` returns.
- `pkcs1_components` and `spki_components`, which `from_pkcs1_der` and
  `from_spki_der` read their components with, are `Rind.Der`'s, which
  `Rind.Der.Keys` proves, as are `private_components` and
  `pkcs8_private_components`, which `SigningKey::from_pkcs1_der` and
  `from_pkcs8_der`, translated, read their components with.
- A `KeyPair` is its `key` and its `public` key. `KeyPair::new` calls the
  translated `SigningKey::public_key` and `PublicKey::from_key`.
- `KeyPair::from_components` takes the components' integers as slices, what
  their `as_ref` returns.
- `Buffer::write` is `SignatureBuffer`'s.
- A `SigningAlgorithm` is its `sign` with its `scheme.salt()` passed, as
  `(key, output, message)`: `signing` pairs the `scheme` with that scheme's
  own `signer()`. `RsaHash` selects the translated signing method.
  PKCS#1 v1.5 ignores the salt and PSS takes `PssSalt::Hash`.
- `KeyPair::sign`'s `.get_mut(..).ok_or(Error::WrongLength)?` is a `match` on
  the `Option`, and `.map(Signature)` is the identity: the translation's
  `Signature` is its `Buffer`, of `MAX_PUBLIC_MODULUS_BYTES`, 1024 bytes.
- `?` is a `match`, since each error it passes on is already an `Error`.
- `to_spki`, `modulus_len`, `modulus_bits`, `pkcs1_der`, `PublicKey`'s
  `AsRef`, `prime_bits`, and `to_pkcs8` are outside this model. On x86_64,
  `RsaGenerate.lean` proves what
  `KeyPair::generate` returns in `rsa_key_pair_generate_spec`.

Drops are not modelled, as everywhere in the translation.
-/

namespace rind.x86_64

open rind.x86_64.rsa

/-- `VerificationAlgorithm`: the smallest modulus it accepts, and its
`verify` with its `verification.salt()` passed, as `(key, signature,
message)`. -/
structure high.signature.rsa.VerificationAlgorithm where
  min_bits : Std.Usize
  verify : high.rsa.VerifyingKey → Slice Std.U8 → Slice Std.U8 →
    Result (core.result.Result Unit error.Error)

/-- `PublicKey`, its `key`: its `encoding`, empty at load, is not modelled. -/
structure high.signature.rsa.PublicKey where
  key : high.rsa.VerifyingKey

-- BEGIN lazy DER
/-- `PublicKey::from_key`, which makes the encoding's cell empty. -/
def high.signature.rsa.PublicKey.from_key (key : high.rsa.VerifyingKey) :
    Result (core.result.Result high.signature.rsa.PublicKey error.Error) :=
  ok (.Ok { key })
-- END lazy DER
-- mcu: /-- `PublicKey::from_key`, which encodes the key's PKCS#1 DER at once. -/
-- mcu: def high.signature.rsa.PublicKey.from_key (key : high.rsa.VerifyingKey) :
-- mcu:     Result (core.result.Result high.signature.rsa.PublicKey error.Error) := do
-- mcu:   let r ← high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key)
-- mcu:   match r with
-- mcu:   | .Ok _ => ok (.Ok { key })
-- mcu:   | .Err e => ok (.Err e)
-- mcu:
/-- `PublicKey::from_pkcs1`. -/
def high.signature.rsa.PublicKey.from_pkcs1 (der : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.PublicKey error.Error) := do
  let r ← high.rsa.VerifyingKey.from_pkcs1_der der
  match r with
  | .Ok key => high.signature.rsa.PublicKey.from_key key
  | .Err e => ok (.Err e)

/-- `PublicKey::from_spki`. -/
def high.signature.rsa.PublicKey.from_spki (der : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.PublicKey error.Error) := do
  let r ← high.rsa.VerifyingKey.from_spki_der der
  match r with
  | .Ok key => high.signature.rsa.PublicKey.from_key key
  | .Err e => ok (.Err e)

/-- `PublicKey::from_components`, with the components' `n` and `e`. -/
def high.signature.rsa.PublicKey.from_components (n e : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.PublicKey error.Error) := do
  let r ← high.rsa.VerifyingKey.from_components n e
  match r with
  | .Ok key => high.signature.rsa.PublicKey.from_key key
  | .Err e => ok (.Err e)

-- BEGIN rsa_vg
/-- `KeyPair`: the private key and its public key. -/
structure high.signature.rsa.KeyPair where
  key : high.rsa.SigningKey
  «public» : high.signature.rsa.PublicKey

/-- `KeyPair::new`. -/
def high.signature.rsa.KeyPair.new (key : high.rsa.SigningKey) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let vk ← high.rsa.SigningKey.public_key key
  let r ← high.signature.rsa.PublicKey.from_key vk
  match r with
  | .Ok pk => ok (.Ok { key, «public» := pk })
  | .Err e => ok (.Err e)

/-- `KeyPair::from_pkcs8`. -/
def high.signature.rsa.KeyPair.from_pkcs8 (der : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let r ← high.rsa.SigningKey.from_pkcs8_der der
  match r with
  | .Ok key => high.signature.rsa.KeyPair.new key
  | .Err e => ok (.Err e)

/-- `KeyPair::from_pkcs1`. -/
def high.signature.rsa.KeyPair.from_pkcs1 (der : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let r ← high.rsa.SigningKey.from_pkcs1_der der
  match r with
  | .Ok key => high.signature.rsa.KeyPair.new key
  | .Err e => ok (.Err e)

/-- `KeyPair::from_components`, with the components' integers. -/
def high.signature.rsa.KeyPair.from_components (n e d p q dp dq qi : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let r ← high.rsa.SigningKey.from_components { n, e, d, p, q, dp, dq, qi }
  match r with
  | .Ok key => high.signature.rsa.KeyPair.new key
  | .Err e => ok (.Err e)
-- END rsa_vg

/-- `PublicKey::verify`. -/
def high.signature.rsa.PublicKey.verify (self : high.signature.rsa.PublicKey)
    (algorithm : high.signature.rsa.VerificationAlgorithm) (message signature : Slice Std.U8) :
    Result (core.result.Result Unit error.Error) := do
  let bits ← high.rsa.VerifyingKey.modulus_len_bits self.key
  if bits < algorithm.min_bits then
    let e ← core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromKeyFormatError
      error.KeyFormatError.RsaModulus
    ok (.Err e)
  else algorithm.verify self.key signature message

/-- The `verify::PKCS1_SHA256` static, `verification(PKCS1_SHA256_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PKCS1_SHA256 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha256 key signature message

/-- The `verify::PSS_SHA256` static, `verification(PSS_SHA256_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PSS_SHA256 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message :=
    high.rsa.VerifyingKey.verify_pss_sha256 key (some .Hash) signature message

/-- The `verify::PKCS1_SHA384` static, `verification(PKCS1_SHA384_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PKCS1_SHA384 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha384 key signature message

/-- The `verify::PSS_SHA384` static, `verification(PSS_SHA384_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PSS_SHA384 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message :=
    high.rsa.VerifyingKey.verify_pss_sha384 key (some .Hash) signature message

/-- The `verify::PKCS1_SHA512` static, `verification(PKCS1_SHA512_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PKCS1_SHA512 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha512 key signature message

/-- The `verify::PSS_SHA512` static, `verification(PSS_SHA512_SCHEME, MIN_BITS)`. -/
def high.signature.rsa.verify.PSS_SHA512 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message :=
    high.rsa.VerifyingKey.verify_pss_sha512 key (some .Hash) signature message

/-- The `verify::PSS_SHA256_ANY_SALT` static. -/
def high.signature.rsa.verify.PSS_SHA256_ANY_SALT : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pss_sha256 key none signature message

/-- The `verify::PSS_SHA384_ANY_SALT` static. -/
def high.signature.rsa.verify.PSS_SHA384_ANY_SALT : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pss_sha384 key none signature message

/-- The `verify::PSS_SHA512_ANY_SALT` static. -/
def high.signature.rsa.verify.PSS_SHA512_ANY_SALT : high.signature.rsa.VerificationAlgorithm where
  min_bits := 2048#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pss_sha512 key none signature message

/-- `sha1_verification`. -/
def high.signature.rsa.sha1_verification (min_bits : Std.Usize) :
    high.signature.rsa.VerificationAlgorithm where
  min_bits := min_bits
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha1 key signature message

/-- The `verify::legacy::PKCS1_SHA1` static. -/
def high.signature.rsa.verify.legacy.PKCS1_SHA1 : high.signature.rsa.VerificationAlgorithm :=
  high.signature.rsa.sha1_verification 2048#usize

/-- The `verify::legacy::PKCS1_1024_SHA1` static. -/
def high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 : high.signature.rsa.VerificationAlgorithm :=
  high.signature.rsa.sha1_verification 1024#usize

/-- The `verify::legacy::PKCS1_1024_SHA256` static. -/
def high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 1024#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha256 key signature message

/-- The `verify::legacy::PKCS1_1024_SHA512` static. -/
def high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 1024#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha512 key signature message

/-- The `verify::legacy::PKCS1_3072_SHA384` static. -/
def high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 : high.signature.rsa.VerificationAlgorithm where
  min_bits := 3072#usize
  verify key signature message := high.rsa.VerifyingKey.verify_pkcs1_sha384 key signature message

/-- A computation that meets a post returns a value meeting it. -/
theorem spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) : ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- A bind that returns ran its first step to a value. -/
theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {y : β} (h : Std.bind m k = ok y) :
    ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k' =>
    have : WP.spec (Std.bind (vis e k') k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_vis, WP.spec_vis] at this; exact this.elim
  | div =>
    have : WP.spec (Std.bind div k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_div, WP.spec_div] at this; exact this.elim

/-- A public key `PublicKey::from_key` returns holds the key it was given,
which for a loaded `(N, E)` key has a modulus of 1017 to 8192 bits. -/
theorem from_key_ok {key : high.rsa.VerifyingKey} {N E : Nat} (hk : KeyLoaded key N E)
    {pk : high.signature.rsa.PublicKey}
    (hpk : high.signature.rsa.PublicKey.from_key key = ok (.Ok pk)) :
    KeyLoaded pk.key N E ∧ 1017 ≤ N.size ∧ N.size ≤ 8192 := by
  unfold high.signature.rsa.PublicKey.from_key at hpk
  -- BEGIN lazy DER
  simp only [ok.injEq, core.result.Result.Ok.injEq] at hpk
  -- END lazy DER
  -- mcu: obtain ⟨r, -, hpk⟩ := bind_eq_ok hpk
  -- mcu: rcases r with _ | _ <;> simp only [ok.injEq, core.result.Result.Ok.injEq, reduceCtorEq] at hpk
  subst hpk
  have hmin := hk.1.2.2.2.2.2.2.2.1
  have hmax := hk.1.2.2.2.2.2.2.2.2.1
  rw [hk.2.1] at hmin hmax
  exact ⟨hk, hmin, hmax⟩

/-- `pkcs1_components` returns the modulus and exponent of the PKCS#1
`RSAPublicKey` DER it decodes. -/
theorem pkcs1_components_ok {der n e : Slice U8} (h : high.rsa.pkcs1_components der = ok (.Ok (n, e))) :
    rind.der.pkcs1Components der.val = some (n.val, e.val) := by
  unfold high.rsa.pkcs1_components at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  have hs := rind.der.pkcs1_components_spec der
  rw [hy, WP.spec_ok] at hs
  rcases y with p | _ <;> simp only [componentsOfDer, ok.injEq, core.result.Result.Ok.injEq,
    reduceCtorEq] at h
  subst h
  exact hs

/-- `spki_components` returns the modulus and exponent of the RSA
`SubjectPublicKeyInfo` DER it decodes. -/
theorem spki_components_ok {der n e : Slice U8} (h : high.rsa.spki_components der = ok (.Ok (n, e))) :
    rind.der.spkiComponents der.val = some (n.val, e.val) := by
  unfold high.rsa.spki_components at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  have hs := rind.der.spki_components_spec der
  rw [hy, WP.spec_ok] at hs
  rcases y with p | _ <;> simp only [componentsOfDer, ok.injEq, core.result.Result.Ok.injEq,
    reduceCtorEq] at h
  subst h
  exact hs

/-- `PublicKey::from_pkcs1`: a key it returns is the `(N, E)` key of 1017 to 8192
bits whose modulus and exponent `der` holds as PKCS#1 DER, which
`pkcs1Components` decodes, and meets `KeyOk` with `E` in at most eight
bytes. -/
theorem rsa_signature_from_pkcs1_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ()) (der : Slice U8)
    (pk : high.signature.rsa.PublicKey) (hpk : high.signature.rsa.PublicKey.from_pkcs1 der = ok (.Ok pk)) :
    ∃ n e, rind.der.pkcs1Components der.val = some (n, e) ∧ KeyLoaded pk.key (beNat n) (beNat e) ∧
      1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) := by
  unfold high.signature.rsa.PublicKey.from_pkcs1 high.rsa.VerifyingKey.from_pkcs1_der at hpk
  obtain ⟨r, hr, hk⟩ := bind_eq_ok hpk
  obtain ⟨_, -, hr⟩ := bind_eq_ok hr
  obtain ⟨x, hx, hr⟩ := bind_eq_ok hr
  rcases x with ⟨n, e⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hr
    change high.rsa.VerifyingKey.from_unsigned n e = ok r at hr
    have hs := from_unsigned_spec h hheld n e
    rw [hr, WP.spec_ok] at hs
    cases r with
    | Ok key =>
      obtain ⟨hl, hmin, hmax⟩ := from_key_ok hs.1 hk
      exact ⟨_, _, pkcs1_components_ok hx, hl, hmin, hmax, hs.2⟩
    | Err _ => simp at hk
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr
    simp only [bind_tc_ok, ok.injEq] at hr
    subst hr
    simp at hk

/-- `PublicKey::from_spki`: a key it returns is the `(N, E)` key of 1017 to
8192 bits whose modulus and exponent `der` holds as RSA
`SubjectPublicKeyInfo` DER, which `spkiComponents` decodes, and meets `KeyOk`
with `E` in at most eight bytes. -/
theorem rsa_signature_from_spki_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ()) (der : Slice U8)
    (pk : high.signature.rsa.PublicKey) (hpk : high.signature.rsa.PublicKey.from_spki der = ok (.Ok pk)) :
    ∃ n e, rind.der.spkiComponents der.val = some (n, e) ∧ KeyLoaded pk.key (beNat n) (beNat e) ∧
      1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) := by
  unfold high.signature.rsa.PublicKey.from_spki high.rsa.VerifyingKey.from_spki_der at hpk
  obtain ⟨r, hr, hk⟩ := bind_eq_ok hpk
  obtain ⟨_, -, hr⟩ := bind_eq_ok hr
  obtain ⟨x, hx, hr⟩ := bind_eq_ok hr
  rcases x with ⟨n, e⟩ | err
  · change high.rsa.VerifyingKey.from_unsigned n e = ok r at hr
    have hs := from_unsigned_spec h hheld n e
    rw [hr, WP.spec_ok] at hs
    cases r with
    | Ok key =>
      obtain ⟨hl, hmin, hmax⟩ := from_key_ok hs.1 hk
      exact ⟨_, _, spki_components_ok hx, hl, hmin, hmax, hs.2⟩
    | Err _ => simp at hk
  · simp only [ok.injEq] at hr
    subst hr
    simp at hk

/-- What `PublicKey::from_pkcs1` or `PublicKey::from_spki` returns for `der`, whose
modulus and exponent `decode` reads: refused if it does not decode; otherwise
refused only when the exponent takes more than eight bytes or the numbers
fail `KeyOk`, and else the `(n, e)` key, of 1017 to 8192 bits, whose
numbers meet `KeyOk` with the exponent in at most eight bytes, as
`KeyLoad.lean`'s `ecLoadDer` states EC keys' loading. -/
def rsaLoadDer (decode : List U8 → Option (List U8 × List U8)) (der : List U8)
    (r : core.result.Result high.signature.rsa.PublicKey error.Error) : Prop :=
  match decode der with
  | none => ∃ e, r = .Err e
  | some (n, e) =>
    match r with
    | .Ok pk => KeyLoaded pk.key (beNat n) (beNat e) ∧ 1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧
        e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e)
    | .Err _ => ¬ (e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e))

/-- The loaders' common tail: `from_unsigned` of a decoded pair, then
`from_key`, which writes no encoding. -/
theorem load_from_components (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (decode : List U8 → Option (List U8 × List U8)) (der : List U8) (n e : Slice U8)
    (hd : decode der = some (n.val, e.val)) :
    (do
      let r ← high.rsa.VerifyingKey.from_unsigned n e
      match r with
      | .Ok key => high.signature.rsa.PublicKey.from_key key
      | .Err err => ok (.Err err)) ⦃ r => rsaLoadDer decode der r ⦄ := by
  step with from_unsigned_spec h hheld n e as ⟨r, hr⟩
  rcases r with key | err
  · obtain ⟨hk, hok⟩ := hr
    -- BEGIN lazy DER
    simp only [high.signature.rsa.PublicKey.from_key, WP.spec_ok, rsaLoadDer, hd]
    -- END lazy DER
    -- mcu: simp only [high.signature.rsa.PublicKey.from_key]
    -- mcu: apply WP.spec_bind (pkcs1_der_encodes h hk hok.2.2.2.2.2.2)
    -- mcu: rintro r ⟨b, rfl⟩
    -- mcu: simp only [WP.spec_ok, rsaLoadDer, hd]
    have hmin := hk.1.2.2.2.2.2.2.2.1
    have hmax := hk.1.2.2.2.2.2.2.2.2.1
    rw [hk.2.1] at hmin hmax
    exact ⟨hk, hmin, hmax, hok⟩
  · simp only [WP.spec_ok, rsaLoadDer, hd]
    exact hr

/-- `PublicKey::from_spki`, in full: refused unless `der` is RSA
`SubjectPublicKeyInfo` DER, which `spkiComponents` decodes, and otherwise
the `(N, E)` key it holds, refused only when that fails `KeyOk` or `E`
takes more than eight bytes. -/
theorem rsa_signature_from_spki_load_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r => rsaLoadDer rind.der.spkiComponents der.val r ⦄ := by
  unfold high.signature.rsa.PublicKey.from_spki high.rsa.VerifyingKey.from_spki_der
  step with new_public_spec h
  unfold high.rsa.spki_components
  step with rind.der.spki_components_spec der as ⟨x, hx⟩
  rcases x with ⟨n, e⟩ | err
  · simp only [componentsOfDer]
    exact load_from_components h hheld _ _ n e hx
  · simp only [componentsOfDer, bind_ok, WP.spec_ok, rsaLoadDer, hx]
    exact ⟨_, rfl⟩

/-- `PublicKey::from_pkcs1`, in full: refused unless `der` is PKCS#1 `RSAPublicKey`
DER, which `pkcs1Components` decodes, and otherwise the `(N, E)` key it
holds, refused only when that fails `KeyOk` or `E` takes more than eight
bytes. -/
theorem rsa_signature_from_pkcs1_load_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r => rsaLoadDer rind.der.pkcs1Components der.val r ⦄ := by
  unfold high.signature.rsa.PublicKey.from_pkcs1 high.rsa.VerifyingKey.from_pkcs1_der
  step with new_public_spec h
  unfold high.rsa.pkcs1_components
  step with rind.der.pkcs1_components_spec der as ⟨x, hx⟩
  rcases x with ⟨n, e⟩ | err
  · simp only [componentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact load_from_components h hheld _ _ n e hx
  · simp only [componentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok,
      WP.spec_ok, rsaLoadDer, hx]
    exact ⟨_, rfl⟩

theorem rsa_signature_from_components_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (n e : Slice U8) :
    PanicFree (high.signature.rsa.PublicKey.from_components n e) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.signature.rsa.PublicKey.from_components
  step with from_components_spec h held n e as ⟨r, hr⟩
  -- BEGIN lazy DER
  cases r <;> simp [high.signature.rsa.PublicKey.from_key]
  -- END lazy DER
  -- mcu: rcases r with key | err
  -- mcu: · simp only [high.signature.rsa.PublicKey.from_key]
  -- mcu:   apply WP.spec_bind (pkcs1_der_encodes h hr.1 hr.2.2.2.2.2.2.2)
  -- mcu:   rintro r ⟨b, rfl⟩
  -- mcu:   simp [WP.spec_ok]
  -- mcu: · simp [WP.spec_ok]

/-- `PublicKey::from_components(&PublicKeyComponents { n, e })`: a key it
returns has the modulus and exponent `n` and `e` encode, of 1017 to 8192
bits, which meet `KeyOk` with `e` at most eight bytes. -/
theorem rsa_signature_from_components_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (n e : Slice U8) (pk : high.signature.rsa.PublicKey)
    (hpk : high.signature.rsa.PublicKey.from_components n e = ok (.Ok pk)) :
    KeyLoaded pk.key (beNat n.val) (beNat e.val) ∧ 1017 ≤ (beNat n.val).size ∧ (beNat n.val).size ≤ 8192 ∧
      e.length ≤ 8 ∧ KeyOk (beNat n.val) (beNat e.val) := by
  unfold high.signature.rsa.PublicKey.from_components at hpk
  obtain ⟨r, hr, hk⟩ := bind_eq_ok hpk
  have hs := from_components_spec h hheld n e
  rw [hr, WP.spec_ok] at hs
  cases r with
  | Ok key =>
    obtain ⟨hl, hmin, hmax⟩ := from_key_ok hs.1 hk
    exact ⟨hl, hmin, hmax, hs.2⟩
  | Err _ => simp at hk

/-- `PublicKey::verify` with a loaded `(N, E)` key refuses it if its modulus
is under the algorithm's floor, and otherwise runs the algorithm's
`verify`. -/
theorem public_key_verify_spec (pk : high.signature.rsa.PublicKey)
    (algorithm : high.signature.rsa.VerificationAlgorithm) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) {P : core.result.Result Unit error.Error → Prop}
    (hv : algorithm.min_bits.val ≤ N.size → algorithm.verify pk.key signature message ⦃ P ⦄) :
    high.signature.rsa.PublicKey.verify pk algorithm message signature ⦃ r =>
      if N.size < algorithm.min_bits.val then r = .Err (.KeyRejected .RsaModulus) else P r ⦄ := by
  obtain ⟨hinv, hN, -, -⟩ := hk
  have hbits : pk.key.bits.val = N.size := by rw [← hN]; exact hinv.2.2.2.2.2.2.2.2.2.2
  unfold high.signature.rsa.PublicKey.verify high.rsa.VerifyingKey.modulus_len_bits
    mid.rsa_pub.RsaPublicKey.modulus_len_bits
  simp only [bind_ok]
  split
  · rename_i hlt
    have hlt' : N.size < algorithm.min_bits.val := by rw [← hbits]; exact hlt
    simp [error.Error.Insts.CoreConvertFromKeyFormatError.from, hlt']
  · rename_i hge
    have hge' : ¬ N.size < algorithm.min_bits.val := by rw [← hbits]; exact hge
    apply WP.spec_mono (hv (by omega))
    intro r hr
    simpa [hge'] using hr

/-- `PublicKey::verify(&verify::PKCS1_SHA256, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-256, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PKCS1_SHA256]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA256, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-256, MGF1 with SHA-256, and a 32-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA256]
  rw [← hN, ← hE]
  have := verify_pss_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

/-- `PublicKey::verify(&verify::PSS_SHA256_ANY_SALT, ..)` with a loaded `(N,
E)` key: as `rsa_pss_sha256_verify_spec`, for a salt of any length. -/
theorem rsa_pss_sha256_any_salt_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA256_ANY_SALT]
  rw [← hN, ← hE]
  exact verify_pss_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA384_ANY_SALT, ..)` with a loaded `(N,
E)` key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PSS-VERIFY with SHA-384, MGF1 with SHA-384, and a salt of any length. -/
theorem rsa_pss_sha384_any_salt_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha384Bytes 48 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA384_ANY_SALT]
  rw [← hN, ← hE]
  exact verify_pss_sha384_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- As `rsa_pss_sha384_any_salt_verify_spec`, with SHA-512. -/
theorem rsa_pss_sha512_any_salt_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha512Bytes 64 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA512_ANY_SALT]
  rw [← hN, ← hE]
  exact verify_pss_sha512_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&sha1_verification(min_bits), ..)` with a loaded `(N,
E)` key: refused if the modulus is under `min_bits`, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-1. `verify::legacy::PKCS1_SHA1` and
`PKCS1_1024_SHA1` are it at 2048 and 1024 bits. -/
theorem rsa_pkcs1_sha1_verify_spec (h : Runs) (hb : Sha1Blocks) (min_bits : Std.Usize)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk (high.signature.rsa.sha1_verification min_bits) message signature ⦃ r =>
      if N.size < min_bits.val then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha1.hash digestInfoSha1 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.sha1_verification]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha1_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_1024_SHA256, ..)`: as
`rsa_pkcs1_sha256_verify_spec`, with a floor of 1024 bits. -/
theorem rsa_pkcs1_1024_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message signature ⦃ r =>
      if N.size < 1024 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.legacy.PKCS1_1024_SHA256]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_1024_SHA512, ..)` with a loaded
`(N, E)` key: refused if the modulus is under 1024 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-512. -/
theorem rsa_pkcs1_1024_sha512_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 message signature ⦃ r =>
      if N.size < 1024 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha512Bytes digestInfoSha512 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.legacy.PKCS1_1024_SHA512]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha512_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_3072_SHA384, ..)` with a loaded
`(N, E)` key: refused if the modulus is under 3072 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-384. -/
theorem rsa_pkcs1_3072_sha384_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 message signature ⦃ r =>
      if N.size < 3072 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha384Bytes digestInfoSha384 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.legacy.PKCS1_3072_SHA384]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha384_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PKCS1_SHA384, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-384, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha384_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha384Bytes digestInfoSha384 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PKCS1_SHA384]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha384_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA384, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-384, MGF1 with SHA-384, and a 48-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha384_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha384Bytes 48 (bv message.val) (bv signature.val) (some 48)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA384]
  rw [← hN, ← hE]
  have := verify_pss_sha384_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

/-- `PublicKey::verify(&verify::PKCS1_SHA512, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-512, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha512_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha512Bytes digestInfoSha512 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PKCS1_SHA512]
  rw [← hN, ← hE]
  exact verify_pkcs1_sha512_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA512, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-512, MGF1 with SHA-512, and a 64-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha512_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha512Bytes 64 (bv message.val) (bv signature.val) (some 64)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  dsimp only [high.signature.rsa.verify.PSS_SHA512]
  rw [← hN, ← hE]
  have := verify_pss_sha512_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

-- BEGIN x86_64
/-- A 2048-bit modulus fills 32 words. Its Montgomery products run
s2n-bignum's Karatsuba routines on a CPU with BMI2 and ADX and `bn_mul4x_mont`
and `bn_sqr8x_mont` on one without, so they never reach `bn_mulx4x_mont`, for
which alone `mont_products` takes `LinuxBuild`. -/
theorem rsa2048_mont_products (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (N : Nat) (hN : N.size = 2048) :
    MontProducts ((N.size + 63) / 64) := by
  rw [hN]
  cases o with
  | none => exact mont_products none hcheck (by simp)
  | some t => exact karatsuba_products (some t) hcheck rfl (Or.inr rfl)

/-- RSA-2048 verification with `verify::PKCS1_SHA256`:
`rsa_pkcs1_sha256_verify_spec` with its products proven, on every CPU. -/
theorem rsa2048_pkcs1_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size = 2048)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val) ⦄ := by
  obtain ⟨-, -, ⟨o, ho⟩, -⟩ := id h
  apply WP.spec_mono (rsa_pkcs1_sha256_verify_spec h hb pk N E hk (rsa2048_mont_products o ho N hN) hifma
    message signature hm)
  intro r hr
  rwa [ite_eq_right (by omega)] at hr

/-- RSA-2048 verification with `verify::PSS_SHA256`:
`rsa_pss_sha256_verify_spec` with its products proven, on every CPU. -/
theorem rsa2048_pss_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size = 2048)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32) ⦄ := by
  obtain ⟨-, -, ⟨o, ho⟩, -⟩ := id h
  apply WP.spec_mono (rsa_pss_sha256_verify_spec h hb pk N E hk (rsa2048_mont_products o ho N hN) hifma
    message signature hm)
  intro r hr
  rwa [ite_eq_right (by omega)] at hr
-- END x86_64

-- BEGIN rsa_vg
/-! ## Key pairs -/

/-- `SigningAlgorithm`: its `sign` with its `scheme.salt()` passed, as `(key,
output, message)`. -/
structure high.signature.rsa.SigningAlgorithm where
  sign : high.rsa.SigningKey → Slice Std.U8 → Slice Std.U8 →
    Result (core.result.Result (Slice Std.U8) error.Error × Slice Std.U8)

/-- `KeyPair::sign`. -/
def high.signature.rsa.KeyPair.sign (self : high.signature.rsa.KeyPair)
    (algorithm : high.signature.rsa.SigningAlgorithm) (message : Slice Std.U8) :
    Result (core.result.Result high.signature.rsa.Signature error.Error) :=
  high.signature.Buffer.write 1024#usize fun output => do
    let k ← high.rsa.SigningKey.modulus_len_bytes self.key
    let o ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) output { «end» := k }
    match o.1 with
    | none => ok (.Err .WrongLength, o.2 none)
    | some out =>
      let r ← algorithm.sign self.key out message
      ok (r.1, o.2 (some r.2))

/-- PKCS#1 v1.5 signing ignores the scheme's salt. -/
def RsaHash.pkcs1Algorithm (a : RsaHash) : high.signature.rsa.SigningAlgorithm := ⟨a.pkcs1⟩

/-- PSS signing uses a salt as long as the selected hash output. -/
def RsaHash.pssAlgorithm (a : RsaHash) : high.signature.rsa.SigningAlgorithm :=
  ⟨fun key => a.pss key .Hash⟩

namespace high.signature.rsa.sign

def PKCS1_SHA256 := RsaHash.pkcs1Algorithm .sha256
def PKCS1_SHA384 := RsaHash.pkcs1Algorithm .sha384
def PKCS1_SHA512 := RsaHash.pkcs1Algorithm .sha512
def PSS_SHA256 := RsaHash.pssAlgorithm .sha256
def PSS_SHA384 := RsaHash.pssAlgorithm .sha384
def PSS_SHA512 := RsaHash.pssAlgorithm .sha512

end high.signature.rsa.sign

/-- `KeyPair::sign` runs the algorithm's `sign` on the first `k` bytes of its
buffer, `k` the modulus's length, and returns what that wrote. -/
theorem key_pair_sign_of (h : Runs) (kp : high.signature.rsa.KeyPair) (hinv : PubKeyInv kp.key.public)
    (algorithm : high.signature.rsa.SigningAlgorithm) (message : Slice U8)
    (P : core.result.Result (Slice U8) error.Error → Prop)
    (hs : ∀ out : Slice U8, out.length = octetLen (keyN kp.key) →
      algorithm.sign kp.key out message ⦃ r sig' =>
        P r ∧ ∀ s, r = .Ok s → sig'.length = out.length ∧ sig'.val.take s.length = s.val ⦄) :
    high.signature.rsa.KeyPair.sign kp algorithm message ⦃ r =>
      (∀ sig, r = .Ok sig → ∃ s, P (.Ok s) ∧
        high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b => b.val = s.val ⦄) ∧
      ∀ e, r = .Err e → P (.Err e) ⦄ := by
  unfold high.signature.rsa.KeyPair.sign high.signature.Buffer.write high.signature.Buffer.new
  simp only [lift, bind_ok, Array.to_slice_mut]
  step with signing_modulus_len_bytes_spec h kp.key hinv as ⟨k, hk⟩
  obtain ⟨-, -, -, -, -, -, -, -, hs2, -⟩ := hinv
  have hk1024 : k.val ≤ 1024 := by rw [hk, octetLen]; unfold keyN; omega
  have hzl : (Array.repeat 1024#usize 0#u8).to_slice.length = 1024 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1024#usize 0#u8).property
  have hle : k ≤ (Array.repeat 1024#usize 0#u8).to_slice.length := by rw [hzl]; exact hk1024
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle,
    ↓reduceIte, bind_ok]
  set Z := (Array.repeat 1024#usize 0#u8).to_slice with hZ
  have hZL : Z.val.length = 1024 := hzl
  simp only [Std.bind_assoc]
  have hXl : (List.slice 0 k.val Z.val).length = k.val := by
    rw [List.slice_zero_j, List.length_take]; omega
  apply WP.spec_bind (hs (Slice.from (List.slice 0 k.val Z.val) (by scalar_tac)) (by
    simp only [Slice.length, Slice.from_val]; rw [hXl, hk]))
  rintro ⟨r, sig'⟩ ⟨hP, hok⟩
  rcases r with sv | e
  · obtain ⟨hl, ht⟩ := hok sv rfl
    have hl' : sig'.val.length = k.val := by
      have : sig'.length = _ := hl; show sig'.length = k.val; rw [this]
      simp only [Slice.length, Slice.from_val]; exact hXl
    simp only [bind_ok, WP.spec_ok]
    refine ⟨fun sig hsig => ⟨sv, hP, ?_⟩, fun e h => nomatch h⟩
    cases hsig
    unfold high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref
    have hsvl : sv.val.length ≤ k.val := by
      have := congrArg List.length ht; rw [List.length_take] at this; omega
    apply WP.spec_mono (buffer_as_ref_spec _ (by show sv.length ≤ 1024; have : sv.length = sv.val.length := rfl; omega))
    intro b hb
    rw [hb]
    have hd : sig'.length = k.val := hl'
    simp only [hd, ↓reduceDIte]
    rw [Array.from_slice_val _ _ (by simp only [Slice.from_val]; rw [List.length_setSlice!, hZL]; rfl),
      Slice.from_val]
    have h1 := take_setSlice! Z.val sig'.val 0 (by omega)
    simp only [Nat.zero_add, List.take_zero, List.nil_append] at h1
    have : sv.len.val = sv.val.length := rfl
    rw [this, ← Nat.min_eq_left hsvl, ← hl', ← List.take_take, h1]
    exact ht
  · simp only [bind_ok, WP.spec_ok]
    refine ⟨fun sig h => (nomatch h), fun e' h => ?_⟩
    cases h
    exact hP

/-- A key pair holding the two-prime RSA private key `(n, e, d, p, q, dP, dQ,
qInv)`, which meets RFC 8017's relations but for the primes' primality, with
the values `RsaPrivateKey::new` computes from it, working at the wider
prime's width, its own public key and a modulus of at least 2047 bits
as required by `PrivKeyOk.nMin`. -/
def RsaKeyPairOf (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat) : Prop :=
  PrivKeyInv kp.key ∧ kp.public.key = kp.key.public ∧ KeyLoaded kp.public.key N E ∧
    wordsNat (lowWords kp.key.d kp.key.d.used) = D ∧
    wordsNat (lowWords kp.key.p kp.key.p.used) = P ∧
    wordsNat (lowWords kp.key.q kp.key.p.used) = Q ∧
    wordsNat (lowWords kp.key.dp kp.key.dp.used) = DP ∧
    wordsNat (lowWords kp.key.dq kp.key.dq.used) = DQ ∧
    wordsNat (lowWords kp.key.iqmp kp.key.p.used) = QINV ∧
    kp.key.p.used.val = keyWords P Q ∧
    CrtRelations N P Q D DP DQ QINV E ∧ 2047 ≤ N.size

/-- PKCS#1 v1.5 signing and the exact CRT fault condition, for any key the
loader accepts, whose factors it does not test for primality. -/
def Pkcs1Signed (a : RsaHash) (N E P Q DP DQ QINV : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  (∀ sig, r = .Ok sig → (∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val)
      (octetLen N) = some EM ∧ rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N = os2ip EM) ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
    rsassaPkcs1v15Sign N P Q DP DQ QINV a.hash a.info (bv message.val) = some (bv b.val) ⦄) ∧
  ∀ e, r = .Err e → e = .Fault ∧ ∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val)
    (octetLen N) = some EM ∧ rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N ≠ os2ip EM

/-- The signature API implements RSASSA-PKCS1-v1_5 with each SHA-2 signing static. -/
theorem rsa_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨hinv, hpub, hkl, hD, hP, hQ, hDP, hDQ, hQI, hpw, hrel, hmin⟩ := hkp
  obtain ⟨-, hN, hE, hused⟩ := hkl
  rw [hpub] at hN hE hused
  have hkN : keyN kp.key = N := hN
  have hkey : ∀ c, keyRsasp1 kp.key c = rsasp1Crt P Q DP DQ QINV c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  have hs := key_pair_sign_of h kp hinv.1 a.pkcs1Algorithm message
    (fun r => ∃ EM : List U8, emsaPkcs1v15Encode a.hash a.info (bv message.val)
      (octetLen (keyN kp.key)) = some (bv EM) ∧ SignedAs kp.key EM r)
    (fun out hout => by
-- BEGIN x86_64
      apply WP.spec_mono (sign_pkcs1_sha2_spec h a hb adx hadx hifma kp.key hinv (by rw [hused]; exact hPn)
        (by rw [hpw]; exact hcrt) out message hm (by omega))
-- END x86_64
-- aarch64:       apply WP.spec_mono (sign_pkcs1_sha2_spec h a hb kp.key hinv hcrt out message hm (by omega))
      rintro ⟨r, sig'⟩ hr
      obtain ⟨EM, hEM, hSA, hok⟩ := hr
      exact ⟨⟨EM, hEM, hSA⟩, hok⟩)
  apply WP.spec_mono hs
  rintro r ⟨hok, herr⟩
  refine ⟨fun sig hsig => ?_, fun e he => ?_⟩
  · obtain ⟨s, ⟨EM, hEM, hSA⟩, has⟩ := hok sig hsig
    simp only [SignedAs] at hSA
    obtain ⟨hSA, hchk⟩ := hSA
    refine ⟨⟨bv EM, by rw [← hkN]; exact hEM, ?_⟩, ?_⟩
    · rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hchk
    apply WP.spec_mono has
    intro b hb
    unfold rsassaPkcs1v15Sign
    rw [← hkN, hEM, Option.bind_some, os2ip_bv, ← hkey, hb]
    exact hSA
  · obtain ⟨EM, hEM, hSA⟩ := herr e he
    simp only [SignedAs] at hSA
    obtain ⟨rfl, hne⟩ := hSA
    refine ⟨rfl, bv EM, by rw [← hkN]; exact hEM, ?_⟩
    rw [os2ip_bv, ← hkey, ← hkN, ← hE]
    exact hne

/-- PSS signing with a digest-length salt, including RNG and CRT errors, for
any key the loader accepts, whose factors it does not test for primality. -/
def PssSigned (a : RsaHash) (N E P Q DP DQ QINV : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  (∀ sig, r = .Ok sig → ∃ salt : List U8, salt.length = a.len.val ∧
    (∃ EM, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) (N.size - 1) = some EM ∧
      rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N = os2ip EM) ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
      rsassaPssSign N P Q DP DQ QINV a.hash a.len.val (bv message.val) (bv salt) = some (bv b.val) ⦄) ∧
  ∀ e, r = .Err e → e = .RngFailed ∨ e = .Fault ∧ ∃ salt : List U8, salt.length = a.len.val ∧
    ∃ EM, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) (N.size - 1) = some EM ∧
      rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N ≠ os2ip EM

/-- The signature API implements RSASSA-PSS with each SHA-2 signing static. -/
theorem rsa_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨hinv, hpub, hkl, hD, hP, hQ, hDP, hDQ, hQI, hpw, hrel, hmin⟩ := hkp
  have hlen : a.len.val ≤ 64 := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := hb
    exact hs.out.2.1
  obtain ⟨-, hN, hE, hused⟩ := hkl
  rw [hpub] at hN hE hused
  have hkN : keyN kp.key = N := hN
  have hkey : ∀ c, keyRsasp1 kp.key c = rsasp1Crt P Q DP DQ QINV c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  have hsalt : pssSaltLen (((keyN kp.key).size - 1 + 7) / 8) a.len.val .Hash = a.len.val := rfl
  have hs := key_pair_sign_of h kp hinv.1 a.pssAlgorithm message
    (fun r => (∃ e, r = .Err e ∧ e = .RngFailed) ∨ ∃ salt : List U8, salt.length = a.len.val ∧
      ∃ EM : List U8, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) ((keyN kp.key).size - 1) =
        some (bv EM) ∧ SignedAs kp.key EM r)
    (fun out hout => by
-- BEGIN x86_64
      apply WP.spec_mono (sign_pss_sha2_spec h a hb hfill adx hadx hifma kp.key hinv (by rw [hused]; exact hPn)
        (by rw [hpw]; exact hcrt) .Hash out message hm (by omega) rfl)
-- END x86_64
-- aarch64:       apply WP.spec_mono (sign_pss_sha2_spec h a hb hfill kp.key hinv hcrt .Hash out message hm (by omega) rfl)
      rintro ⟨r, sig'⟩ hr
      rw [hsalt] at hr
      rcases hr with ⟨e, he, hrng | ⟨-, hlt⟩⟩ | ⟨salt, hsl, EM, hEM, hSA, hok⟩
      · exact ⟨Or.inl ⟨e, he, hrng⟩, fun s h => by rw [he] at h; exact (nomatch h)⟩
      · exfalso; rw [hkN] at hlt; omega
      · exact ⟨Or.inr ⟨salt, hsl, EM, hEM, hSA⟩, hok⟩)
  apply WP.spec_mono hs
  rintro r ⟨hok, herr⟩
  refine ⟨fun sig hsig => ?_, fun e he => ?_⟩
  · obtain ⟨s, hPs, has⟩ := hok sig hsig
    rcases hPs with ⟨e, he, -⟩ | ⟨salt, hsl, EM, hEM, hSA⟩
    · cases he
    simp only [SignedAs] at hSA
    obtain ⟨hSA, hchk⟩ := hSA
    refine ⟨salt, hsl, ⟨bv EM, by rw [← hkN]; exact hEM, ?_⟩, ?_⟩
    · rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hchk
    apply WP.spec_mono has
    intro b hb
    unfold rsassaPssSign
    rw [← hkN, hEM, Option.bind_some, os2ip_bv, ← hkey, hb]
    exact hSA
  · rcases herr e he with ⟨e', he', hrng⟩ | ⟨salt, hsl, EM, hEM, hSA⟩
    · cases he'; exact Or.inl hrng
    · simp only [SignedAs] at hSA
      obtain ⟨rfl, hne⟩ := hSA
      refine Or.inr ⟨rfl, salt, hsl, bv EM, by rw [← hkN]; exact hEM, ?_⟩
      rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hne

/-- HACL*'s name for the hash. -/
def RsaHash.haclAlg : RsaHash → hacl.HashAlg
  | .sha256 => .SHA2_256
  | .sha384 => .SHA2_384
  | .sha512 => .SHA2_512

/-- PKCS#1 v1.5 signing with a valid key: always a signature, never a fault,
and RSASP1 is `m^d mod n`, the first form RFC 8017 gives the private key. -/
def Pkcs1SignedValid (a : RsaHash) (N D : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  ∃ sig, r = .Ok sig ∧ high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
    ∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val) (octetLen N) = some EM ∧
      i2osp (os2ip EM ^ D % N) (octetLen N) = some (bv b.val) ⦄

/-- PSS signing with a valid key: HACL*'s `rsapss_sign` under `(n, e, d)`,
with a digest-length salt, unless the salt's draw fails. -/
def PssSignedValid (a : RsaHash) (N E D : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  r = .Err .RngFailed ∨ ∃ (sig : high.signature.rsa.Signature) (salt : List U8)
      (skey : hacl.RsapssSkey N.size), r = .Ok sig ∧ salt.length = a.len.val ∧
    skey.pkey.n = N ∧ skey.pkey.e = E ∧ skey.d = D ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
      hacl.rsapssSign (fun _ => a.hash) a.haclAlg N.size skey a.len.val (bv salt) message.length
        (bv message.val) = some (bv b.val) ⦄

/-- A loaded key pair's components meet RFC 8017's relations. -/
theorem RsaKeyPairOf.crt {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) : CrtRelations N P Q D DP DQ QINV E :=
  hkp.2.2.2.2.2.2.2.2.2.2.1

/-- For prime factors the loader's CRT relations make PKCS#1 v1.5 signing
RSASP1 with `d`, and rule its fault out. -/
theorem RsaKeyPairOf.pkcs1_valid {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hP : P.Prime) (hQ : Q.Prime) {a : RsaHash}
    {message : Slice U8} {x : Result (core.result.Result high.signature.rsa.Signature error.Error)}
    (h : x ⦃ r => Pkcs1Signed a N E P Q DP DQ QINV message r ⦄) :
    x ⦃ r => Pkcs1SignedValid a N D message r ⦄ := by
  have hrel := hkp.crt
  have hN : 0 < N := by have := hrel.odd hP hQ; omega
  apply WP.spec_mono h
  rintro (sig | e) ⟨hok, herr⟩
  · obtain ⟨⟨EM, hEM, -⟩, hs⟩ := hok sig rfl
    refine ⟨sig, rfl, WP.spec_mono hs fun b hb => ⟨EM, hEM, ?_⟩⟩
    rwa [rsassaPkcs1v15Sign, hEM, Option.bind_some, hrel.rsasp1Crt_eq hP hQ] at hb
  · obtain ⟨-, EM, hEM, hne⟩ := herr e rfl
    exact absurd (hrel.rsasp1Crt_pow hP hQ (emsaPkcs1v15Encode_lt _ _ _ N hN EM hEM)) hne

/-- For prime factors the loader's CRT relations make PSS signing HACL*'s,
and rule its fault out. -/
theorem RsaKeyPairOf.pss_valid {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hP : P.Prime) (hQ : Q.Prime) {a : RsaHash}
    (ha : a.PssSpec) {message : Slice U8} (hm : message.length ≤ maxInput)
    {x : Result (core.result.Result high.signature.rsa.Signature error.Error)}
    (h : x ⦃ r => PssSigned a N E P Q DP DQ QINV message r ⦄) :
    x ⦃ r => PssSignedValid a N E D message r ⦄ := by
  have hrel := hkp.crt
  have hN : 0 < N := by have := hrel.odd hP hQ; omega
  have hH : ∀ m, (a.hash m).length = a.len.val := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := ha
    exact hs.out.2.2.2.2
  have hlen : hacl.hashLength a.haclAlg = a.len.val := by cases a <;> rfl
  apply WP.spec_mono h
  rintro (sig | e) ⟨hok, herr⟩
  · obtain ⟨salt, hsalt, -, hs⟩ := hok sig rfl
    obtain ⟨skey, hn, he, hd⟩ := hrel.hacl_skey hP hQ
    refine .inr ⟨sig, salt, skey, rfl, hsalt, hn, he, hd, WP.spec_mono hs fun b hb => ?_⟩
    have hsign := hacl_rsapssSign (fun _ => a.hash) a.haclAlg (by cases a <;> rfl)
      (fun m => by rw [hlen]; exact hH m) N.size skey P Q DP DQ QINV (by rw [hn, he, hd]; exact hrel)
      hP hQ a.len.val (bv salt) (by rw [bv_length, hsalt]) (bv message.val)
    have hbound : message.val.length ≤ 2 ^ 61 - 1 := hm.trans (by unfold maxInput; scalar_tac)
    rw [bv_length, hn, hlen, if_pos] at hsign
    · exact hsign.trans hb
    · cases a <;>
        simp [RsaHash.len, RsaHash.haclAlg, hacl.maxSizeT, hacl.lessThanMaxInputLength,
          hacl.maxInputLength] <;> omega
  · rcases herr e rfl with rfl | ⟨-, salt, hsalt, EM, hEM, hne⟩
    · exact .inl rfl
    · have hlt := (emsaPssEncode_lt a.hash _ (by cases a <;> decide) hH _ _ _ _ hEM).2
      exact absurd (hrel.rsasp1Crt_pow hP hQ (hlt.trans_le (two_pow_size_le _ hN))) hne

/-- A 2048-bit modulus fills 32 words, and primes of at most 1024 bits whose
product it is fill 16: each has exactly 1024 bits. -/
theorem rsa2048_widths (N P Q : Nat) (hn : N = P * Q) (hN : N.size = 2048) (hP : P.size ≤ 1024)
    (hQ : Q.size ≤ 1024) : (N.size + 63) / 64 = 32 ∧ keyWords P Q = 16 := by
  have hlt : N < 2 ^ (P.size + Q.size) := by
    rw [hn, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self P) (Nat.lt_size_self Q)
  have := (Nat.size_le).mpr hlt
  unfold keyWords
  omega

/-- RSA signing with `sign::PKCS1_SHA256`. -/
theorem rsa_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

/-- RSA signing with `sign::PKCS1_SHA384`. -/
theorem rsa_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ :=
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

/-- RSA signing with `sign::PKCS1_SHA512`. -/
theorem rsa_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ :=
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

-- BEGIN x86_64
/-- For a full-width RSA-4096 key both 32-word primes use Karatsuba,
and the Linux 64-word products suffice for the public check. -/
theorem rsa4096_products (hl : LinuxBuild) (t : low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048) :
    MontProducts ((N.size + 63) / 64) ∧ (kp.key.ifma.w = 0#usize → CrtProducts (some t) (keyWords P Q)) := by
  obtain ⟨hinv, hpub, ⟨-, -, -, hused⟩, -, -, -, -, -, -, hpw, ⟨hn, -⟩, -⟩ := hkp
  have hlt : N < 2 ^ (P.size + Q.size) := by
    rw [hn, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self P) (Nat.lt_size_self Q)
  have := Nat.size_le.mpr hlt
  have hw : keyWords P Q = 32 := by unfold keyWords; omega
  rw [hpub, hN] at hused
  refine ⟨mont_products _ hadx (fun _ => hl), fun _ =>
    karatsuba_crt t hadx (Or.inr hw)⟩

/-- RSA-2048 PKCS#1 v1.5 signing for all three hashes, discharging the products and CRT. -/
theorem rsa2048_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, h16⟩ := rsa2048_widths N P Q hkp.crt.1 hN hP hQ
  exact rsa_pkcs1_sign_spec h a hb (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    (by rw [h32]; exact karatsuba_products (some t) hadx rfl (Or.inr rfl))
    (fun _ => karatsuba_crt t hadx (Or.inl h16)) message hm

/-- RSA-2048 signing with `sign::PKCS1_SHA256`. -/
theorem rsa2048_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PKCS1_SHA384`. -/
theorem rsa2048_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PKCS1_SHA512`. -/
theorem rsa2048_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 PKCS#1 v1.5 signing for all three hashes, discharging the products and CRT. -/
theorem rsa4096_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, hc⟩ := rsa4096_products hlinux t hadx hkp hN hP hQ
  exact rsa_pkcs1_sign_spec h a hb (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    h32 hc message hm

/-- RSA-4096 signing with `sign::PKCS1_SHA256`. -/
theorem rsa4096_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PKCS1_SHA384`. -/
theorem rsa4096_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PKCS1_SHA512`. -/
theorem rsa4096_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ :=
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)
-- END x86_64

/-- RSA signing with `sign::PSS_SHA256`. -/
theorem rsa_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

/-- RSA signing with `sign::PSS_SHA384`. -/
theorem rsa_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ :=
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

/-- RSA signing with `sign::PSS_SHA512`. -/
theorem rsa_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ :=
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

-- END rsa_vg
-- BEGIN x86_64
/-- RSA-2048 PSS signing for all three hashes, discharging the products and CRT. -/
theorem rsa2048_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, h16⟩ := rsa2048_widths N P Q hkp.crt.1 hN hP hQ
  exact rsa_pss_sign_spec h a hb hfill (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    (by rw [h32]; exact karatsuba_products (some t) hadx rfl (Or.inr rfl))
    (fun _ => karatsuba_crt t hadx (Or.inl h16)) message hm

/-- RSA-2048 signing with `sign::PSS_SHA256`. -/
theorem rsa2048_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa2048_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PSS_SHA384`. -/
theorem rsa2048_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa2048_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PSS_SHA512`. -/
theorem rsa2048_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa2048_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 PSS signing for all three hashes, discharging the products and CRT. -/
theorem rsa4096_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, hc⟩ := rsa4096_products hlinux t hadx hkp hN hP hQ
  exact rsa_pss_sign_spec h a hb hfill (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    h32 hc message hm

/-- RSA-4096 signing with `sign::PSS_SHA256`. -/
theorem rsa4096_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa4096_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PSS_SHA384`. -/
theorem rsa4096_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa4096_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PSS_SHA512`. -/
theorem rsa4096_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ :=
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa4096_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

-- END x86_64

end rind.x86_64
