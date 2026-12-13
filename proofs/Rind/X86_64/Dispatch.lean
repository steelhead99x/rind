module
public import Rind.X86_64.P256Dispatch
public import Rind.X86_64.P384Dispatch
public import Rind.X86_64.P521Dispatch
public import Rind.X86_64.QuicDispatch
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The agreement API's dispatch and AES header protection, modelled by hand

`PrivateKey` reaches each curve's `Agree` impl, and the AES header-protection
statics their cipher's key setup, through function pointers, which Aeneas
cannot translate, so the translation starts below them and this file models
the Rust above them. `admin/prove` fails unless these quotes are still that Rust, so a
change to it is a change to this model:

```rust
pub struct Algorithm {
    id: AlgorithmId,
    // The only paths to the curve's code, so a binary links only the curves
    // whose algorithms it names.
    generate: fn(&'static Self) -> Result<PrivateKey, Error>,
    load: fn(&'static Self, Source<'_>) -> Result<PrivateKey, Error>,
    parse_public: fn(&'static Self, &[u8]) -> Result<PublicKey, Error>,
}

pub static X25519: Algorithm = Algorithm {
    id: AlgorithmId::X25519,
    generate: Keyed::<X25519Curve>::generate,
    load: Keyed::<X25519Curve>::load,
    parse_public: x25519_public_key,
};

pub static ECDH_P256: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP256,
    generate: Keyed::<curve::P256>::generate,
    load: Keyed::<curve::P256>::load,
    parse_public: p256_public_key,
};

pub static ECDH_P384: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP384,
    generate: Keyed::<curve::P384>::generate,
    load: Keyed::<curve::P384>::load,
    parse_public: p384_public_key,
};

pub static ECDH_P521: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP521,
    generate: Keyed::<curve::P521>::generate,
    load: Keyed::<curve::P521>::load,
    parse_public: p521_public_key,
};

pub struct PrivateKey {
    private: Private,
    public: PublicKey,
}

impl PrivateKey {
    /// Generates a private key for `algorithm` from the system random source.
    pub fn generate(algorithm: &'static Algorithm) -> Result<Self, Error> {
        (algorithm.generate)(algorithm)
    }

    /// Loads a private key for `algorithm` from its scalar: X25519's 32
    /// bytes, any value, or a NIST curve's big-endian scalar, exactly the
    /// curve's length and refused unless it is from 1 to n - 1.
    ///
    /// This suits a JWK's `d`; prefer [`Self::from_pkcs8`] for stored keys.
    pub fn from_scalar(algorithm: &'static Algorithm, scalar: &[u8]) -> Result<Self, Error> {
        (algorithm.load)(algorithm, Source::Scalar(scalar))
    }

    /// Loads a PKCS#8 private key for `algorithm`.
    ///
    /// X25519 takes RFC 8410's, v1 or v2, refused if a v2 public key does
    /// not match; a NIST curve takes v1 `ECPrivateKey` on its curve, as
    /// [`ecdsa::KeyPair::from_pkcs8`](crate::ecdsa::KeyPair::from_pkcs8)
    /// does.
    pub fn from_pkcs8(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        (algorithm.load)(algorithm, Source::Pkcs8(der))
    }

    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on `algorithm`'s curve, as
    /// [`ecdsa::KeyPair::from_sec1`](crate::ecdsa::KeyPair::from_sec1)
    /// does.
    ///
    /// X25519 has no SEC1 encoding, so it refuses every key.
    pub fn from_sec1(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        (algorithm.load)(algorithm, Source::Sec1(der))
    }

    /// Returns the public key to send to the peer.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Returns the key's algorithm.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.public.algorithm()
    }

    /// Agrees on a secret with the peer's encoded public key.
    ///
    /// The peer's key is parsed for this key's algorithm, and refused if it
    /// is malformed or off the curve, and so is X25519's all-zero output from
    /// a small-order point
    /// ([RFC7748 section 6.1](https://datatracker.ietf.org/doc/html/rfc7748#section-6.1)).
    /// A NIST curve's key is an uncompressed point, as TLS sends it;
    /// [`PublicKey::new`] decompresses a compressed or hybrid one.
    pub fn agree(&self, peer: &[u8]) -> Result<SharedSecret, Error> {
        Ok(SharedSecret(match &self.private {
            Private::X25519(key) => key.agree(peer),
            Private::P256(key) => key.agree(peer),
            Private::P384(key) => key.agree(peer),
            Private::P521(key) => key.agree(peer),
        }?))
    }

    /// Encodes the private key as PKCS#8: v1 for X25519, and for a NIST
    /// curve as [`ecdsa::KeyPair::to_pkcs8`](crate::ecdsa::KeyPair::to_pkcs8)
    /// does, with its public key.
    pub fn to_pkcs8(&self) -> Pkcs8 {
        let public = self.public.as_ref();
        Pkcs8(Buffer::encode(|output| match &self.private {
            Private::X25519(key) => key.to_pkcs8(public, output),
            Private::P256(key) => key.to_pkcs8(public, output),
            Private::P384(key) => key.to_pkcs8(public, output),
            Private::P521(key) => key.to_pkcs8(public, output),
        }))
    }

    /// Encodes the private key as the scalar [`Self::from_scalar`] loads.
    pub fn to_scalar(&self) -> Scalar {
        // Each curve converts its scalar's limbs to bytes.
        let _entry = low::Entry::new_secret();
        Scalar(Buffer::encode(|output| match &self.private {
            Private::X25519(key) => key.to_scalar(output),
            Private::P256(key) => key.to_scalar(output),
            Private::P384(key) => key.to_scalar(output),
            Private::P521(key) => key.to_scalar(output),
        }))
    }
}

struct Keyed<K: Agree> {
    key: K::Key,
    ops: low::ZeroableRef<Ops<K::Key>>,
}

struct Ops<K> {
    agree: fn(&K, &[u8]) -> Result<Secret, Error>,
    to_pkcs8: WritePkcs8<K>,
    to_scalar: Write<K>,
}

impl<K: Agree> Keyed<K> {
    // One `Entry` over making the key and encoding its public key, so the
    // call toggles DIT once, not once for each.
    fn generate(algorithm: &'static Algorithm) -> Result<PrivateKey, Error> {
        let _entry = low::Entry::new_secret();
        let key = K::random()?;
        let public = K::encode_public(&key, algorithm);
        Ok(Self::private_key(key, public))
    }

    fn load(algorithm: &'static Algorithm, source: Source<'_>) -> Result<PrivateKey, Error> {
        let _entry = low::Entry::new_secret();
        let (key, public) = K::load(algorithm, source)?;
        Ok(Self::private_key(key, public))
    }

    fn private_key(key: K::Key, public: PublicKey) -> PrivateKey {
        let keyed = Self {
            key,
            ops: low::ZeroableRef::new(
                const {
                    &Ops {
                        agree: K::agree,
                        to_pkcs8: K::encode_pkcs8,
                        to_scalar: K::encode_scalar,
                    }
                },
            ),
        };
        PrivateKey {
            private: K::wrap(keyed),
            public,
        }
    }

    fn agree(&self, peer: &[u8]) -> Result<Secret, Error> {
        (self.ops.get().agree)(&self.key, peer)
    }

    fn to_pkcs8<'a>(&self, public: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        (self.ops.get().to_pkcs8)(&self.key, public, output)
    }

    fn to_scalar<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        low::Entry::assert_secret_held();
        (self.ops.get().to_scalar)(&self.key, output)
    }
}

pub(crate) struct ZeroableRef<T: 'static>(Option<&'static T>);

impl<T> ZeroableRef<T> {
    pub(crate) const fn new(value: &'static T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'static T {
        self.0.expect("wiped only on drop")
    }
}

```

```rust
pub static AES_128: Algorithm = Algorithm {
    id: AlgorithmId::Aes128,
    new: |key| Ok(Key::Aes(Masker::new(Aes::new(&cipher::AES_128, key)?))),
};

pub static AES_256: Algorithm = Algorithm {
    id: AlgorithmId::Aes256,
    new: |key| Ok(Key::Aes(Masker::new(Aes::new(&cipher::AES_256, key)?))),
};

pub static AES_128: Algorithm = Algorithm { key_len: 16 };

pub static AES_256: Algorithm = Algorithm { key_len: 32 };

```

The model departs from the Rust in six ways, and adds no axiom:

- `&'static Algorithm` is which of the four statics it is, and its `generate`
  and `load` are `Algorithm.generate` and `Algorithm.load`, each a match on
  that static giving the function the static names: `Algorithm`'s fields are
  private to `high::agreement`, which builds no other. `admin/prove` checks
  that the quote holds every `= Algorithm {` there. `parse_public`, which only
  `PublicKey::new` and `from_spki` read, is left out: no theorem is about
  loading a peer's key, and `agree` takes the peer's bytes.
- P-256's `random` is `p256::PrivateKey::generate`, which
  `Rind.X86_64.P256Dispatch` models by its draws.
- `Ops<K::Key>` holds nothing, and `Keyed::agree` calls `K::agree` directly: `Ops`
  is private to `high::agreement`, whose only value of one is
  `Keyed::private_key`'s, of `K`'s own functions. `admin/prove` checks that
  the quote holds every mention of `Ops` there.
- `PrivateKey::algorithm`, `to_pkcs8`, and `to_scalar`, and `Keyed`'s, are
  left out: no theorem states what they return.
- `ZeroableRef<T>` is its `T`: only the drop that wipes it leaves it `None`.
- `?` is a `match`, since each error it passes on is already an `Error`.

Drops are not modelled, as everywhere in the translation. The second quote
holds the AES header-protection statics, whose `Masker` and `Algorithm`
`Rind.X86_64.QuicDispatch` models, and `cipher`'s AES statics, which they
name; `cipher::Algorithm` itself is translated.

As in the translation, `Keyed` and `Agree` take the curve marker `K` and its
associated key type as separate type parameters.
-/

/- The translation's P-521 comb table is one 27 by 288 literal, which Lean's
compiler leaves uncompiled, so P-521's `Agree` impl, and with it the dispatch
that names it, is noncomputable. Nothing here is run. -/
noncomputable section

namespace rind.x86_64

/-- `Keyed::<K>::private_key`, whose `ops` holds `K`'s own functions. -/
def high.agreement.Keyed.private_key {K Key : Type} (AgreeInst : high.agreement.Agree K Key) (key : Key)
    («public» : high.agreement.PublicKey) : Result high.agreement.PrivateKey := do
  let p ← AgreeInst.wrap { key, ops := () }
  ok { «private» := p, «public» }

/-- `Keyed::<K>::generate`. -/
def high.agreement.Keyed.generate {K Key : Type} (AgreeInst : high.agreement.Agree K Key)
    (algorithm : high.agreement.Algorithm) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) := do
  let r ← AgreeInst.random
  match r with
  | .Ok key =>
    let «public» ← AgreeInst.encode_public key algorithm
    let k ← high.agreement.Keyed.private_key AgreeInst key «public»
    ok (.Ok k)
  | .Err e => ok (.Err e)

/-- `Keyed::<K>::load`. -/
def high.agreement.Keyed.load {K Key : Type} (AgreeInst : high.agreement.Agree K Key)
    (algorithm : high.agreement.Algorithm) (source : high.agreement.Source) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) := do
  let r ← AgreeInst.load algorithm source
  match r with
  | .Ok (key, «public») =>
    let k ← high.agreement.Keyed.private_key AgreeInst key «public»
    ok (.Ok k)
  | .Err e => ok (.Err e)

/-- `Keyed::<K>::agree`, whose `ops.agree` is `K::agree`. -/
def high.agreement.Keyed.agree {K Key : Type} (AgreeInst : high.agreement.Agree K Key)
    (self : high.agreement.Keyed K Key) (peer : Slice Std.U8) :
    Result (core.result.Result high.agreement.Secret error.Error) :=
  AgreeInst.agree self.key peer

/-- P-256's `Agree` impl, with `random` the `p256::PrivateKey::generate` that
`Rind.X86_64.P256Dispatch` names. -/
def high.agreement.p256Agree : high.agreement.Agree high.curve.P256 mid.p256.PrivateKey :=
  { high.curve.P256.Insts.RindHighAgreementAgreePrivateKey with random := mid.p256.PrivateKey.generate }

/-- P-384's `Agree` impl, with `random` the `p384::PrivateKey::new_random` that
`Rind.X86_64.P384Dispatch` models. -/
def high.agreement.p384Agree : high.agreement.Agree high.curve.P384 mid.p384.PrivateKey :=
  { high.curve.P384.Insts.RindHighAgreementAgreePrivateKey with random := mid.p384.PrivateKey.generate }

/-- P-521's `Agree` impl, with `random` the `p521::PrivateKey::new_random` that
`Rind.X86_64.P521Dispatch` models. -/
def high.agreement.p521Agree : high.agreement.Agree high.curve.P521 mid.p521.PrivateKey :=
  { high.curve.P521.Insts.RindHighAgreementAgreePrivateKey with random := mid.p521.PrivateKey.generate }

/-- An `Algorithm`'s `generate`, given the static itself, as `PrivateKey::generate`
passes it. -/
def high.agreement.Algorithm.generate (algorithm : high.agreement.Algorithm) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  match algorithm with
  | .X25519 => high.agreement.Keyed.generate high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey algorithm
  | .ECDH_P256 => high.agreement.Keyed.generate high.agreement.p256Agree algorithm
  | .ECDH_P384 => high.agreement.Keyed.generate high.agreement.p384Agree algorithm
  | .ECDH_P521 => high.agreement.Keyed.generate high.agreement.p521Agree algorithm

/-- An `Algorithm`'s `load`, given the static itself, as `PrivateKey`'s loaders
pass it. -/
def high.agreement.Algorithm.load (algorithm : high.agreement.Algorithm)
    (source : high.agreement.Source) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  match algorithm with
  | .X25519 =>
    high.agreement.Keyed.load high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey algorithm source
  | .ECDH_P256 => high.agreement.Keyed.load high.agreement.p256Agree algorithm source
  | .ECDH_P384 => high.agreement.Keyed.load high.agreement.p384Agree algorithm source
  | .ECDH_P521 => high.agreement.Keyed.load high.agreement.p521Agree algorithm source

/-- The `X25519` static. -/
def high.agreement.X25519 : high.agreement.Algorithm := .X25519

/-- The `ECDH_P256` static. -/
def high.agreement.ECDH_P256 : high.agreement.Algorithm := .ECDH_P256

/-- The `ECDH_P384` static. -/
def high.agreement.ECDH_P384 : high.agreement.Algorithm := .ECDH_P384

/-- The `ECDH_P521` static. -/
def high.agreement.ECDH_P521 : high.agreement.Algorithm := .ECDH_P521

/-- `PrivateKey::generate`. -/
def high.agreement.PrivateKey.generate (algorithm : high.agreement.Algorithm) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  algorithm.generate

/-- `PrivateKey::from_scalar`. -/
def high.agreement.PrivateKey.from_scalar (algorithm : high.agreement.Algorithm)
    (scalar : Slice Std.U8) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  algorithm.load (.Scalar scalar)

/-- `PrivateKey::from_pkcs8`. -/
def high.agreement.PrivateKey.from_pkcs8 (algorithm : high.agreement.Algorithm)
    (der : Slice Std.U8) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  algorithm.load (.Pkcs8 der)

/-- `PrivateKey::from_sec1`. -/
def high.agreement.PrivateKey.from_sec1 (algorithm : high.agreement.Algorithm)
    (der : Slice Std.U8) :
    Result (core.result.Result high.agreement.PrivateKey error.Error) :=
  algorithm.load (.Sec1 der)

/-- `PrivateKey::public_key`. -/
def high.agreement.PrivateKey.public_key (self : high.agreement.PrivateKey) :
    Result high.agreement.PublicKey :=
  ok self.public

/-- `PrivateKey::agree`. -/
def high.agreement.PrivateKey.agree (self : high.agreement.PrivateKey) (peer : Slice Std.U8) :
    Result (core.result.Result high.agreement.SharedSecret error.Error) := do
  let r ← match self.private with
    | .X25519 key =>
      high.agreement.Keyed.agree high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey key peer
    | .P256 key => high.agreement.Keyed.agree high.curve.P256.Insts.RindHighAgreementAgreePrivateKey key peer
    | .P384 key => high.agreement.Keyed.agree high.curve.P384.Insts.RindHighAgreementAgreePrivateKey key peer
    | .P521 key => high.agreement.Keyed.agree high.curve.P521.Insts.RindHighAgreementAgreePrivateKey key peer
  match r with
  | .Ok secret => ok (.Ok secret)
  | .Err e => ok (.Err e)

/-- `cipher`'s `AES_128` static. -/
def cipher.AES_128 : cipher.Algorithm := { key_len := 16#usize }

/-- `cipher`'s `AES_256` static. -/
def cipher.AES_256 : cipher.Algorithm := { key_len := 32#usize }

/-- The `AES_128` static. -/
def aead.quic.AES_128 : aead.quic.Algorithm where
  id := .Aes128
  new key := do
    let r ← mid.aes.Aes.new cipher.AES_128 key
    match r with
    | .Ok a =>
      let m ← aead.quic.Masker.new a
      ok (.Ok (.Aes m))
    | .Err e => ok (.Err e)

/-- The `AES_256` static. -/
def aead.quic.AES_256 : aead.quic.Algorithm where
  id := .Aes256
  new key := do
    let r ← mid.aes.Aes.new cipher.AES_256 key
    match r with
    | .Ok a =>
      let m ← aead.quic.Masker.new a
      ok (.Ok (.Aes m))
    | .Err e => ok (.Err e)

end rind.x86_64

end
