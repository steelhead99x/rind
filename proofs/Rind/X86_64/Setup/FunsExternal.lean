module
public import Rind.X86_64.Setup.Types
public import Rind.X86_64.Dispatch
public import Rind.X86_64.EcdsaDispatch
public import Rind.X86_64.Kdf.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.x86_64.curves rind.x86_64.nist rind.x86_64.mlkem

/-!
# HPKE dispatch

The setup translation matches on the actual Rust key enums. Each concrete
handle denotes its live boxed KEM key, with its own operation table. The
representation erases the allocation and drop, as in the agreement model.
Only the calls through those tables and agreement's parser and scalar
dispatch are modelled here. See UPSTREAM.md, "Aeneas cannot translate several
kinds of Rust". The quotes check source drift, not the model's correctness.
`Dispatch` already quotes the agreement tables, and `EcdsaDispatch` the SEC 1
decompression callback.

```rust
macro_rules! handles {
    ($alg:ident, $private:ident, $public:ident) => {
        struct $private(Private<$alg>);

        impl $private {
            fn serialize(&self) -> PrivateKeyBytes {
                self.0.serialize()
            }

            fn decap(&self, kem: &'static Kem, enc: &[u8]) -> Result<SharedSecret, Error> {
                self.0.decapsulate(kem, enc)
            }
        }

        #[derive(Clone)]
        struct $public(Public<$alg>);

        impl $public {
            fn serialize(&self) -> &[u8] {
                self.0.serialize()
            }

            fn encap(&self, kem: &'static Kem) -> Result<(Enc, SharedSecret), Error> {
                self.0.encapsulate(kem)
            }
        }
    };
}

handles!(MlKem512, MlKem512Private, MlKem512Public);

handles!(MlKem768, MlKem768Private, MlKem768Public);

handles!(MlKem1024, MlKem1024Private, MlKem1024Public);

handles!(XWing, XWingPrivate, XWingPublic);

struct Key<T: 'static, F: 'static> {
    key: core::mem::ManuallyDrop<low::ZeroableBox<T>>,
    ops: &'static KeyOps<T, F>,
}

struct KeyOps<T, F> {
    free: fn(&mut low::ZeroableBox<T>),
    functions: F,
}

impl<T, F> KeyOps<T, F> {
    const fn new(functions: F) -> Self {
        Self {
            free: low::ZeroableBox::free,
            functions,
        }
    }
}

impl<T, F> Key<T, F> {
    fn get(&self) -> &T {
        self.key.get()
    }

    // A call of its own, which the drop proof names and every key type shares.
    #[inline(never)]
    fn free(&mut self) {
        (self.ops.free)(&mut self.key);
    }
}

type Private<A> = Key<kem::DecapsulationKey<A>, PrivateOps<A>>;

struct PrivateOps<A: kem::Algorithm> {
    serialize: fn(&kem::DecapsulationKey<A>) -> PrivateKeyBytes,
    decapsulate: Decapsulate<A>,
}

impl<A: kem::Algorithm> Private<A> {
    fn new(key: kem::DecapsulationKey<A>) -> Self {
        Self {
            key: core::mem::ManuallyDrop::new(low::ZeroableBox::new(key)),
            ops: const {
                &KeyOps::new(PrivateOps {
                    serialize: |key| {
                        // HPKE always generates or loads a key from its seed.
                        let seed = key.to_seed().expect("an HPKE key keeps its seed");
                        PrivateKeyBytes::new(seed.as_ref())
                    },
                    decapsulate,
                })
            },
        }
    }

    fn serialize(&self) -> PrivateKeyBytes {
        (self.ops.functions.serialize)(self.get())
    }

    fn decapsulate(&self, kem: &'static Kem, enc: &[u8]) -> Result<SharedSecret, Error> {
        (self.ops.functions.decapsulate)(kem, self.get(), enc)
    }
}

type Public<A> = Key<kem::EncapsulationKey<A>, PublicOps<A>>;

struct PublicOps<A: kem::Algorithm> {
    serialize: fn(&kem::EncapsulationKey<A>) -> &[u8],
    encapsulate: Encapsulate<A>,
    clone: fn(&kem::EncapsulationKey<A>) -> Public<A>,
}

impl<A: kem::Algorithm> Public<A> {
    fn new(key: kem::EncapsulationKey<A>) -> Self {
        Self {
            key: core::mem::ManuallyDrop::new(low::ZeroableBox::new(key)),
            ops: const {
                &KeyOps::new(PublicOps {
                    serialize: AsRef::as_ref,
                    encapsulate,
                    clone: |key| Self::new(key.clone()),
                })
            },
        }
    }

    fn serialize(&self) -> &[u8] {
        (self.ops.functions.serialize)(self.get())
    }

    fn encapsulate(&self, kem: &'static Kem) -> Result<(Enc, SharedSecret), Error> {
        (self.ops.functions.encapsulate)(kem, self.get())
    }
}

fn encapsulate<A: kem::Algorithm>(
    kem: &'static Kem,
    key: &kem::EncapsulationKey<A>,
) -> Result<(Enc, SharedSecret), Error> {
    let (ciphertext, secret) = key.encapsulate()?;
    Ok((
        Enc::kem(ciphertext.as_ref()),
        SharedSecret::kem(kem, secret.as_ref()),
    ))
}

fn decapsulate<A: kem::Algorithm>(
    kem: &'static Kem,
    key: &kem::DecapsulationKey<A>,
    enc: &[u8],
) -> Result<SharedSecret, Error> {
    let ciphertext =
        kem::Ciphertext::<A>::new(enc).map_err(|_| Error::from(KeyFormatError::WrongLength))?;
    Ok(SharedSecret::kem(
        kem,
        key.decapsulate(&ciphertext).as_ref(),
    ))
}

    pub fn new(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<Self, Error> {
        (algorithm.parse_public)(algorithm, bytes)
    }

    pub fn from_spki(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        let ec = [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH];
        let curve = |oid: asn1::ObjectId| Some(asn1::Any::ObjectId(oid));
        let key = match algorithm.id {
            AlgorithmId::X25519 => spki::decode(der, &[&asn1::oid::id_X25519], None),
            AlgorithmId::EcdhP256 => spki::decode(der, &ec, curve(curve::P256::oid())),
            AlgorithmId::EcdhP384 => spki::decode(der, &ec, curve(curve::P384::oid())),
            AlgorithmId::EcdhP521 => spki::decode(der, &ec, curve(curve::P521::oid())),
        }?;
        Self::new(algorithm, key)
    }

        fn $public_key(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<PublicKey, Error> {
            let mut decompressed = [0; $curve::PublicKey::BYTES];
            let point =
                sec1::uncompressed(bytes, $curve::PublicKey::decompress, &mut decompressed)?;
            $curve::PublicKey::from_x962_uncompressed(point)?;
            Ok(PublicKey::from_encoding(algorithm, point))
        }

nist_curve!(p256, P256, curve::P256, p256_public_key);

nist_curve!(p384, P384, curve::P384, p384_public_key);

nist_curve!(p521, P521, curve::P521, p521_public_key);

```
-/

noncomputable section
namespace rind.x86_64.setup

/-- Reading a live reference, as in the agreement dispatch. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (x : T) : Result T := ok x

end rind.x86_64.setup

namespace rind.x86_64.curves

/-- The derived clone copies the encoding and the static algorithm reference. -/
def high.agreement.PublicKey.Insts.CoreCloneClone.clone (pk : high.agreement.PublicKey) :
    Result high.agreement.PublicKey := ok pk

end rind.x86_64.curves

namespace rind.x86_64.setup

def parsePoint {P : Type} (a : high.agreement.Algorithm)
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (point : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let result ← parse point
  match result with
  | .Err e => ok (.Err e)
  | .Ok _ =>
    let pk ← high.agreement.PublicKey.from_encoding a point
    ok (.Ok pk)

/-- The NIST parser normalizes SEC 1 before validating both coordinates. -/
def parseNist {P : Type} (a : high.agreement.Algorithm) (n : Usize)
    (decompress : Slice U8 → Slice U8 →
      Result (core.result.Result (Slice U8) error.Error × Slice U8))
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (bytes : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let (u, _) ← high.sec1.uncompressed bytes decompress (Array.repeat n 0#u8).to_slice
  match u with
  | .Err e => ok (.Err e)
  | .Ok point => parsePoint a parse point

def high.agreement.PublicKey.new (a : high.agreement.Algorithm) (b : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) :=
  match a with
  | .X25519 => high.agreement.x25519_public_key a b
  | .ECDH_P256 => parseNist a 65#usize mid.p256.PublicKey.decompress mid.p256.PublicKey.from_x962_uncompressed b
  | .ECDH_P384 => parseNist a 97#usize mid.p384.PublicKey.decompress mid.p384.PublicKey.from_x962_uncompressed b
  | .ECDH_P521 => parseNist a 133#usize mid.p521.PublicKey.decompress mid.p521.PublicKey.from_x962_uncompressed b

/-- `PrivateKey::to_scalar` selects the translated encoder on the key's variant. -/
def high.agreement.PrivateKey.to_scalar (k : high.agreement.PrivateKey) : Result high.agreement.Scalar := do
  let _ ← low.entry.Entry.new_secret
  let _ ← low.entry.Entry.assert_secret_held
  let out := (Array.repeat 66#usize 0#u8).to_slice
  let (r, _) ← match k.private with
    | .X25519 x => high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key out
    | .P256 x => high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key out
    | .P384 x => high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key out
    | .P521 x => high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x.key out
  match r with
  | .Ok bytes => high.signature.Buffer.from_slice 66#usize bytes
  | .Err _ => fail .panic

/-- PrivateOps expects a retained seed, then copies it into the fixed-size buffer. -/
def serialize (A : high.kem.Impl) (key : high.kem.Impl.DecapsulationKey A) :
    Result high.hpke.PrivateKeyBytes := do
  let opt ← high.kem.DecapsulationKey.to_seed A.inst key
  let seed ← match opt with
    | some seed => ok seed
    | none => fail .panic
  let bytes ← high.kem.Seed.Insts.CoreConvertAsRefSliceU8.as_ref A.inst seed
  high.signature.Buffer.from_slice 66#usize bytes

/-- The PublicOps function uses the KEM's ciphertext and shared secret directly. -/
def encap (A : high.kem.Impl) (key : high.kem.Impl.EncapsulationKey A) (kem : kdf.high.hpke.Kem) :
    Result (core.result.Result (high.hpke.Enc × kdf.high.hpke.SharedSecret) error.Error) := do
  let result ← high.kem.EncapsulationKey.encapsulate A.inst key
  match result with
  | .Err e => ok (.Err e)
  | .Ok (ct, secret) =>
    let c ← high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref A.inst ct
    let s ← high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst secret
    let sh ← kdf.high.hpke.SharedSecret.impl.kem kem s
    ok (.Ok (.Kem c, sh))

/-- PrivateOps maps a bad ciphertext length to a key format error. -/
def decap (A : high.kem.Impl) (key : high.kem.Impl.DecapsulationKey A) (kem : kdf.high.hpke.Kem)
    (enc : Slice U8) : Result (core.result.Result kdf.high.hpke.SharedSecret error.Error) := do
  let result ← high.kem.Ciphertext.new A.inst enc
  match result with
  | .Err _ => ok (.Err (.KeyRejected .WrongLength))
  | .Ok ct =>
    let secret ← high.kem.DecapsulationKey.decapsulate A.inst key ct
    let s ← high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A.inst secret
    let sh ← kdf.high.hpke.SharedSecret.impl.kem kem s
    ok (.Ok sh)

abbrev high.hpke.MlKem512Private.serialize := setup.serialize (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem512Private.decap := setup.decap (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem512Public.serialize := high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (MlKemApi.alg .ML_KEM_512).inst
abbrev high.hpke.MlKem512Public.encap := setup.encap (MlKemApi.alg .ML_KEM_512)

abbrev high.hpke.MlKem768Private.serialize := setup.serialize (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem768Private.decap := setup.decap (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem768Public.serialize := high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (MlKemApi.alg .ML_KEM_768).inst
abbrev high.hpke.MlKem768Public.encap := setup.encap (MlKemApi.alg .ML_KEM_768)

abbrev high.hpke.MlKem1024Private.serialize := setup.serialize (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.MlKem1024Private.decap := setup.decap (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.MlKem1024Public.serialize := high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (MlKemApi.alg .ML_KEM_1024).inst
abbrev high.hpke.MlKem1024Public.encap := setup.encap (MlKemApi.alg .ML_KEM_1024)

abbrev high.hpke.XWingPrivate.serialize := setup.serialize XWingApi.xwing
abbrev high.hpke.XWingPrivate.decap := setup.decap XWingApi.xwing
abbrev high.hpke.XWingPublic.serialize := high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref XWingApi.xwing.inst
abbrev high.hpke.XWingPublic.encap := setup.encap XWingApi.xwing

end rind.x86_64.setup
end
