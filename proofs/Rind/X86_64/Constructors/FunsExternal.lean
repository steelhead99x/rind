module
public import Rind.X86_64.Constructors.Types
public import Rind.X86_64.Setup.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.mlkem

/-!
Each supported static has a distinct ID. Use it to identify the quoted table,
whose function pointers Aeneas cannot translate. The private fields prevent
callers from combining a table with another ID.
The quote checks drift, not correctness of the model.

```rust
struct Ops {
    generate: fn() -> Result<(Decap, Encap), Error>,
    derive: Derive,
    load: Load,
    parse: fn(&[u8]) -> Result<Encap, Error>,
}

impl Kem {
    fn generate_pair(&'static self) -> Result<(Decap, Encap), Error> {
        (self.ops.generate)()
    }

    fn derive_pair(&'static self, ikm: &[u8]) -> Result<(Decap, Encap), Error> {
        (self.ops.derive)(self, ikm)
    }

    fn load(&'static self, bytes: &[u8]) -> Result<(Decap, Encap), Error> {
        (self.ops.load)(bytes)
    }

    fn parse(&'static self, bytes: &[u8]) -> Result<Encap, Error> {
        (self.ops.parse)(bytes)
    }
}

macro_rules! dhkem {
    ($id:expr, $name:literal, $dh:expr) => {{
        const DH: &DhKem = &$dh;
        Kem {
            id: $id,
            name: $name,
            private_len: DH.scalar_len,
            #[cfg(test)]
            dh: Some(DH),
            #[cfg(test)]
            public_len: DH.public_len,
            ops: &Ops {
                generate: || Ok(DH.pair(agreement::PrivateKey::generate(DH.agreement)?)),
                derive: |kem, ikm| DH.derive_dh(kem, ikm),
                load: |bytes| Ok(DH.pair(agreement::PrivateKey::from_scalar(DH.agreement, bytes)?)),
                parse: |bytes| DH.parse(bytes),
            },
        }
    }};
}

macro_rules! pqkem {
    ($id:expr, $name:literal, $alg:ident, $private:ident, $public:ident, $public_len:literal) => {{
        fn pair(key: kem::DecapsulationKey<$alg>) -> (Decap, Encap) {
            let public = Encap::$alg($public(Public::new(key.public_key().clone())));
            (Decap::$alg($private(Private::new(key))), public)
        }
        Kem {
            id: $id,
            name: $name,
            private_len: core::mem::size_of::<<$alg as kem::Algorithm>::Seed>(),
            #[cfg(test)]
            dh: None,
            #[cfg(test)]
            public_len: $public_len,
            ops: &Ops {
                generate: || Ok(pair(kem::DecapsulationKey::generate()?)),
                derive: |kem, ikm| {
                    let mut bytes = [0u8; MAX_PRIVATE_LEN];
                    let bytes = bytes.get_mut(..kem.private_len).ok_or(Error::WrongLength)?;
                    labeled_derive_seed(kem, ikm, bytes)?;
                    Ok(pair(kem::DecapsulationKey::from_seed(bytes)?))
                },
                load: |bytes| Ok(pair(kem::DecapsulationKey::from_seed(bytes)?)),
                parse: |bytes| {
                    Ok(Encap::$alg($public(Public::new(
                        kem::EncapsulationKey::new(bytes)?,
                    ))))
                },
            },
        }
    }};
}

pub static DHKEM_X25519_HKDF_SHA256: Kem = dhkem!(
    0x0020,
    "DHKEM(X25519, HKDF-SHA256)",
    DhKem {
        agreement: &agreement::X25519,
        kdf: &hkdf::HKDF_SHA256,
        public_len: 32,
        scalar_len: 32,
        candidate_mask: None,
    }
);

pub static DHKEM_P256_HKDF_SHA256: Kem = dhkem!(
    0x0010,
    "DHKEM(P-256, HKDF-SHA256)",
    DhKem {
        agreement: &agreement::ECDH_P256,
        kdf: &hkdf::HKDF_SHA256,
        public_len: 65,
        scalar_len: 32,
        candidate_mask: Some(0xff),
    }
);

pub static DHKEM_P384_HKDF_SHA384: Kem = dhkem!(
    0x0011,
    "DHKEM(P-384, HKDF-SHA384)",
    DhKem {
        agreement: &agreement::ECDH_P384,
        kdf: &hkdf::HKDF_SHA384,
        public_len: 97,
        scalar_len: 48,
        candidate_mask: Some(0xff),
    }
);

pub static DHKEM_P521_HKDF_SHA512: Kem = dhkem!(
    0x0012,
    "DHKEM(P-521, HKDF-SHA512)",
    DhKem {
        agreement: &agreement::ECDH_P521,
        kdf: &hkdf::HKDF_SHA512,
        public_len: 133,
        scalar_len: 66,
        candidate_mask: Some(0x01),
    }
);

pub static ML_KEM_512: Kem = pqkem!(
    0x0040,
    "ML-KEM-512",
    MlKem512,
    MlKem512Private,
    MlKem512Public,
    800
);

pub static ML_KEM_768: Kem = pqkem!(
    0x0041,
    "ML-KEM-768",
    MlKem768,
    MlKem768Private,
    MlKem768Public,
    1184
);

pub static ML_KEM_1024: Kem = pqkem!(
    0x0042,
    "ML-KEM-1024",
    MlKem1024,
    MlKem1024Private,
    MlKem1024Public,
    1568
);

pub static MLKEM768_X25519: Kem = pqkem!(
    0x647a,
    "MLKEM768-X25519",
    XWing,
    XWingPrivate,
    XWingPublic,
    1216
);

```
-/

noncomputable section
namespace rind.x86_64.constructors

abbrev Fallible (α : Type) := Result (core.result.Result α error.Error)
abbrev Pair := high.hpke.Decap × high.hpke.Encap

def liftKey {α β : Type} (f : α → Result β) (r : Fallible α) : Fallible β := do
  let result ← r
  match result with
  | .Err e => ok (.Err e)
  | .Ok x => do
    let y ← f x
    ok (.Ok y)

structure Table where
  generate : Fallible Pair
  derive : high.hpke.Kem → Slice U8 → Fallible Pair
  load : Slice U8 → Fallible Pair
  parse : Slice U8 → Fallible high.hpke.Encap

def dh (d : high.hpke.DhKem) : Table where
  generate := liftKey (high.hpke.DhKem.pair d) (high.agreement.PrivateKey.generate d.agreement)
  derive := high.hpke.DhKem.derive_dh d
  load b := liftKey (high.hpke.DhKem.pair d) (high.agreement.PrivateKey.from_scalar d.agreement b)
  parse := high.hpke.DhKem.parse d

def pq (A : high.kem.Impl) (sk : high.kem.Impl.DecapsulationKey A → high.hpke.Decap)
    (pk : high.kem.Impl.EncapsulationKey A → high.hpke.Encap) : Table :=
  let pair := fun k : high.kem.Impl.DecapsulationKey A => ok (sk k, pk k.public)
  let load := fun b => liftKey pair (high.kem.DecapsulationKey.from_seed A.inst b)
  { generate := liftKey pair (high.kem.DecapsulationKey.generate A.inst)
    derive := fun kem ikm =>
      if kem.private_len.val > 66 then ok (.Err .WrongLength) else do
        let (r, seed) ← high.hpke.labeled_derive_seed kem ikm (Array.repeat kem.private_len 0#u8).to_slice
        match r with
        | .Err _ => ok (.Err .WrongLength)
        | .Ok _ => load seed
    load
    parse := fun b => liftKey (fun k => ok (pk k)) (high.kem.EncapsulationKey.new A.inst b) }

opaque otherTable : Nat → Table := fun _ => ⟨.div, fun _ _ => .div, fun _ => .div, fun _ => .div⟩

def table (id : Nat) : Table :=
  match id with
  | 32 => dh ⟨.X25519, .HMAC_SHA256, 32#usize, 32#usize, none⟩
  | 16 => dh ⟨.ECDH_P256, .HMAC_SHA256, 65#usize, 32#usize, some 255#u8⟩
  | 17 => dh ⟨.ECDH_P384, .HMAC_SHA384, 97#usize, 48#usize, some 255#u8⟩
  | 18 => dh ⟨.ECDH_P521, .HMAC_SHA512, 133#usize, 66#usize, some 1#u8⟩
  | 64 => pq (MlKemApi.alg .ML_KEM_512) .MlKem512 .MlKem512
  | 65 => pq (MlKemApi.alg .ML_KEM_768) .MlKem768 .MlKem768
  | 66 => pq (MlKemApi.alg .ML_KEM_1024) .MlKem1024 .MlKem1024
  | 0x647a => pq XWingApi.xwing .XWing .XWing
  | _ => otherTable id

def high.hpke.Kem.generate_pair (k : high.hpke.Kem) := (table k.id.val).generate
def high.hpke.Kem.derive_pair (k : high.hpke.Kem) := (table k.id.val).derive k
def high.hpke.Kem.load (k : high.hpke.Kem) := (table k.id.val).load
def high.hpke.Kem.parse (k : high.hpke.Kem) := (table k.id.val).parse

end rind.x86_64.constructors
end
