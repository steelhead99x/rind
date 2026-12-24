module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.KemModel
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mlkem rind.x86_64.curve25519

/-!
# X-Wing's composition, modelled by hand

`mid::xwing`'s keys hold ML-KEM-768's, and each method that reaches one calls
`mlkem::DecapKey<MlKem768>`'s, `EncapKey<MlKem768>`'s, or
`Ciphertext<MlKem768>`'s methods, which instantiate `MlKem768`'s `Params`
impl; `high::kem`'s `impl Algorithm for XWing` instantiates `Plain`. Both
need built-in auto-trait impls, which Aeneas cannot translate (UPSTREAM.md,
"Aeneas cannot translate an auto trait's built-in impl"). The translation
holds `combiner`, `Ciphertext::from_slice`, and the X25519, SHA-3, and random
source calls, and this file models the rest above them, with ML-KEM-768's
operations as the parameter `M`, a `mid.xwing.MlKem768`. `admin/prove` fails
unless this quote is still that Rust, so a change to it is a change to this
model:

```rust
pub(crate) const SEED_LEN: usize = 32;

pub(crate) const ENCAP_KEY_LEN: usize = MLKEM_KEY_LEN + X25519_LEN;

pub(crate) const CIPHERTEXT_LEN: usize = MLKEM_CIPHERTEXT_LEN + X25519_LEN;

const ESEED_LEN: usize = 64;

const MLKEM_KEY_LEN: usize = 1184;

const MLKEM_CIPHERTEXT_LEN: usize = 1088;

const X25519_LEN: usize = 32;

pub struct DecapKey {
    /// `sk_X`.
    x: x25519::PrivateKey,
    /// `pk_X`, which the combiner hashes in.
    pk_x: [u8; X25519_LEN],
    /// `sk_M`, with its encapsulation key `pk_M`.
    mlkem: mlkem::DecapKey<MlKem768>,
}

impl DecapKey {
    /// Generate a key from the system random source, the draft's
    /// `GenerateKeyPair`, and the seed it came from.
    ///
    /// This fails only if random material generation fails.
    pub(crate) fn generate() -> Result<(Self, [u8; SEED_LEN]), Error> {
        let _entry = low::Entry::new_secret();
        let mut seed = [0u8; SEED_LEN];
        SystemRandom.fill(&mut seed)?;
        low::ct::secret_slice(&mut seed);
        Ok((Self::from_seed(&seed), seed))
    }

    /// Expand `seed`, which is the private key: the draft's
    /// `expandDecapsulationKey`.
    pub(crate) fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        let _entry = low::Entry::new_secret();
        #[cfg(any(test, feature = "__ctgrind"))]
        let seed = &low::ct::into_secret(*seed);

        // expanded = SHAKE256(sk, 96 * 8)
        let mut expanded = [0u8; 96];
        let mut shake = Shake256Sponge::new();
        shake.absorb(seed);
        shake.finish().squeeze(&mut expanded);

        // (pk_M, sk_M) = ML-KEM-768.KeyGen_internal(expanded[0:32], expanded[32:64])
        let mut mlkem_seed = [0u8; 64];
        mlkem_seed.copy_from_slice(&expanded[..64]);
        let mlkem = mlkem::DecapKey::keygen_internal(&mlkem_seed);

        // sk_X = expanded[64:96]; pk_X = X25519(sk_X, X25519_BASE)
        let mut x_seed = [0u8; X25519_LEN];
        x_seed.copy_from_slice(&expanded[64..]);
        let x = x25519::PrivateKey::from_array(&x_seed);
        let pk_x = x.public_key().as_bytes();

        Self { x, pk_x, mlkem }
    }

    /// Return the corresponding [`EncapKey`].
    pub(crate) fn encapsulation_key(&self) -> EncapKey {
        let _entry = low::Entry::new_public();
        let mlkem = self.mlkem.encapsulation_key();
        let mut bytes = [0u8; ENCAP_KEY_LEN];
        bytes[..MLKEM_KEY_LEN].copy_from_slice(&mlkem.as_bytes()[..]);
        bytes[MLKEM_KEY_LEN..].copy_from_slice(&self.pk_x);
        EncapKey {
            bytes,
            pk_x: self.pk_x,
            mlkem,
        }
    }

    /// The draft's `Decapsulate`, from the expanded key.
    ///
    /// A tampered ML-KEM ciphertext yields ML-KEM's implicit-rejection
    /// secret, so this cannot fail, and the X25519 share takes whatever
    /// value it has, a small-order one included, as the draft computes it.
    pub(crate) fn decaps(&self, c: &Ciphertext) -> SharedSecret {
        let _entry = low::Entry::new_secret();
        let mut ct_x = [0u8; X25519_LEN];
        ct_x.copy_from_slice(&c.bytes[MLKEM_CIPHERTEXT_LEN..]);

        // ss_M = ML-KEM-768.Decapsulate(ct_M, sk_M)
        let ss_m = self.mlkem.decaps(&c.mlkem());
        // ss_X = X25519(sk_X, ct_X)
        let ss_x = self
            .x
            .diffie_hellman_unchecked(&x25519::PublicKey::from_array(&ct_x));
        combiner(ss_m.as_ref(), &ss_x.0, &ct_x, &self.pk_x)
    }
}

pub struct EncapKey {
    /// The key as the draft encodes it, `pk_M || pk_X`.
    bytes: [u8; ENCAP_KEY_LEN],
    /// `pk_X`, as `bytes` ends.
    pk_x: [u8; X25519_LEN],
    /// `pk_M`, checked, and decoded where rind's encryption runs.
    mlkem: mlkem::EncapKey<MlKem768>,
}

impl EncapKey {
    /// Wipes and frees the decoded form of ML-KEM's key, so that a key
    /// pair's drop can wipe the rest of the key's value.
    pub(crate) fn free_decoded(&mut self) {
        self.mlkem.free_decoded();
    }

    /// Parse an encapsulation key, the draft's `pk`.
    ///
    /// Fails if it is not [`ENCAP_KEY_LEN`] bytes, or if ML-KEM's half fails
    /// FIPS-203's modulus check, which the draft requires of encapsulation.
    /// X25519's half is any 32 bytes.
    pub(crate) fn from_bytes(input: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_public();
        let bytes: [u8; ENCAP_KEY_LEN] =
            input.try_into().map_err(|_| KeyFormatError::WrongLength)?;

        let mut pk_m = [0u8; MLKEM_KEY_LEN];
        pk_m.copy_from_slice(&bytes[..MLKEM_KEY_LEN]);
        let mlkem = mlkem::EncapKey::from_bytes(&pk_m)?;
        let mut pk_x = [0u8; X25519_LEN];
        pk_x.copy_from_slice(&bytes[MLKEM_KEY_LEN..]);

        Ok(Self { bytes, pk_x, mlkem })
    }

    /// The key as the draft encodes it.
    pub(crate) fn as_bytes(&self) -> &[u8; ENCAP_KEY_LEN] {
        &self.bytes
    }

    /// The draft's `Encapsulate`: encapsulate a fresh random secret,
    /// returning the shared secret and the ciphertext.
    pub(crate) fn encaps(&self) -> Result<(SharedSecret, Ciphertext), Error> {
        let _entry = low::Entry::new_secret();
        let mut eseed = [0u8; ESEED_LEN];
        SystemRandom.fill(&mut eseed)?;
        Ok(self.encaps_internal(&eseed))
    }

    /// The draft's `EncapsulateDerand`, with its 64-byte `eseed`: ML-KEM's
    /// message, then X25519's ephemeral key.
    pub(crate) fn encaps_internal(&self, eseed: &[u8; ESEED_LEN]) -> (SharedSecret, Ciphertext) {
        #[cfg(any(test, feature = "__ctgrind"))]
        let eseed = low::ct::into_secret(*eseed);
        let mut m = [0u8; 32];
        m.copy_from_slice(&eseed[..32]);
        let mut ek_x = [0u8; X25519_LEN];
        ek_x.copy_from_slice(&eseed[32..]);

        // ct_X = X25519(ek_X, X25519_BASE)
        let ek_x = x25519::PrivateKey::from_array(&ek_x);
        let ct_x = ek_x.public_key().as_bytes();
        // ss_X = X25519(ek_X, pk_X)
        let ss_x = ek_x.diffie_hellman_unchecked(&x25519::PublicKey::from_array(&self.pk_x));
        // (ss_M, ct_M) = ML-KEM-768.Encaps_internal(pk_M, eseed[0:32])
        let (ss_m, ct_m) = self.mlkem.encaps_internal(Message(m));

        let mut ciphertext = Ciphertext {
            bytes: [0; CIPHERTEXT_LEN],
        };
        ciphertext.bytes[..MLKEM_CIPHERTEXT_LEN].copy_from_slice(ct_m.as_ref());
        ciphertext.bytes[MLKEM_CIPHERTEXT_LEN..].copy_from_slice(&ct_x);
        (
            combiner(ss_m.as_ref(), &ss_x.0, &ct_x, &self.pk_x),
            ciphertext,
        )
    }
}

impl Ciphertext {
    /// The ciphertext `bytes`, if they are [`CIPHERTEXT_LEN`] long.
    pub(crate) fn from_slice(bytes: &[u8]) -> Option<Self> {
        bytes.try_into().ok().map(|bytes| Self { bytes })
    }

    /// ML-KEM-768's ciphertext, `ct_M`.
    fn mlkem(&self) -> mlkem::Ciphertext<MlKem768> {
        mlkem::Ciphertext::from_slice(&self.bytes[..MLKEM_CIPHERTEXT_LEN])
            .expect("a ciphertext's first 1088 bytes are ML-KEM-768's")
    }
}

impl AsRef<[u8]> for Ciphertext {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

pub struct SharedSecret([u8; 32]);

impl AsRef<[u8; 32]> for SharedSecret {
    fn as_ref(&self) -> &[u8; 32] {
        &self.0
    }
}

impl Algorithm for XWing {
    type DecapKey = xwing::DecapKey;
    type EncapKey = xwing::EncapKey;
    type Ciphertext = xwing::Ciphertext;
    type SharedSecret = xwing::SharedSecret;
    type Seed = [u8; xwing::SEED_LEN];

    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error> {
        xwing::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::Seed) -> Self::DecapKey {
        xwing::DecapKey::from_seed(seed)
    }

    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey {
        key.encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        _: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps(ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        xwing::EncapKey::from_bytes(bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        xwing::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }
}

```

The model departs from the Rust in these ways, and adds no axiom:

- ML-KEM-768's types and the methods X-Wing calls of them are `M`'s fields;
  its shared secret and message are the translation's `mid.mlkem`
  `SharedSecret` and `Message`, 32-byte arrays, and `SharedSecret::as_ref`
  is the array.
- A `copy_from_slice` of a constant range, whose lengths match so it cannot
  panic, is the array of the bytes it copies, `mid.xwing.copy`, and
  `from_seed`'s SHAKE256 is its own definition, `mid.xwing.expand`.
- Secret marks in `generate` and the harness-only seed copies compute nothing in the ordinary build.
- `expect` on `Ciphertext::from_slice` of 1,088 bytes and the
  `copy_from_slice` of ML-KEM's ciphertext, whose length `M` does not fix,
  panic as the Rust does.
- The `Drop` impls, which wipe and free, are left out, as the translation
  leaves out every drop, and so is `free_decoded`'s wiping. The `Debug` impls
  only format, so they write nothing.
-/

namespace rind.x86_64

/-- What `mid::xwing` calls of ML-KEM-768: its key and ciphertext types, and
`mlkem::DecapKey<MlKem768>`'s, `EncapKey<MlKem768>`'s, and
`Ciphertext<MlKem768>`'s methods. -/
structure mid.xwing.MlKem768 where
  DecapKey : Type
  EncapKey : Type
  Ciphertext : Type
  /-- `DecapKey::keygen_internal`. -/
  keygen_internal : Std.Array U8 64#usize → Result DecapKey
  /-- `DecapKey::encapsulation_key`. -/
  encapsulation_key : DecapKey → Result EncapKey
  /-- `DecapKey::decaps`. -/
  decaps : DecapKey → Ciphertext → Result mid.mlkem.SharedSecret
  /-- `EncapKey::from_bytes`. -/
  from_bytes : Std.Array U8 1184#usize → Result (core.result.Result EncapKey error.Error)
  /-- `EncapKey::as_bytes`. -/
  as_bytes : EncapKey → Result (Std.Array U8 1184#usize)
  /-- `EncapKey::encaps_internal`. -/
  encaps_internal : EncapKey → mid.mlkem.Message → Result (mid.mlkem.SharedSecret × Ciphertext)
  /-- `Ciphertext::from_slice`. -/
  ciphertext_from_slice : Slice U8 → Result (Option Ciphertext)
  /-- `Ciphertext::as_ref`. -/
  ciphertext_as_ref : Ciphertext → Result (Slice U8)
  /-- `EncapKey::free_decoded`. -/
  free_decoded : EncapKey → Result EncapKey
  /-- `EncapKey::clone`. -/
  clone : EncapKey → Result EncapKey

variable (M : mid.xwing.MlKem768)

/-- `xwing::DecapKey`. -/
structure mid.xwing.DecapKey where
  x : mid.x25519.PrivateKey
  pk_x : Std.Array U8 32#usize
  mlkem : M.DecapKey

/-- `xwing::EncapKey`. -/
structure mid.xwing.EncapKey where
  bytes : Std.Array U8 1216#usize
  pk_x : Std.Array U8 32#usize
  mlkem : M.EncapKey

/-- The `N` bytes of `src` from `off`, which a `copy_from_slice` of
`src[off..off + N]` into an `N`-byte array writes. -/
def mid.xwing.copy {n : Usize} (N : Usize) (src : Std.Array U8 n) (off : Nat)
    (h : off + N.val ≤ n.val) : Std.Array U8 N :=
  Std.Array.make N ((src.val.drop off).take N.val) (by have := src.length_eq; simp; omega)

/-- `from_seed`'s `expanded`, its seed's SHAKE256 squeezed into 96 bytes. -/
def mid.xwing.expand (seed : Std.Array U8 32#usize) : Result (Std.Array U8 96#usize) := do
  let shake ← mid.sha3.Sponge.new 136#usize 31#u8
  let shake ← mid.sha3.Sponge.absorb shake (Std.Array.to_slice seed)
  let squeezing ← mid.sha3.Sponge.finish shake
  let (out, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 96#usize 0#u8))
  let (_, out) ← mid.sha3.SqueezingSponge.squeeze squeezing out
  ok (back out)

/-- `DecapKey::from_seed`. -/
def mid.xwing.DecapKey.from_seed (seed : Std.Array U8 32#usize) : Result (mid.xwing.DecapKey M) := do
  let _ ← low.entry.Entry.new_secret
  let expanded ← mid.xwing.expand seed
  let mlkem ← M.keygen_internal (mid.xwing.copy 64#usize expanded 0 (by decide))
  let x ← mid.x25519.PrivateKey.from_array (mid.xwing.copy 32#usize expanded 64 (by decide))
  let pk ← mid.x25519.PrivateKey.public_key x
  let pk_x ← mid.x25519.PublicKey.as_bytes pk
  ok { x, pk_x, mlkem }

/-- `DecapKey::generate`. -/
def mid.xwing.DecapKey.generate :
    Result (core.result.Result (mid.xwing.DecapKey M × Std.Array U8 32#usize) error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (s, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 32#usize 0#u8))
  let (r, _, s1) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e)
  | .Ok () =>
    let seed := back s1
    let key ← mid.xwing.DecapKey.from_seed M seed
    ok (.Ok (key, seed))

/-- `DecapKey::encapsulation_key`. -/
def mid.xwing.DecapKey.encapsulation_key (self : mid.xwing.DecapKey M) :
    Result (mid.xwing.EncapKey M) := do
  let _ ← low.entry.Entry.new_public
  let mlkem ← M.encapsulation_key self.mlkem
  let pk_m ← M.as_bytes mlkem
  ok { bytes := Std.Array.make 1216#usize (pk_m.val ++ self.pk_x.val), pk_x := self.pk_x, mlkem }

/-- `Ciphertext::mlkem`. -/
def mid.xwing.Ciphertext.mlkem (self : mid.xwing.Ciphertext) : Result M.Ciphertext := do
  let c ← M.ciphertext_from_slice (Std.Array.to_slice (mid.xwing.copy 1088#usize self.bytes 0 (by decide)))
  match c with
  | some c => ok c
  | none => fail .panic

/-- `DecapKey::decaps`. -/
def mid.xwing.DecapKey.decaps (self : mid.xwing.DecapKey M) (c : mid.xwing.Ciphertext) :
    Result mid.xwing.SharedSecret := do
  let _ ← low.entry.Entry.new_secret
  let ct_x := mid.xwing.copy 32#usize c.bytes 1088 (by decide)
  let ct_m ← mid.xwing.Ciphertext.mlkem M c
  let ss_m ← M.decaps self.mlkem ct_m
  let peer ← mid.x25519.PublicKey.from_array ct_x
  let ss_x ← mid.x25519.PrivateKey.diffie_hellman_unchecked self.x peer
  mid.xwing.combiner ss_m ss_x ct_x self.pk_x

/-- `EncapKey::from_bytes`. -/
def mid.xwing.EncapKey.from_bytes (input : Slice U8) :
    Result (core.result.Result (mid.xwing.EncapKey M) error.Error) := do
  let _ ← low.entry.Entry.new_public
  if h : input.length = 1216 then
    let bytes := Std.Array.make 1216#usize input.val h
    let r ← M.from_bytes (mid.xwing.copy 1184#usize bytes 0 (by decide))
    match r with
    | .Err e => ok (.Err e)
    | .Ok mlkem =>
      let pk_x := mid.xwing.copy 32#usize bytes 1184 (by decide)
      ok (.Ok { bytes, pk_x, mlkem })
  else ok (.Err (.KeyRejected .WrongLength))

/-- `EncapKey::as_bytes`. -/
def mid.xwing.EncapKey.as_bytes (self : mid.xwing.EncapKey M) : Result (Std.Array U8 1216#usize) :=
  ok self.bytes

/-- `EncapKey::encaps_internal`. -/
def mid.xwing.EncapKey.encaps_internal (self : mid.xwing.EncapKey M) (eseed : Std.Array U8 64#usize) :
    Result (mid.xwing.SharedSecret × mid.xwing.Ciphertext) := do
  let m := mid.xwing.copy 32#usize eseed 0 (by decide)
  let ek_x ← mid.x25519.PrivateKey.from_array (mid.xwing.copy 32#usize eseed 32 (by decide))
  let ct_pk ← mid.x25519.PrivateKey.public_key ek_x
  let ct_x ← mid.x25519.PublicKey.as_bytes ct_pk
  let peer ← mid.x25519.PublicKey.from_array self.pk_x
  let ss_x ← mid.x25519.PrivateKey.diffie_hellman_unchecked ek_x peer
  let (ss_m, ct_m) ← M.encaps_internal self.mlkem m
  let ct_m ← M.ciphertext_as_ref ct_m
  if h : ct_m.length = 1088 then
    let ciphertext : mid.xwing.Ciphertext :=
      { bytes := Std.Array.make 1120#usize (ct_m.val ++ ct_x.val) (by simp [Slice.length] at h; simp [h]) }
    let ss ← mid.xwing.combiner ss_m ss_x ct_x self.pk_x
    ok (ss, ciphertext)
  else fail .panic

/-- `EncapKey::encaps`. -/
def mid.xwing.EncapKey.encaps (self : mid.xwing.EncapKey M) :
    Result (core.result.Result (mid.xwing.SharedSecret × mid.xwing.Ciphertext) error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (s, back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8))
  let (r, _, s1) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e)
  | .Ok () =>
    let r ← mid.xwing.EncapKey.encaps_internal M self (back s1)
    ok (.Ok r)

/-! ## `impl Algorithm for XWing` -/

/-- `XWing::generate`. -/
def high.kem.XWing.generate :
    Result (core.result.Result (mid.xwing.DecapKey M × Std.Array U8 32#usize) error.Error) :=
  mid.xwing.DecapKey.generate M

/-- `XWing::from_seed`. -/
def high.kem.XWing.from_seed (seed : Std.Array U8 32#usize) : Result (mid.xwing.DecapKey M) :=
  mid.xwing.DecapKey.from_seed M seed

/-- `XWing::public_key`. -/
def high.kem.XWing.public_key (key : mid.xwing.DecapKey M) : Result (mid.xwing.EncapKey M) :=
  mid.xwing.DecapKey.encapsulation_key M key

/-- `XWing::decapsulate`. -/
def high.kem.XWing.decapsulate (key : mid.xwing.DecapKey M) (ciphertext : mid.xwing.Ciphertext) :
    Result mid.xwing.SharedSecret :=
  mid.xwing.DecapKey.decaps M key ciphertext

/-- `XWing::parse_encapsulation_key`. -/
def high.kem.XWing.parse_encapsulation_key (bytes : Slice U8) :
    Result (core.result.Result (mid.xwing.EncapKey M) error.Error) :=
  mid.xwing.EncapKey.from_bytes M bytes

/-- `XWing::encapsulation_key_bytes`. -/
def high.kem.XWing.encapsulation_key_bytes (key : mid.xwing.EncapKey M) : Result (Slice U8) := do
  let b ← mid.xwing.EncapKey.as_bytes M key
  ok (Std.Array.to_slice b)

/-- `XWing::encapsulate`. -/
def high.kem.XWing.encapsulate (key : mid.xwing.EncapKey M) :
    Result (core.result.Result (mid.xwing.SharedSecret × mid.xwing.Ciphertext) error.Error) :=
  mid.xwing.EncapKey.encaps M key

/-- `XWing::parse_ciphertext`. -/
def high.kem.XWing.parse_ciphertext (bytes : Slice U8) : Result (Option mid.xwing.Ciphertext) :=
  mid.xwing.Ciphertext.from_slice bytes

/-- `XWing::free_decoded`. -/
def high.kem.XWing.free_decoded (key : mid.xwing.EncapKey M) : Result (mid.xwing.EncapKey M) := do
  let mlkem ← M.free_decoded key.mlkem
  ok { key with mlkem }

/-- `xwing::EncapKey`'s derived `Clone`. -/
def mid.xwing.EncapKey.clone (key : mid.xwing.EncapKey M) : Result (mid.xwing.EncapKey M) := do
  let mlkem ← M.clone key.mlkem
  ok { key with mlkem }

/-- `kem::XWing`, a marker type no value of which the methods take. -/
inductive high.kem.XWing : Type

/-- `impl Algorithm for XWing`, as used by the generic KEM wrappers. -/
@[reducible] def high.kem.xwing : high.kem.Impl where
  Self := high.kem.XWing
  DecapKey := mid.xwing.DecapKey M
  EncapKey := mid.xwing.EncapKey M
  Ciphertext := mid.xwing.Ciphertext
  SharedSecret := mid.xwing.SharedSecret
  Seed := Std.Array U8 32#usize
  inst := {
    sealedSealedInst := {}
    corefmtDebugInst := mid.mlkem.debug _
    PlainInst := high.kem.Plain.all _
    PlainDecapKeyInst := high.kem.Plain.all _
    PlainEncapKeyInst := high.kem.Plain.all _
    corecloneCloneEncapKeyInst :=
      { clone := mid.xwing.EncapKey.clone M, clone_from := fun _ key => mid.xwing.EncapKey.clone M key }
    PlainCiphertextInst := high.kem.Plain.all _
    corecloneCloneCiphertextInst := { clone := fun c => ok c, clone_from := fun _ c => ok c }
    corefmtDebugCiphertextInst := mid.mlkem.debug _
    coreconvertAsRefSelf_CiphertextSliceU8Inst := { as_ref := fun c => ok (Std.Array.to_slice c.bytes) }
    PlainSharedSecretInst := high.kem.Plain.all _
    coreconvertAsRefSelf_SharedSecretArrayU832Inst := { as_ref := fun s => ok s }
    midmlkemFixedArraySelf_SeedU8Inst := mid.mlkem.FixedArray.array U8 32#usize
    generate _ := high.kem.XWing.generate M
    from_seed _ := high.kem.XWing.from_seed M
    public_key _ key := do
      let ek ← high.kem.XWing.public_key M key
      ok (ek, key)
    decapsulate _ key _ := high.kem.XWing.decapsulate M key
    parse_encapsulation_key _ := high.kem.XWing.parse_encapsulation_key M
    encapsulation_key_bytes _ := high.kem.XWing.encapsulation_key_bytes M
    encapsulate _ := high.kem.XWing.encapsulate M
    parse_ciphertext _ := high.kem.XWing.parse_ciphertext
    free_decoded _ := high.kem.XWing.free_decoded M }

end rind.x86_64
