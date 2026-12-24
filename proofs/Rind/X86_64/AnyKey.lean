module
public import Rind.X86_64.PanicFree
public import Rind.X86_64.Ed25519Keys
public import Rind.X86_64.SlhDsaKeys
@[expose] public section

/-!
# The heterogeneous PKCS#8 loader

Charon cannot translate the variant constructors and loader function
pointers. Keep only failure and divergence after a loader returns. Neither
the variant tag, boxing (apart from OOM), nor the distinction between a
disabled algorithm and any other rejection can affect these. In particular
the ECDSA statics quoted by `EcdsaDispatch` differ from their FIXED siblings
only in the signing and verification operations stored *after* parsing.
Their point parsers are definitionally equal. The model runs the whole
loader including its `expect` on the derived public point.

`Row` ranges over lists of any of the supported parameter sets in any order,
so covers every Cargo feature selection. There is no caller-supplied code.
Equality and list membership use the results of `rind.der.oid_eq_spec` and
`rind.der.is_one_of_spec`. The DER reader and every selected key constructor
run on their original input.

```rust
macro_rules! key_pair {
    (@field boxed $key:ty) => { Boxed<$key> };
    (@field $key:ty) => { $key };
    (@new boxed $key:expr) => { Boxed::new($key) };
    (@new $key:expr) => { $key };
    ($($feature:literal $variant:ident($module:ident::<$set:ident>) $($boxed:ident)? = $oid:ident,)*) => {
        /// A signing key pair of whichever type a PKCS#8 document holds, as
        /// [`KeyPair::from_pkcs8`] loads it.
        ///
        /// RSA and ML-DSA key pairs live in a [`Boxed`] to keep the enum
        /// about the size of an ECDSA key pair. Move the wrapper out and
        /// sign through it. Other variants let you move the key pair out
        /// directly. Each key pair wipes itself on drop.
        ///
        /// ```
        /// # fn main() -> Result<(), rind::Error> {
        /// let pkcs8 = rind::ed25519::KeyPair::generate()?.to_pkcs8();
        /// let signature = match rind::KeyPair::from_pkcs8(pkcs8.as_ref())? {
        ///     rind::KeyPair::Ed25519(key) => key.sign(b"hello"),
        ///     _ => return Err(rind::Error::Unsupported),
        /// };
        /// # Ok(())
        /// # }
        /// ```
        #[non_exhaustive]
        pub enum KeyPair {
            /// An ECDSA key on P-256, which signs with
            /// [`P256_SHA256_ASN1`](crate::ecdsa::sign::P256_SHA256_ASN1).
            EcdsaP256(ecdsa::KeyPair),
            /// An ECDSA key on P-384, which signs with
            /// [`P384_SHA384_ASN1`](crate::ecdsa::sign::P384_SHA384_ASN1).
            EcdsaP384(ecdsa::KeyPair),
            /// An ECDSA key on P-521, which signs with
            /// [`P521_SHA512_ASN1`](crate::ecdsa::sign::P521_SHA512_ASN1).
            EcdsaP521(ecdsa::KeyPair),
            /// An Ed25519 key.
            Ed25519(ed25519::KeyPair),
            /// An RSA key.
            Rsa(Boxed<rsa::KeyPair>),
            $(
                #[cfg(feature = $feature)]
                #[doc = concat!("A key of parameter set [`", stringify!($set), "`](crate::", stringify!($module), "::", stringify!($set), ").")]
                $variant(key_pair!(@field $($boxed)? $module::KeyPair<$set>)),
            )*
        }

        /// The ML-DSA and SLH-DSA OIDs, each with its loader.
        static POST_QUANTUM: &[(&asn1::ObjectId, fn(&[u8]) -> Result<KeyPair, Error>)] = &[$(
            #[cfg(feature = $feature)]
            (
                $module::KeyPair::<$set>::oid(),
                |der| {
                    let key = $module::KeyPair::<$set>::from_pkcs8(der)?;
                    Ok(KeyPair::$variant(key_pair!(@new $($boxed)? key)))
                },
            ),
        )*];

        /// The OIDs of the parameter sets this build leaves out, each with
        /// the Cargo feature that builds it in.
        #[cfg(not(all(feature = "ml-dsa", feature = "slh-dsa")))]
        static LEFT_OUT: &[(&asn1::ObjectId, &str)] = &[$(
            #[cfg(not(feature = $feature))]
            (&oid::$oid, $feature),
        )*];

        impl fmt::Debug for KeyPair {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let (variant, key): (_, &dyn fmt::Debug) = match self {
                    Self::EcdsaP256(key) => ("EcdsaP256", key),
                    Self::EcdsaP384(key) => ("EcdsaP384", key),
                    Self::EcdsaP521(key) => ("EcdsaP521", key),
                    Self::Ed25519(key) => ("Ed25519", key),
                    Self::Rsa(key) => ("Rsa", key),
                    $(
                        #[cfg(feature = $feature)]
                        Self::$variant(key) => (stringify!($variant), key),
                    )*
                };
                f.debug_tuple(variant).field(key).finish()
            }
        }
    };
}

key_pair! {
    "ml-dsa" MlDsa44(ml_dsa::<MlDsa44>) boxed = id_ml_dsa_44,
    "ml-dsa" MlDsa65(ml_dsa::<MlDsa65>) boxed = id_ml_dsa_65,
    "ml-dsa" MlDsa87(ml_dsa::<MlDsa87>) boxed = id_ml_dsa_87,
    "slh-dsa" SlhDsaSha2_128s(slh_dsa::<SlhDsaSha2_128s>) = id_slh_dsa_sha2_128s,
    "slh-dsa" SlhDsaSha2_128f(slh_dsa::<SlhDsaSha2_128f>) = id_slh_dsa_sha2_128f,
    "slh-dsa" SlhDsaSha2_192s(slh_dsa::<SlhDsaSha2_192s>) = id_slh_dsa_sha2_192s,
    "slh-dsa" SlhDsaSha2_192f(slh_dsa::<SlhDsaSha2_192f>) = id_slh_dsa_sha2_192f,
    "slh-dsa" SlhDsaSha2_256s(slh_dsa::<SlhDsaSha2_256s>) = id_slh_dsa_sha2_256s,
    "slh-dsa" SlhDsaSha2_256f(slh_dsa::<SlhDsaSha2_256f>) = id_slh_dsa_sha2_256f,
    "slh-dsa" SlhDsaShake128s(slh_dsa::<SlhDsaShake128s>) = id_slh_dsa_shake_128s,
    "slh-dsa" SlhDsaShake128f(slh_dsa::<SlhDsaShake128f>) = id_slh_dsa_shake_128f,
    "slh-dsa" SlhDsaShake192s(slh_dsa::<SlhDsaShake192s>) = id_slh_dsa_shake_192s,
    "slh-dsa" SlhDsaShake192f(slh_dsa::<SlhDsaShake192f>) = id_slh_dsa_shake_192f,
    "slh-dsa" SlhDsaShake256s(slh_dsa::<SlhDsaShake256s>) = id_slh_dsa_shake_256s,
    "slh-dsa" SlhDsaShake256f(slh_dsa::<SlhDsaShake256f>) = id_slh_dsa_shake_256f,
}

impl<T> Boxed<T> {
    /// Moves `value` to the heap.
    pub fn new(value: T) -> Self {
        Self(Box::new(value))
    }
}

impl KeyPair {
    /// Loads a PKCS#8 private key of any type rind signs with, read from its
    /// algorithm identifier.
    ///
    /// Each type accepts what its own `from_pkcs8` does. An ECDSA key's
    /// curve picks its hash, with ASN.1 signatures, since PKCS#8 names no
    /// hash; load it with [`ecdsa::KeyPair::from_pkcs8`] to name another
    /// algorithm. A key of another algorithm, such as X25519, is refused,
    /// naming it if rind knows it, as is an ML-DSA or SLH-DSA key in a build
    /// without its Cargo feature, naming the feature.
    ///
    /// Calling this links every signing algorithm's code, so a program that
    /// loads no ML-DSA or SLH-DSA keys this way shrinks by leaving out the
    /// `ml-dsa` and `slh-dsa` features.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        let key: pkix::OneAsymmetricKey<'_> = asn1::decode_key(der)?;
        let algorithm = &key.privateKeyAlgorithm;
        let id = &algorithm.algorithm;

        if *id == oid::id_ecPublicKey {
            let Some(asn1::Any::ObjectId(curve)) = &algorithm.parameters else {
                return Err(KeyFormatError::MismatchedPkcs8Parameters.into());
            };
            let (signing, variant): (_, fn(_) -> _) = if *curve == oid::id_prime256v1 {
                (&ecdsa::sign::P256_SHA256_ASN1, Self::EcdsaP256)
            } else if *curve == oid::secp384r1 {
                (&ecdsa::sign::P384_SHA384_ASN1, Self::EcdsaP384)
            } else if *curve == oid::secp521r1 {
                (&ecdsa::sign::P521_SHA512_ASN1, Self::EcdsaP521)
            } else {
                return Err(KeyFormatError::UnsupportedCurve.into());
            };
            return ecdsa::KeyPair::from_pkcs8(signing, der).map(variant);
        }
        if *id == oid::id_ed25519 {
            return ed25519::KeyPair::from_pkcs8(der).map(Self::Ed25519);
        }
        if id.is_one_of(&crate::high::rsa::key_algorithms!()) {
            return Ok(Self::Rsa(Boxed::new(rsa::KeyPair::from_pkcs8(der)?)));
        }
        if let Some((_, load)) = POST_QUANTUM.iter().find(|(oid, _)| *oid == id) {
            return load(der);
        }
        #[cfg(not(all(feature = "ml-dsa", feature = "slh-dsa")))]
        if let Some(&(_, feature)) = LEFT_OUT.iter().find(|(oid, _)| *oid == id) {
            return Err(KeyFormatError::FeatureDisabled(feature).into());
        }
        if *id == oid::id_X25519 {
            return Err(KeyFormatError::X25519CannotSign.into());
        }
        Err(KeyFormatError::UnknownPkcs8Algorithm.into())
    }
}

macro_rules! key_algorithms {
    () => {
        [
            &$crate::high::asn1::oid::rsaEncryption,
            &$crate::high::asn1::oid::id_RSAES_OAEP,
            &$crate::high::asn1::oid::id_ea_rsa,
        ]
    };
}

```
-/

open Aeneas Aeneas.Std Result rind.spec
noncomputable section
namespace rind.x86_64.anyKey

open rind.x86_64.mldsa rind.x86_64.slhdsa rind.x86_64.curve25519
open rind.spec.mldsa MlDsaLoad MlDsaKeyPair MlDsaApi MlDsaKeygen MlDsaVerifyFips

abbrev Bytes := Std.Array U8
abbrev Oid := rind.der.high.asn1.ObjectId

/-- Typed entries in `POST_QUANTUM`, with the constant and byte-array
invariants required by the corresponding monomorphic key loader. -/
inductive Row where
  | ml44 {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Bytes 1312#usize) (Bytes 2560#usize)
      (Bytes 2420#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_44)
    (hP : Is44 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst)
  | ml65 {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Bytes 1952#usize) (Bytes 4032#usize)
      (Bytes 3309#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_65)
    (hP : Is65 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst)
  | ml87 {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Bytes 2592#usize) (Bytes 4896#usize)
      (Bytes 4627#usize))
    (ho : MlDsaPkcs8.HasOid P rind.der.high.asn1.oid.id_ml_dsa_87)
    (hP : Is87 P.midmldsaParamsInst) (hpk : IsBytes P.midmldsaParamsInst.utilByteArrayPublicKeyInst)
    (hI : IsKeygen P.midmldsaParamsInst) (hL : IsLoad P.midmldsaParamsInst)
  | slh {X : Type} {mp m : Usize}
    (inst : high.signature.slh_dsa.ParameterSet X (Bytes mp) (Bytes m))
    (P : rind.spec.slhdsa.Params) (hP : P ∈ rind.spec.slhdsa.all)
    (hc : SlhDsaApi.Consts inst.midslhdsaParamsInst P)
    (hpk : SlhDsaApi.IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (hmp : mp.val = 2 * P.n)
    (hsk : SlhDsaApi.IsBytes inst.midslhdsaParamsInst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (alg : high.signature.slh_dsa.Algorithm) (ho : inst.ALGORITHM = ok alg)

def Row.oid : Row → Oid
  | .ml44 .. => rind.der.mlDsa44Oid
  | .ml65 .. => rind.der.mlDsa65Oid
  | .ml87 .. => rind.der.mlDsa87Oid
  | .slh _ _ _ _ _ _ _ _ alg _ => oidToDer alg.oid

def erase {α : Type} (r : Result α) : Result Unit := do
  let _ ← r
  ok ()

private theorem erase_safe {α : Type} {r : Result α} (h : PanicFree r) : PanicFree (erase r) := by
  cases r with
  | vis i k =>
    cases i with
    | fail e =>
      exact False.elim (h e (by rw [fail_eq_vis]; congr 1; funext x; exact PEmpty.elim x))
  | _ => intro e; simp [erase]

def Row.load (der : Slice U8) : Row → Result Unit
  | .ml44 p .. => erase (high.signature.ml_dsa.KeyPair.from_pkcs8 p der)
  | .ml65 p .. => erase (high.signature.ml_dsa.KeyPair.from_pkcs8 p der)
  | .ml87 p .. => erase (high.signature.ml_dsa.KeyPair.from_pkcs8 p der)
  | .slh p .. => erase (high.signature.slh_dsa.KeyPair.from_pkcs8 p der)

private theorem row_safe (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hb : Sha256Blocks) (h5 : RunsSha512)
    (hg : SlhDsaGlue.Glue) (der : Slice U8) (row : Row) : PanicFree (row.load der) := by
  cases row with
  | ml44 p ho hp pk hi hl => exact erase_safe (mldsa44_from_pkcs8_panic_free h3 hmcdt h.1 p ho hp pk hi hl der)
  | ml65 p ho hp pk hi hl => exact erase_safe (mldsa65_from_pkcs8_panic_free h3 hmcdt h.1 p ho hp pk hi hl der)
  | ml87 p ho hp pk hi hl => exact erase_safe (mldsa87_from_pkcs8_panic_free h3 hmcdt h.1 p ho hp pk hi hl der)
  | slh p P hp hc pk np sk ns a ho =>
    exact erase_safe (SlhDsaSign.pkcs8_panic_free hb h5 h3 h.1 p P hp hc hg pk np sk ns ⟨a, ho⟩ der)

open high.signature.ecdsa

/- Use the modeled ASN.1 signing descriptors directly. Their key material
   loaders share the same point parsing as the fixed descriptors. -/
def sign.P256_SHA256_ASN1 (der : Slice U8) : Result Unit :=
  erase (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_ASN1 der)

def sign.P384_SHA384_ASN1 (der : Slice U8) : Result Unit :=
  erase (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_ASN1 der)

def sign.P521_SHA512_ASN1 (der : Slice U8) : Result Unit :=
  erase (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_ASN1 der)

def ec (params : Option rind.der.high.asn1.Any) (der : Slice U8) : Result Unit :=
  match params with
  | some (.ObjectId curve) =>
    if curve = rind.der.prime256v1Oid then sign.P256_SHA256_ASN1 der
    else if curve = rind.der.secp384r1Oid then sign.P384_SHA384_ASN1 der
    else if curve = rind.der.secp521r1Oid then sign.P521_SHA512_ASN1 der
    else ok ()
  | _ => ok ()

def dispatch (table : List Row) (der : Slice U8) (a : rind.der.high.asn1.pkix.AlgorithmIdentifier) :
    Result Unit :=
  let id := a.algorithm
  if id = rind.der.ecPublicKeyOid then ec a.parameters der
  else if id = rind.der.ed25519Oid then erase (high.signature.ed25519.KeyPair.from_pkcs8 der)
  else if id ∈ [rind.der.rsaEncryptionOid, rind.der.rsaesOaepOid, rind.der.eaRsaOid] then
    erase (high.signature.rsa.KeyPair.from_pkcs8 der)
  else match table.find? (fun row => decide (row.oid = id)) with
    | some row => row.load der
    | none => ok ()

def from_pkcs8 (table : List Row) (der : Slice U8) : Result Unit := do
  let _ ← low.entry.Entry.new_secret
  let r ← rind.der.high.asn1.decode_key rind.der.high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type der
  match r with
  | .Err _ => ok ()
  | .Ok key => dispatch table der key.privateKeyAlgorithm

theorem from_pkcs8_panic_free (h : Runs) (h256 : RunsP256) (h384 : RunsP384) (held : Held)
    (hi : ∃ o, CurveIfma o) (hr : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hb : Sha256Blocks) (h5 : RunsSha512) (hg : SlhDsaGlue.Glue)
    (table : List Row) (der : Slice U8) : PanicFree (from_pkcs8 table der) := by
  obtain ⟨_, he⟩ := h.1
  have read := rind.der.decode_key_reads rind.der.high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type
    rind.der.readOakT rind.der.oakV der rfl (rind.der.oak_parse_spec _)
  obtain ⟨r, hr', _⟩ := eq_ok_of_spec read
  unfold from_pkcs8
  simp only [he, hr', bind_ok]
  rcases r with key | e
  · unfold dispatch
    dsimp only
    split
    · unfold ec
      split
      · split
        · exact erase_safe (p256_signing_pkcs8_panic_free _ _ h h256 held der)
        split
        · exact erase_safe (p384_signing_pkcs8_panic_free _ _ h h384 held der)
        split
        · exact erase_safe (p521_signing_pkcs8_panic_free _ _ h held der)
        · intro e; simp
      · intro e; simp
    split
    · obtain ⟨_ | t, ht⟩ := hi
      · exact erase_safe (ed25519_pkcs8_panic_free h h5 ht der)
      · exact erase_safe (ed25519_pkcs8_ifma_panic_free h ht der)
    split
    · exact erase_safe (rsa_key_pair_from_pkcs8_panic_free h held hr hl der)
    split
    · exact row_safe h h3 hmcdt hb h5 hg der _
    · intro e; simp
  · intro e; simp

end rind.x86_64.anyKey
