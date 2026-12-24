module
public import Rind.X86_64.MlKem.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mlkem

/-!
# ML-KEM's concrete parameter sets, modelled by hand

Aeneas translates `high::kem`'s API and `mid::mlkem`'s key methods, generic
over their `Algorithm` or `Params` impl. The impls themselves require the auto
traits `UnwindSafe` and `RefUnwindSafe`, whose built-in impls Aeneas cannot
translate (UPSTREAM.md), so this file models them: `mid::mlkem`'s array,
vector, and parameter-set impls, which hold each set's constants and Intel's
MXCSR mitigation (`algorithms!`), and `high::kem`'s `Algorithm` impl over
them, whose methods call the translation's. `admin/prove` fails unless this
quote is still that Rust, so a change to it is a change to this model:

```rust
impl<P: Params> MlKem for P {}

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

    fn from_seed(_: Internal, seed: &Self::Seed) -> Self::DecapKey {
        mlkem::DecapKey::from_seed(seed)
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

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        mlkem::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }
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

```

The model departs from the Rust in these ways, and adds no axiom:

- `low::Mcdt::enter` and its drop load and restore MXCSR, which no Lean value
  holds, so each `Params` method is its `_mitigated` function alone.
- `Params`' methods take the impl itself (`Self`), which a Lean record of the
  impl cannot hold. Each method of a set's `params`, such as `MlKem768.params`,
  calls its `_mitigated` function at the set's `base`, the record of the impl's
  constants and types' impls, whose methods panic. `admin/lean_kem_params.py`
  fails if a translated `_mitigated` function reaches a `Params` method, so
  each returns the same at either record.
- `Clone` of an array of `Copy` elements copies it, and `from_slice` is
  `try_into`, which accepts exactly a slice of the array's length. The `Debug`
  impls only format, which no theorem reads, so they write nothing.
-/

namespace rind.x86_64

/-! ## `mid::mlkem`'s parameter sets -/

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

/-- `Params` for a set `X` of rank `k`, whose matrix, encapsulation key,
ciphertext, and decapsulation key have `m`, `ek`, `ct`, and `dk` elements. -/
abbrev mid.mlkem.SetParams (X : Type) (k m ek ct dk : Usize) :=
  mid.mlkem.Params X (Std.Array low.generic.mlkem.MlkemPoly k) (Std.Array low.generic.mlkem.MlkemPoly m)
    (Std.Array U8 ek) (Std.Array U8 ct) (Std.Array U8 dk) (Std.Array low.generic.mlkem.MlkemMulCache k)
    (Std.Array (Std.Array U8 384#usize) k)

/-- A set's `impl Params`, with its `impl Vector for [Poly; k]`: the constants
and its types' impls. Its methods, which no `_mitigated` function reaches, are
`params`'. -/
def mid.mlkem.base (X : Type) (k eta1 du dv m ek ct dk : Usize) : mid.mlkem.SetParams X k m ek ct dk where
  K := ok k
  ETA1 := ok eta1
  DU := ok du
  DV := ok dv
  corefmtDebugInst := mid.mlkem.debug _
  corepanicunwind_safeUnwindSafeInst := {}
  corepanicunwind_safeRefUnwindSafeInst := {}
  VectorInst :=
    { FixedArraySelfMlkemPolyInst := mid.mlkem.FixedArray.array _ _
      FixedArraySelf_MulCacheMlkemMulCacheInst := mid.mlkem.FixedArray.array _ _
      FixedArraySelf_EncodedArrayU8384Inst := mid.mlkem.FixedArray.array _ _ }
  FixedArraySelf_MatrixMlkemPolyInst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_EncapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_CiphertextBytesU8Inst := mid.mlkem.FixedArray.array _ _
  FixedArraySelf_DecapKeyBytesU8Inst := mid.mlkem.FixedArray.array _ _
  keygen _ _ := fail .panic
  decaps _ _ _ _ := fail .panic
  parse _ _ := fail .panic
  parse_decap_key _ _ := fail .panic
  encaps _ _ _ := fail .panic

/-- `base` with `algorithms!`'s methods. -/
def mid.mlkem.params {X : Type} {k m ek ct dk : Usize} (base : mid.mlkem.SetParams X k m ek ct dk) :
    mid.mlkem.SetParams X k m ek ct dk :=
  { base with
    keygen := fun _ seed => mid.mlkem.DecapKey.keygen_mitigated base seed
    decaps := fun _ key ek c => mid.mlkem.DecapKey.decaps_mitigated base key ek c
    parse := fun _ input => mid.mlkem.EncapKey.parse_mitigated base input
    parse_decap_key := fun _ dk => mid.mlkem.DecapKey.parse_mitigated base dk
    encaps := fun _ key m => mid.mlkem.EncapKey.encaps_mitigated base key m }

/-- ML-KEM-512's marker type, `mid::mlkem::MlKem512`, an empty enum. -/
inductive mid.mlkem.MlKem512 : Type

/-- ML-KEM-768's marker type, `mid::mlkem::MlKem768`, an empty enum. -/
inductive mid.mlkem.MlKem768 : Type

/-- ML-KEM-1024's marker type, `mid::mlkem::MlKem1024`, an empty enum. -/
inductive mid.mlkem.MlKem1024 : Type

def mid.mlkem.MlKem512.base :=
  mid.mlkem.base mid.mlkem.MlKem512 2#usize 3#usize 10#usize 4#usize 4#usize 800#usize 768#usize 1632#usize
def mid.mlkem.MlKem768.base :=
  mid.mlkem.base mid.mlkem.MlKem768 3#usize 2#usize 10#usize 4#usize 9#usize 1184#usize 1088#usize 2400#usize
def mid.mlkem.MlKem1024.base :=
  mid.mlkem.base mid.mlkem.MlKem1024 4#usize 2#usize 11#usize 5#usize 16#usize 1568#usize 1568#usize 3168#usize

/-- `impl Params for MlKem512`. -/
def mid.mlkem.MlKem512.params := mid.mlkem.params mid.mlkem.MlKem512.base
/-- `impl Params for MlKem768`. -/
def mid.mlkem.MlKem768.params := mid.mlkem.params mid.mlkem.MlKem768.base
/-- `impl Params for MlKem1024`. -/
def mid.mlkem.MlKem1024.params := mid.mlkem.params mid.mlkem.MlKem1024.base

/-! ## `high::kem`'s `Algorithm` -/

/-- An `impl Algorithm` with the types it is at, which the translation takes
one by one. -/
structure high.kem.Impl where
  {Self DecapKey EncapKey Ciphertext SharedSecret Seed : Type}
  inst : high.kem.Algorithm Self DecapKey EncapKey Ciphertext SharedSecret Seed

/-- `DecapsulationKey<A>`. -/
abbrev high.kem.Impl.DecapsulationKey (A : high.kem.Impl) :=
  high.kem.DecapsulationKey A.Self A.DecapKey A.EncapKey A.Ciphertext A.SharedSecret A.Seed

/-- `EncapsulationKey<A>`. -/
abbrev high.kem.Impl.EncapsulationKey (A : high.kem.Impl) :=
  high.kem.EncapsulationKey A.Self A.DecapKey A.EncapKey A.Ciphertext A.SharedSecret A.Seed

/-- `impl<T> Plain for T`, whose marker supertraits hold nothing. -/
def high.kem.Plain.all (T : Type) : high.kem.Plain T := ⟨{}, {}⟩

/-- `impl<P: Params> Algorithm for P`. Reducible, so that the API's types,
which name the impl's, unify with the `Params` impl's. -/
@[reducible] def high.kem.mlkem {X Vec Mat Ek Ct Dk Cache Enc : Type}
    (P : mid.mlkem.Params X Vec Mat Ek Ct Dk Cache Enc) : high.kem.Impl where
  Self := X
  DecapKey := mid.mlkem.DecapKey X Vec Mat Ek Ct Dk Cache Enc
  EncapKey := mid.mlkem.EncapKey X Vec Mat Ek Ct Dk Cache Enc
  Ciphertext := mid.mlkem.Ciphertext X Vec Mat Ek Ct Dk Cache Enc
  SharedSecret := mid.mlkem.SharedSecret
  Seed := Std.Array U8 64#usize
  inst := {
    sealedSealedInst := {}
    corefmtDebugInst := P.corefmtDebugInst
    PlainInst := high.kem.Plain.all _
    PlainDecapKeyInst := high.kem.Plain.all _
    PlainEncapKeyInst := high.kem.Plain.all _
    corecloneCloneEncapKeyInst :=
      { clone := mid.mlkem.EncapKey.Insts.CoreCloneClone.clone P
        clone_from := fun _ a => mid.mlkem.EncapKey.Insts.CoreCloneClone.clone P a }
    PlainCiphertextInst := high.kem.Plain.all _
    corecloneCloneCiphertextInst := P.FixedArraySelf_CiphertextBytesU8Inst.corecloneCloneInst
    corefmtDebugCiphertextInst := P.FixedArraySelf_CiphertextBytesU8Inst.corefmtDebugInst
    coreconvertAsRefSelf_CiphertextSliceU8Inst := mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8 P
    PlainSharedSecretInst := high.kem.Plain.all _
    coreconvertAsRefSelf_SharedSecretArrayU832Inst := mid.mlkem.SharedSecret.Insts.CoreConvertAsRefArrayU832
    midmlkemFixedArraySelf_SeedU8Inst := mid.mlkem.FixedArray.array U8 64#usize
    generate _ := mid.mlkem.DecapKey.generate P
    from_seed _ := mid.mlkem.DecapKey.from_seed P
    public_key _ := mid.mlkem.DecapKey.split_encapsulation_key P
    decapsulate _ := mid.mlkem.DecapKey.decaps_with P
    parse_encapsulation_key _ bytes := do
      let o ← P.FixedArraySelf_EncapKeyBytesU8Inst.from_slice bytes
      match o with
      | none => do
        let e ← error.Error.Insts.CoreConvertFromKeyFormatError.from .WrongLength
        ok (.Err e)
      | some b => mid.mlkem.EncapKey.from_bytes P b
    encapsulation_key_bytes _ key := do
      let b ← mid.mlkem.EncapKey.as_bytes P key
      P.FixedArraySelf_EncapKeyBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref b
    encapsulate _ := mid.mlkem.EncapKey.encaps P
    parse_ciphertext _ := mid.mlkem.Ciphertext.from_slice P
    free_decoded _ := mid.mlkem.EncapKey.free_decoded P }

/-- `impl<P: Params> MlKem for P`. -/
@[reducible] def high.kem.mlkemSet {X Vec Mat Ek Ct Dk Cache Enc : Type}
    (P : mid.mlkem.Params X Vec Mat Ek Ct Dk Cache Enc) :
    high.kem.MlKem X Vec Mat Ek Ct Dk Cache Enc (Std.Array U8 64#usize) where
  midmlkemParamsInst := P
  AlgorithmSelfDecapKeyEncapKeyCiphertextSharedSecretSelf_Clause1_SeedInst := (high.kem.mlkem P).inst

/-- `DecapsulationKey::new`, which Aeneas names after its type arguments. -/
abbrev high.kem.DecapsulationKey.new := @high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new

/-- `DecapsulationKey::to_bytes`, named likewise. -/
abbrev high.kem.DecapsulationKey.to_bytes := @high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.to_bytes

/-! ## Running the translation's `?` -/

theorem high.kem.from_same (e : error.Error) : core.convert.From.from (core.convert.FromSame error.Error) e = ok e := rfl
theorem high.kem.from_key_format (e : error.KeyFormatError) :
    core.convert.From.from error.Error.Insts.CoreConvertFromKeyFormatError e = ok (.KeyRejected e) := rfl

/-- Runs `?`, `ok_or`, and `map` on an outcome whose constructor is known, as
the translation spells them out. `-proj` keeps an `Impl`'s `inst`, which theorems
name, from unfolding to its fields. -/
macro "run_try" : tactic => `(tactic| simp -proj only [core.option.Option.ok_or, core.option.Option.map,
  core.option.Option.Insts.CoreOpsTry_traitTry.branch,
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
  core.result.Result.map, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, high.kem.from_same,
  high.kem.from_key_format, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, bind_tc_ok])

end rind.x86_64
