module
public import Rind.X86_64.MlKemDecapKey
public import Rind.X86_64.KemModel
public import Rind.X86_64.S2nBignum
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem

/-!
# ML-KEM's API on x86_64

`high::kem`'s ML-KEM methods for each parameter set `ps`, as
`Rind.X86_64.KemModel` models them and `impl Params for MlKem512`,
`MlKem768`, and `MlKem1024` (`params ps`), over the entry points
`Rind.X86_64.MlKemKem` and `Rind.X86_64.MlKemDecapKey` prove, where rind's
arithmetic runs, on a CPU whose routines `Simd` names, and, for ML-KEM-768,
where pyca/verified-garbage's routines run: key generation and decapsulation
on every CPU whose check for VG's `KeyPair` returns (`VgKeyPairChecks`, which
holds outright for ML-KEM-512 and ML-KEM-1024, the sets VG does not handle),
and the encapsulation key check and encapsulation on every CPU, through VG's
where they run. `admin/prove` writes each target's copy from x86_64's.

A key `DecapsulationKey::from_seed`, `generate`, or `new` returns holds the
FIPS 203 decapsulation key `D` it encodes (`KeyHolds`): its fields, its
encapsulation key's hash and decoded form, and the public key `public_key`
returns, which holds its decoded form only where VG's encapsulation does not
run (`EkHas`), so `decapsulate` is Algorithm 21's `ML-KEM.Decaps` on `D` for every
ciphertext (`decapsulate_fips`). A key VG's key generation made holds no
decoded form either: `decapsulate` runs VG's decapsulation on its encoding. `EncapsulationKey::new`, `encapsulate`, and
`Message::encapsulate` are FIPS 203's encapsulation key check and
`ML-KEM.Encaps_internal`; a key `EncapsulationKey::new` parsed with VG's
check holds neither its hash nor its decoded form, since VG's encapsulation
hashes the key itself. Each theorem refuses invalid inputs before sampling
unconditionally. When sampling is needed, the operation returns FIPS 203's
result exactly when `SampleNTT` finishes on every matrix input. Otherwise it
diverges without failing or panicking, including when VG reports its bound
and rind falls back to its own arithmetic. The entry guards need `Runs`,
SHA-3 `RunsSha3`, and `public_key`'s check for VG's encapsulation
`VgEncapsChecks`. Each, like `Simd` and `VgKeyPairChecks`, reads only the CPU.
-/

namespace rind.x86_64

namespace MlKemApi

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemCbd (toVec_toList)
open MlKemSample (toVec_congr)
open scoped Spec.Notations

/-! ## `impl Params for MlKem512`, `MlKem768`, and `MlKem1024` -/

/-- Each parameter set's marker type, such as `mid::mlkem::MlKem768`. -/
def Marker : ParameterSet → Type
  | .ML_KEM_512 => mid.mlkem.MlKem512
  | .ML_KEM_768 => mid.mlkem.MlKem768
  | .ML_KEM_1024 => mid.mlkem.MlKem1024

/-- Each `impl Params`' constants and its types' impls, such as `MlKem768.base`. -/
def base : (ps : ParameterSet) → Params ps (Marker ps)
  | .ML_KEM_512 => mid.mlkem.MlKem512.base
  | .ML_KEM_768 => mid.mlkem.MlKem768.base
  | .ML_KEM_1024 => mid.mlkem.MlKem1024.base

/-- Each `impl Params`, such as `MlKem768.params`. -/
def params : (ps : ParameterSet) → Params ps (Marker ps)
  | .ML_KEM_512 => mid.mlkem.MlKem512.params
  | .ML_KEM_768 => mid.mlkem.MlKem768.params
  | .ML_KEM_1024 => mid.mlkem.MlKem1024.params

/-- Each parameter set's `impl Algorithm`. -/
abbrev alg (ps : ParameterSet) : high.kem.Impl := high.kem.mlkem (params ps)

/-! A statement that took its types from `alg` would name all the code the impl
holds wherever it mentions a key, so each names them outright. -/

/-- `alg ps`'s impl. -/
abbrev inst (ps : ParameterSet) : high.kem.Algorithm (Marker ps) (DecapKey ps (Marker ps))
    (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize) := (alg ps).inst

/-- `DecapsulationKey<A>` at `alg ps`. -/
abbrev DecapsulationKey (ps : ParameterSet) := high.kem.DecapsulationKey (Marker ps) (DecapKey ps (Marker ps))
  (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize)

/-- `EncapsulationKey<A>` at `alg ps`. -/
abbrev EncapsulationKey (ps : ParameterSet) := high.kem.EncapsulationKey (Marker ps) (DecapKey ps (Marker ps))
  (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize)

/-! Each method of `params ps` calls its `_mitigated` function at `base ps`. -/

theorem params_keygen (ps : ParameterSet) (seed : Std.Array U8 64#usize) :
    (params ps).keygen () seed = mid.mlkem.DecapKey.keygen_mitigated (base ps) seed := by
  cases ps <;> rfl

theorem params_decaps (ps : ParameterSet) (key : DecapKey ps (Marker ps)) (ek : EncapKey ps (Marker ps))
    (c : CtBytes ps) :
    (params ps).decaps () key ek c = mid.mlkem.DecapKey.decaps_mitigated (base ps) key ek c := by
  cases ps <;> rfl

theorem params_parse (ps : ParameterSet) (input : EkBytes ps) :
    (params ps).parse () input = mid.mlkem.EncapKey.parse_mitigated (base ps) input := by
  cases ps <;> rfl

theorem params_parse_decap_key (ps : ParameterSet) (dk : DkBytes ps) :
    (params ps).parse_decap_key () dk = mid.mlkem.DecapKey.parse_mitigated (base ps) dk := by
  cases ps <;> rfl

theorem params_encaps (ps : ParameterSet) (key : EncapKey ps (Marker ps)) (m : mid.mlkem.Message) :
    (params ps).encaps () key m = mid.mlkem.EncapKey.encaps_mitigated (base ps) key m := by
  cases ps <;> rfl

/-! Each byte array's impl, which rewriting `alg` itself would leave
ill-typed: the API's types name `alg`'s. -/

theorem params_ek (ps : ParameterSet) :
    (params ps).FixedArraySelf_EncapKeyBytesU8Inst = mid.mlkem.FixedArray.array U8 (ekU ps) := by
  cases ps <;> rfl

theorem params_ct (ps : ParameterSet) :
    (params ps).FixedArraySelf_CiphertextBytesU8Inst = mid.mlkem.FixedArray.array U8 (ctU ps) := by
  cases ps <;> rfl

theorem params_dk (ps : ParameterSet) :
    (params ps).FixedArraySelf_DecapKeyBytesU8Inst = mid.mlkem.FixedArray.array U8 (dkU ps) := by
  cases ps <;> rfl

theorem isArray (T : Type) (L : Usize) : IsArray (mid.mlkem.FixedArray.array T L) where
  as_ref := rfl
  as_mut := rfl
  filled _ := rfl
  clone _ := rfl
  from_slice s h := by simp [mid.mlkem.FixedArray.array, h]; rfl

/-- `<[T; L]>::from_slice` takes exactly `L` elements. -/
theorem array_from_slice (T : Type) (L : Usize) (s : Slice T) :
    (mid.mlkem.FixedArray.array T L).from_slice s =
      if h : s.length = L.val then ok (some (Std.Array.make L s.val h)) else ok none := rfl

/-- Each `impl Params`' constants and impls are its parameter set's. -/
theorem base_set (ps : ParameterSet) : IsSet ps (base ps) := by
  cases ps <;>
    exact ⟨rfl, rfl, rfl, rfl, isArray _ _, isArray _ _, isArray _ _, isArray _ _, isArray _ _, isArray _ _,
      isArray _ _⟩

/-- So are `params`', which differ from `base`'s only in their methods. -/
theorem params_set (ps : ParameterSet) : IsSet ps (params ps) := by
  cases ps <;>
    exact ⟨rfl, rfl, rfl, rfl, isArray _ _, isArray _ _, isArray _ _, isArray _ _, isArray _ _, isArray _ _,
      isArray _ _⟩

theorem alg_SeedInst (ps : ParameterSet) :
    (inst ps).midmlkemFixedArraySelf_SeedU8Inst = mid.mlkem.FixedArray.array U8 64#usize := rfl
theorem alg_generate (ps : ParameterSet) :
    (inst ps).generate () = mid.mlkem.DecapKey.generate (params ps) := rfl
theorem alg_from_seed (ps : ParameterSet) :
    (inst ps).from_seed () = mid.mlkem.DecapKey.from_seed (params ps) := rfl
theorem alg_public_key (ps : ParameterSet) :
    (inst ps).public_key () = mid.mlkem.DecapKey.split_encapsulation_key (params ps) := rfl
theorem alg_decapsulate (ps : ParameterSet) :
    (inst ps).decapsulate () = mid.mlkem.DecapKey.decaps_with (params ps) := rfl
theorem alg_encapsulate (ps : ParameterSet) :
    (inst ps).encapsulate () = mid.mlkem.EncapKey.encaps (params ps) := rfl
theorem alg_ciphertext_as_ref (ps : ParameterSet) :
    (inst ps).coreconvertAsRefSelf_CiphertextSliceU8Inst.as_ref =
      mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref (params ps) := rfl
theorem alg_parse_ciphertext (ps : ParameterSet) :
    (inst ps).parse_ciphertext () = mid.mlkem.Ciphertext.from_slice (params ps) := rfl
theorem alg_shared_secret_as_ref (ps : ParameterSet) (s : mid.mlkem.SharedSecret) :
    (inst ps).coreconvertAsRefSelf_SharedSecretArrayU832Inst.as_ref s = ok s := rfl
theorem alg_encapsulation_key_bytes (ps : ParameterSet) (ek : EncapKey ps (Marker ps)) :
    (inst ps).encapsulation_key_bytes () ek = Array.Insts.CoreConvertAsRefSlice.as_ref ek.bytes := by
  simp only [mid.mlkem.EncapKey.as_bytes, bind_ok]
  show (params ps).FixedArraySelf_EncapKeyBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref ek.bytes = _
  rw [(params_set ps).ek.as_ref]

/-! ## pyca/verified-garbage -/

/-- pyca/verified-garbage's check for its key generation and decapsulation,
which reads only the CPU, returns, where it runs at all: for ML-KEM-768,
whose `vg_key_pair` is `KeyPair::check`. -/
def VgKeyPairChecks (ps : ParameterSet) : Prop := KeyPairProbe (k ps)

theorem vg_key_pair_checks (ps : ParameterSet) (hkc : VgKeyPairChecks ps) :
    ∃ o, mid.mlkem.vg_key_pair (base ps) = ok o := by
  unfold mid.mlkem.vg_key_pair
  simp only [(base_set _).K, bind_ok]
  rcases ps
  · exact ⟨none, rfl⟩
  · exact keyPair_check hkc
  · exact ⟨none, rfl⟩

/-! ## The keys' invariants -/

/-- The API's decapsulation key `sk` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkHolds`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds, with the
decoded form, if either holds one, that decapsulation reads. -/
structure KeyHolds (ps : ParameterSet) (sk : DecapsulationKey ps) (D : 𝔹 (768 * k ps + 96)) :
    Prop where
  key : DkHolds ps sk.key D
  check : Decaps.KeyCheck ps D = true
  «public» : EkHas ps sk.public.key (dkEk ps D)

/-! ## The public key -/

/-- `DecapKey::encapsulation_key` returns the key's encapsulation key, with
its decoded form or, where VG encapsulates, without. -/
theorem encapsulation_key_has (h : Runs) (ps : ParameterSet) (hv : VgEncapsChecks ps) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (E : 𝔹 (384 * k ps + 32))
    (he : EkHas ps key.ek_pke E) :
    mid.mlkem.DecapKey.encapsulation_key P key ⦃ ek => EkHas ps ek E ⦄ := by
  obtain ⟨o, hvg⟩ := vg_encaps_checks ps hv P hP
  unfold mid.mlkem.DecapKey.encapsulation_key
  step with new_public_spec h
  simp only [hvg, bind_ok]
  cases o with
  | some _ =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨he.bytes, he.h_ek, fun D hD => by cases hD⟩
  | none =>
    simp only [mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok]
    cases hd : key.ek_pke.decoded with
    | none =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, fun D hD => by cases hD⟩
    | some D =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone ps P hP,
        bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, fun D' hD' => by cases hD'; exact he.decoded D hd⟩

/-- `DecapKey::split_encapsulation_key` of a key holding `D` returns the
encapsulation key `D` holds and the key, still holding `D`: where VG
encapsulates, the key unchanged and an encapsulation key without its decoded
form, and otherwise with the key's decoded form moved to the encapsulation
key, so that one of the two holds it if the key did. -/
theorem split_encapsulation_key_has (h : Runs) (ps : ParameterSet) (hv : VgEncapsChecks ps) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (D : 𝔹 (768 * k ps + 96))
    (hk : DkHolds ps key D) :
    mid.mlkem.DecapKey.split_encapsulation_key P key ⦃ r =>
      EkHas ps r.1 (dkEk ps D) ∧ DkHolds ps r.2 D ∧
        (key.ek_pke.decoded.isSome → r.2.ek_pke.decoded.isSome ∨ r.1.decoded.isSome) ⦄ := by
  obtain ⟨o, hvg⟩ := vg_encaps_checks ps hv P hP
  unfold mid.mlkem.DecapKey.split_encapsulation_key
  step with new_public_spec h
  simp only [hvg, bind_ok]
  cases o with
  | some _ =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨⟨hk.ek.bytes, hk.ek.h_ek, fun D hD => by cases hD⟩, hk, Or.inl⟩
  | none =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨⟨hk.ek.bytes, hk.ek.h_ek, hk.ek.decoded⟩, ⟨hk.bytes, hk.ek.bytes, hk.ek.h_ek, fun D hD => by cases hD⟩,
      Or.inr⟩

theorem from_parts_spec (h : Runs) (ps : ParameterSet) (hv : VgEncapsChecks ps) (key : DecapKey ps (Marker ps))
    (D : 𝔹 (768 * k ps + 96)) (hk : DkHolds ps key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts (inst ps) key seed ⦃ sk =>
      DkHolds ps sk.key D ∧ EkHas ps sk.public.key (dkEk ps D) ∧
        (key.ek_pke.decoded.isSome → sk.key.ek_pke.decoded.isSome ∨ sk.public.key.decoded.isSome) ∧
        sk.seed.held = (if seed.isSome then 1#u64 else 0#u64) ∧ ∀ s, seed = some s → sk.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [alg_public_key]
  step with split_encapsulation_key_has h ps hv (params ps) (params_set ps) key D hk
    as ⟨pk, key', hek, hdk, hdec⟩
  cases seed with
  | none =>
    simp [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from,
      core.option.Option.unwrap_or_else,
      high.kem.DecapsulationKey.from_parts.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Seed.call_once,
      mid.mlkem.FixedArray.array, hek, hdk]
    exact hdec
  | some s =>
    simp [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from,
      core.option.Option.unwrap_or_else, hek, hdk]
    exact hdec

/-- `EncapsulationKey::as_ref` of a key holding `E` is `E`'s bytes. -/
theorem encapsulation_key_as_ref_spec (ps : ParameterSet) (ek : EncapsulationKey ps)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E) :
    high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) ek ⦃ s =>
      ∃ hs : s.length = 384 * k ps + 32, toVec _ s.val hs = E ⦄ := by
  unfold high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [alg_encapsulation_key_bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref]
  apply (WP.spec_ok _).2
  exact ⟨by simp [Slice.length, ek_length ps ek.key.bytes], by rw [← he.bytes]; exact toVec_congr _ _ _ _ _ (by simp)⟩

/-! ## Key generation -/

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`. -/
theorem keygen_internal_fips (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (seed : Std.Array U8 64#usize) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_internal (params ps) seed ⦃ key =>
        DkHolds ps key (KeyGen_internal ps (seedD seed) (seedZ seed)).2 ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_internal (params ps) seed ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.keygen_internal
    rw [params_keygen]
    apply WP.spec_mono ((keygen_mitigated_fips hs h3 ps h8x _ (base_set ps) (vg_key_pair_checks ps hkc) seed).1 hH)
    rintro key ⟨hek, hdk, hk⟩
    obtain ⟨hdkEk, -⟩ := keygen_dkEk ps (seedD seed) (seedZ seed)
    exact ⟨hdk, by rw [hdkEk, ← hek]; exact hk⟩
  · intro hn
    unfold mid.mlkem.DecapKey.keygen_internal
    rw [params_keygen]
    exact (keygen_mitigated_fips hs h3 ps h8x _ (base_set ps) (vg_key_pair_checks ps hkc) seed).2 hn

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes
before sampling, and from `d ‖ z` returns a key holding
`ML-KEM.KeyGen_internal(d, z)`'s decapsulation key, whose public key holds its
encapsulation key, and the seed, which `to_seed` returns, when `SampleNTT`
finishes on each matrix input. It diverges without failing or panicking
otherwise. -/
theorem from_seed_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps) (seed : Slice U8) :
    ((∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.from_seed (inst ps) seed ⦃ r =>
        if seed.length = 64 then ∃ sk, r = .Ok sk ∧ sk.seed.bytes.val = seed.val ∧ sk.seed.held = 1#u64 ∧
            KeyHolds ps sk (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).2 ∧
            toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
              (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).1
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (∀ s : Std.Array U8 64#usize, s.val = seed.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.from_seed (inst ps) seed ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.from_seed
    by_cases hl : seed.length = 64
    · rw [alg_SeedInst, array_from_slice]
      simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
      run_try
      rw [alg_from_seed]
      unfold mid.mlkem.DecapKey.from_seed
      step with new_secret_spec h
      set s := Std.Array.make 64#usize seed.val hl
      step with (keygen_internal_fips hs h3 ps h8x hkc s).1
        (hH s (Std.Array.make_val _ _ _)) as ⟨key, hkey⟩
      refine WP.spec_bind (from_parts_spec h ps hv key _ hkey (some s)) ?_
      rintro sk ⟨hk1, hk2, -, hk3, hk4⟩
      have hb : sk.seed.bytes = s := hk4 s rfl
      obtain ⟨hdkEk, hc⟩ := keygen_dkEk ps (seedD s) (seedZ s)
      refine (WP.spec_ok _).2 ⟨sk, rfl, by rw [hb]; exact Std.Array.make_val _ _ _, by simpa using hk3, ?_, ?_⟩
      · rw [hb]
        exact ⟨hk1, hc, hk2⟩
      · rw [hb, ← hdkEk]
        exact hk2.bytes
    · rw [alg_SeedInst, array_from_slice]
      simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro s hsval hn
    have hl : seed.length = 64 := by show seed.val.length = 64; rw [← hsval]; exact s.property
    unfold high.kem.DecapsulationKey.from_seed
    rw [alg_SeedInst, array_from_slice]
    simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    run_try
    rw [alg_from_seed]
    unfold mid.mlkem.DecapKey.from_seed
    step with new_secret_spec h
    set s' := Std.Array.make 64#usize seed.val hl
    have hsd : seedD s' = seedD s := toVec_congr _ _ _ _ _ (by simp [sub, s', Std.Array.make_val, hsval])
    step with (keygen_internal_fips hs h3 ps h8x hkc s').2
      (by rw [hsd]; exact hn)

/-- `DecapKey::generate`: for the 64 bytes the system random source drew,
`keygen_internal` of them, and the seed; a failed draw is refused before
sampling. -/
theorem decap_key_generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hkc : VgKeyPairChecks ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.generate (params ps) ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ key s, res = core.result.Result.Ok (key, s) ∧ s.val = out.val ∧
            DkHolds ps key (KeyGen_internal ps (seedD s) (seedZ s)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () →
      ∀ s : Std.Array U8 64#usize, s.val = out.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.generate (params ps) ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.generate
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    rcases r with _ | err
    · run_try
      set s := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
      have hval : s.val = out.val := Std.Array.from_slice_val _ _ hout
      step with (keygen_internal_fips hs h3 ps h8x hkc s).1 (hH rfl s hval) as ⟨key, hkey⟩
      exact ⟨key, s, rfl, hval, hkey⟩
    · run_try
      simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  · intro hr s hsval hn
    subst hr
    unfold mid.mlkem.DecapKey.generate
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    run_try
    set s' := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
    have hval : s'.val = out.val := Std.Array.from_slice_val _ _ hout
    have hsd : seedD s' = seedD s := toVec_congr _ _ _ _ _ (by simp [sub, hval, hsval])
    step with (keygen_internal_fips hs h3 ps h8x hkc s').2 (by rw [hsd]; exact hn)

/-- `DecapsulationKey::generate`: for the 64 bytes the system random source
drew, the key `from_seed` returns from them; a failed draw is refused before
sampling. The draw itself is outside the functional spec. -/
theorem generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkc : VgKeyPairChecks ps) (hv : VgEncapsChecks ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.generate (inst ps) ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ sk, res = core.result.Result.Ok sk ∧ sk.seed.bytes.val = out.val ∧ sk.seed.held = 1#u64 ∧
            KeyHolds ps sk (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).2 ∧
            toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
              (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).1
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () →
      ∀ s : Std.Array U8 64#usize, s.val = out.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.generate (inst ps) ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.generate
    rw [alg_generate]
    step with (decap_key_generate_fips h hs h3 ps h8x hkc r out hout hfill).1 hH as ⟨res, hres⟩
    rcases r with _ | err
    · obtain ⟨key, s, rfl, hval, hkey⟩ := hres
      run_try
      refine WP.spec_bind (from_parts_spec h ps hv key _ hkey (some s)) ?_
      rintro sk ⟨hk1, hk2, -, hk3, hk4⟩
      have hb : sk.seed.bytes = s := hk4 s rfl
      obtain ⟨hdkEk, hc⟩ := keygen_dkEk ps (seedD s) (seedZ s)
      refine (WP.spec_ok _).2 ⟨sk, rfl, by rw [hb, hval], by simpa using hk3, ?_, ?_⟩
      · rw [hb]
        exact ⟨hk1, hc, hk2⟩
      · rw [hb, ← hdkEk]
        exact hk2.bytes
    · subst hres
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hr s hsval hn
    unfold high.kem.DecapsulationKey.generate
    rw [alg_generate]
    exact WP.dspec_bind ((decap_key_generate_fips h hs h3 ps h8x hkc r out hout hfill).2 hr s hsval hn)
      (fun _ h => h.elim)

/-- `DecapsulationKey::to_seed` returns the seed the key holds, if it holds
one. -/
theorem to_seed_spec (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (ps : ParameterSet) (sk : DecapsulationKey ps) :
    high.kem.DecapsulationKey.to_seed (inst ps) sk ⦃ o =>
      o = if sk.seed.held = 0#u64 then none else some sk.seed.bytes ⦄ := by
  unfold high.kem.DecapsulationKey.to_seed
  split
  · simp_all
  · rename_i hne
    step with new_secret_spec h
    simp only [held, mid.mlkem.FixedArray.array, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-! ## Decapsulation -/

/-- `DecapsulationKey::decapsulate` of a key holding `D` is Algorithm 21's
`ML-KEM.Decaps(D, c)` for every ciphertext `c`, implicit rejection included;
where neither the key nor its public key holds the decoded form, it
diverges without failing or panicking unless
`SampleNTT` finishes on each matrix input. -/
theorem decapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : DecapsulationKey ps)
    (hkc : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → VgKeyPairChecks ps)
    -- BEGIN x86_64
    (h8x : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → Probes8x (k ps))
    -- END x86_64
    (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) (c : CtBytes ps) :
    ((sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.decapsulate (inst ps) sk c ⦃ ss =>
        Decaps ps D (toVec _ c.val (ct_length ps c)) = some (toVec 32 ss.val ss.property) ⦄) ∧
    (sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.decapsulate (inst ps) sk c ⦃ _ => False ⦄div) := by
  have hs := decaps_split_fips hs h3 ps _ (base_set ps) sk.key sk.public.key
    (fun hd he => vg_key_pair_checks ps (hkc hd he)) h8x D hk.check hk.key hk.public c
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.decapsulate
    rw [alg_decapsulate]
    unfold mid.mlkem.DecapKey.decaps_with
    step with new_secret_spec h
    rw [params_decaps]
    step with hs.1 hH as ⟨ss, hss⟩
    exact hss.symm
  · intro hd he hn
    unfold high.kem.DecapsulationKey.decapsulate
    rw [alg_decapsulate]
    unfold mid.mlkem.DecapKey.decaps_with
    step with new_secret_spec h
    rw [params_decaps]
    step with hs.2 hd he hn

/-- `DecapsulationKey::public_key` returns the key's public key. -/
theorem public_key_spec (ps : ParameterSet) (sk : DecapsulationKey ps) :
    high.kem.DecapsulationKey.public_key (inst ps) sk = ok sk.public := rfl

/-! ## FIPS 203's expanded decapsulation key -/

/-- `DecapsulationKey::new` refuses an encoding of any length but
`768 k + 96` bytes or failing `Accepted` (FIPS 203's decapsulation input check,
its encapsulation key check on the `ek` the encoding holds, and the same modulus
check on `dkPKE`, exactly what `DecapKey::parse` checks) before sampling, and
otherwise returns a key holding the encoding, no seed, and its encapsulation
key's decoded form, in the key or its public key, when `SampleNTT` finishes on
each matrix input, diverging without failing or panicking otherwise. That
second case negates the first's condition whole: `Accepted` as a premise of its
own would count as an open assumption. -/
theorem new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hv : VgEncapsChecks ps) (bytes : Slice U8) :
    ((∀ hl : bytes.length = 768 * k ps + 96, Accepted ps (toVec _ bytes.val hl) →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ bytes.val hl)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.new (high.kem.mlkemSet (params ps)) bytes ⦃ r =>
        if hl : bytes.length = 768 * k ps + 96 then
          match r with
          | .Ok sk => Accepted ps (toVec _ bytes.val hl) ∧ KeyHolds ps sk (toVec _ bytes.val hl) ∧
              sk.seed.held = 0#u64 ∧ (sk.key.ek_pke.decoded.isSome ∨ sk.public.key.decoded.isSome)
          | .Err _ => ¬ Accepted ps (toVec _ bytes.val hl)
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (¬ (∀ hl : bytes.length = 768 * k ps + 96, Accepted ps (toVec _ bytes.val hl) →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ bytes.val hl)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.new (high.kem.mlkemSet (params ps)) bytes ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.new
      high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new
    rw [params_dk]
    by_cases hl : bytes.length = 768 * k ps + 96
    · have hl' : bytes.length = (dkU ps).val := by rw [hl, dkU_val]
      simp only [mid.mlkem.FixedArray.array, hl', dkU_val, ↓reduceDIte, bind_ok]
      run_try
      set dk := Std.Array.make (dkU ps) bytes.val hl'
      unfold mid.mlkem.DecapKey.parse
      step with new_secret_spec h
      rw [params_parse_decap_key]
      have hdk : toVec _ dk.val (dk_length ps dk) = toVec _ bytes.val hl :=
        toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
      step with (MlKemDecapKey.parse_mitigated_fips hs h3 ps h8x _ (base_set ps) dk).1
        (by rw [hdk]; exact hH hl) as ⟨r, hr⟩
      rw [hdk] at hr
      cases r with
      | Err e => run_try; exact (WP.spec_ok _).2 hr
      | Ok key =>
        obtain ⟨hacc, hkey, hdec⟩ := hr
        run_try
        simp only [high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new.closure.Insts.CoreOpsFunctionFnOnceTupleDecapKeyDecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.call_once]
        refine WP.spec_bind (from_parts_spec h ps hv key _ hkey none) ?_
        rintro sk ⟨hk1, hk2, hk3, hk4, -⟩
        exact (WP.spec_ok _).2 ⟨hacc, ⟨hk1, hacc.1, hk2⟩, by simpa using hk4, hk3 hdec⟩
    · have hl' : ¬ bytes.length = (dkU ps).val := by rw [dkU_val]; exact hl
      simp only [mid.mlkem.FixedArray.array, hl', hl, ↓reduceDIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hH
    obtain ⟨hl, hn⟩ := not_forall.1 hH
    obtain ⟨hacc, hn⟩ := Classical.not_imp.1 hn
    unfold high.kem.DecapsulationKey.new
      high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new
    rw [params_dk]
    have hl' : bytes.length = (dkU ps).val := by rw [hl, dkU_val]
    simp only [mid.mlkem.FixedArray.array, hl', dkU_val, ↓reduceDIte, bind_ok]
    run_try
    set dk := Std.Array.make (dkU ps) bytes.val hl'
    unfold mid.mlkem.DecapKey.parse
    step with new_secret_spec h
    rw [params_parse_decap_key]
    have hdk : toVec _ dk.val (dk_length ps dk) = toVec _ bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with (MlKemDecapKey.parse_mitigated_fips hs h3 ps h8x _ (base_set ps) dk).2
      (by rw [hdk]; exact hacc) (by rw [hdk]; exact hn)

/-- `DecapsulationKey::to_bytes` of a key holding `D` writes `D`. -/
theorem to_bytes_spec (h : Runs) (ps : ParameterSet) (sk : DecapsulationKey ps)
    (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) :
    high.kem.DecapsulationKey.to_bytes (high.kem.mlkemSet (params ps)) sk ⦃ b => toVec _ b.val (dk_length ps b) = D ⦄ := by
  unfold high.kem.DecapsulationKey.to_bytes
    high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.to_bytes
    mid.mlkem.DecapKey.as_bytes
  step with new_secret_spec h
  step with encode_spec ps _ (params_set ps) sk.key as ⟨b, hb⟩
  rw [hb]
  exact hk.key.bytes

/-! ## Encapsulation -/

/-- `EncapsulationKey::new` refuses a key of any length but `384 k + 32`
bytes or failing FIPS 203's encapsulation key check before sampling; otherwise
it returns a key holding them (unconditionally where VG's check runs, and
exactly when `SampleNTT` finishes on each matrix input where rind's arithmetic
runs, diverging without failing or panicking otherwise). -/
theorem encapsulation_key_new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps) (bytes : Slice U8) :
    ((NoVgEncaps ps → ∀ hl : bytes.length = 384 * k ps + 32,
        Encaps.KeyCheck ps (toVec _ bytes.val hl) = true → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ bytes.val hl) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.new (inst ps) bytes ⦃ r =>
        if hl : bytes.length = 384 * k ps + 32 then
          match r with
          | .Ok ek => Encaps.KeyCheck ps (toVec _ bytes.val hl) = true ∧ EkHas ps ek.key (toVec _ bytes.val hl)
          | .Err _ => Encaps.KeyCheck ps (toVec _ bytes.val hl) = false
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (NoVgEncaps ps → ∀ hl : bytes.length = 384 * k ps + 32,
      Encaps.KeyCheck ps (toVec _ bytes.val hl) = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ bytes.val hl) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.new (inst ps) bytes ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.EncapsulationKey.new
    dsimp only [high.kem.mlkem]
    rw [params_ek]
    by_cases hl : bytes.length = 384 * k ps + 32
    · have hl' : bytes.length = (ekU ps).val := by rw [hl, ekU_val]
      simp only [mid.mlkem.FixedArray.array, hl', ekU_val, ↓reduceDIte, bind_ok]
      set ek := Std.Array.make (ekU ps) bytes.val hl'
      unfold mid.mlkem.EncapKey.from_bytes
      step with new_public_spec h
      rw [params_parse]
      have hek : toVec _ ek.val (ek_length ps ek) = toVec _ bytes.val hl :=
        toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
      step with (MlKemKem.parse_mitigated_fips hs h3 ps h8x hv _ (base_set ps) ek).1
        (fun hvg hkc => by
          rw [hek]
          exact hH ((vg_encaps_none_iff ps _ (base_set ps)).1 hvg) hl (by rwa [← hek])) as ⟨r, hr⟩
      rw [hek] at hr
      cases r with
      | Err e => run_try; exact (WP.spec_ok _).2 hr
      | Ok key =>
        run_try
        simp only [high.kem.EncapsulationKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_EncapKeyEncapsulationKey.call_once, bind_ok]
        exact (WP.spec_ok _).2 hr
    · have hl' : ¬ bytes.length = (ekU ps).val := by rw [ekU_val]; exact hl
      simp only [mid.mlkem.FixedArray.array, hl', hl, ↓reduceDIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hvg hl hkc hn
    unfold high.kem.EncapsulationKey.new
    dsimp only [high.kem.mlkem]
    rw [params_ek]
    have hl' : bytes.length = (ekU ps).val := by rw [hl, ekU_val]
    simp only [mid.mlkem.FixedArray.array, hl', ekU_val, ↓reduceDIte, bind_ok]
    set ek := Std.Array.make (ekU ps) bytes.val hl'
    unfold mid.mlkem.EncapKey.from_bytes
    step with new_public_spec h
    rw [params_parse]
    have hek : toVec _ ek.val (ek_length ps ek) = toVec _ bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with (MlKemKem.parse_mitigated_fips hs h3 ps h8x hv _ (base_set ps) ek).2
      ((vg_encaps_none_iff ps _ (base_set ps)).2 hvg) (by rw [hek]; exact hkc) (by rw [hek]; exact hn)

/-- `encaps_internal` from a key holding `E` is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_fips (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hv : VgEncapsChecks ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (m : mid.mlkem.Message) :
    ((ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_internal (params ps) ek m ⦃ r =>
        toVec 32 r.1.val r.1.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
          toVec _ r.2.val (ct_length ps r.2) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄) ∧
    (ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_internal (params ps) ek m ⦃ _ => False ⦄div) := by
  unfold mid.mlkem.EncapKey.encaps_internal
  rw [params_encaps]
  exact encaps_mitigated_fips hs h3 ps h8x hv _ (base_set ps) ek E he m

/-- `EncapKey::encaps` to a key holding `E`: for the 32 bytes `m` the system random source
drew, `ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a failed draw is
refused before sampling. -/
theorem encaps_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hv : VgEncapsChecks ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps (params ps) ek ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ (ss : mid.mlkem.SharedSecret) (c : CtBytes ps), res = core.result.Result.Ok (ss, c) ∧
            toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
            toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () → ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps (params ps) ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.EncapKey.encaps
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    rcases r with _ | err
    · run_try
      set m := Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out
      have hm : toVec 32 m.val m.property = toVec 32 out.val hout :=
        toVec_congr _ _ _ _ _ (Std.Array.from_slice_val _ _ hout)
      step with (encaps_internal_fips hs h3 ps h8x hv ek E he m).1 (hH rfl) as ⟨res, hss, hc⟩
      rw [hm] at hss hc
      exact ⟨res.1, res.2, rfl, hss, hc⟩
    · run_try
      simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  · intro hr hd hn
    subst hr
    unfold mid.mlkem.EncapKey.encaps
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    run_try
    step with (encaps_internal_fips hs h3 ps h8x hv ek E he _).2 hd hn

/-- `EncapsulationKey::encapsulate` to a key holding `E`: for the 32 bytes `m`
the system random source drew, `ML-KEM.Encaps_internal(E, m)`'s ciphertext and
secret; a failed draw is refused before sampling. -/
theorem encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hv : VgEncapsChecks ps) (ek : EncapsulationKey ps) (E : 𝔹 (384 * k ps + 32))
    (he : EkHas ps ek.key E)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.encapsulate (inst ps) ek ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ (c : CtBytes ps) (ss : mid.mlkem.SharedSecret),
            res = core.result.Result.Ok (c, ss) ∧
            toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
            toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () → ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.encapsulate (inst ps) ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.EncapsulationKey.encapsulate
    rw [alg_encapsulate]
    step with (encaps_fips h hs h3 ps h8x hv ek.key E he r out hout hfill).1 hH as ⟨res, hres⟩
    rcases r with _ | err
    · obtain ⟨ss, c, rfl, hss, hc⟩ := hres
      run_try
      exact (WP.spec_ok _).2 ⟨c, ss, rfl, hss, hc⟩
    · subst hres
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hr hd hn
    unfold high.kem.EncapsulationKey.encapsulate
    rw [alg_encapsulate]
    exact WP.dspec_bind ((encaps_fips h hs h3 ps h8x hv ek.key E he r out hout hfill).2 hr hd hn)
      (fun _ h => h.elim)

/-- `Message::encapsulate` to a key holding `E` is `ML-KEM.Encaps_internal(E, m)` of the
message's bytes. -/
theorem message_encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hv : VgEncapsChecks ps) (m : mid.mlkem.Message)
    (ek : EncapsulationKey ps) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E) :
    ((ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.Message.encapsulate (high.kem.mlkemSet (params ps)) m ek ⦃ r =>
        toVec 32 r.2.val r.2.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
          toVec _ r.1.val (ct_length ps r.1) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄) ∧
    (ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.Message.encapsulate (high.kem.mlkemSet (params ps)) m ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.Message.encapsulate
    step with new_secret_spec h
    step with (encaps_internal_fips hs h3 ps h8x hv ek.key E he m).1 hH as ⟨ss, c, hss, hc⟩
    exact ⟨hss, hc⟩
  · intro hd hn
    unfold high.kem.Message.encapsulate
    step with new_secret_spec h
    step with (encaps_internal_fips hs h3 ps h8x hv ek.key E he m).2 hd hn

/-! ## Ciphertexts -/

/-- `Ciphertext::new` refuses all but `32 (d_u k + d_v)` bytes, and holds
those. -/
theorem ciphertext_new_spec (ps : ParameterSet) (bytes : Slice U8) :
    high.kem.Ciphertext.new (inst ps) bytes ⦃ r =>
      if bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) then ∃ c, r = .Ok c ∧ c.val = bytes.val
      else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  rw [alg_parse_ciphertext]
  simp only [mid.mlkem.Ciphertext.from_slice, params_ct, mid.mlkem.FixedArray.array]
  by_cases hl : bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) <;> simp [hl] <;> run_try <;>
    simp [high.kem.Ciphertext.constructor,
      P.Insts.CoreOpsFunctionFnOnceTupleClause0_CiphertextCiphertext.call_once]

/-- `Ciphertext::as_ref` is its bytes. -/
theorem ciphertext_as_ref_spec (ps : ParameterSet) (c : CtBytes ps) :
    high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) c ⦃ s => s.val = c.val ⦄ := by
  unfold high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [alg_ciphertext_as_ref]
  unfold mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [(params_set ps).ct.as_ref]
  exact Array.Insts.CoreConvertAsRefSlice.as_ref.spec c

/-- `SharedSecret::as_ref` is its bytes. -/
theorem shared_secret_as_ref_spec (ps : ParameterSet) (ss : mid.mlkem.SharedSecret) :
    high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) ss = ok (Std.Array.to_slice ss) := by
  unfold high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [alg_shared_secret_as_ref, bind_ok]

end MlKemApi

end rind.x86_64
