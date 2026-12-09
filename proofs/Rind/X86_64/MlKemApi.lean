module
public import Rind.X86_64.MlKemDecapKey
public import Rind.X86_64.KemModel
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem

/-!
# ML-KEM's API on x86_64

`high::kem`'s ML-KEM methods for each parameter set `ps`, as
`Rind.X86_64.KemModel` models them and `impl Params for MlKem512`,
`MlKem768`, and `MlKem1024` (`params ps`), over the entry points
`Rind.X86_64.MlKemKem` and `Rind.X86_64.MlKemDecapKey` prove, where rind's
arithmetic runs: on a CPU whose routines `Simd` names, for key generation
where pyca/verified-garbage's does not run (`NoVgKeyPairFor`), and for
encapsulation where its encapsulation does not (`NoVgEncaps`). VG handles
only ML-KEM-768, so both hold outright for ML-KEM-512 and ML-KEM-1024.
`admin/prove` writes each target's copy from x86_64's.

A key `DecapsulationKey::from_seed`, `generate`, or `new` returns holds the
FIPS 203 decapsulation key `D` it encodes (`KeyHolds`): its fields, its
encapsulation key's hash and decoded form, and the public key `public_key`
returns, which holds its decoded form only where VG's encapsulation does not
run, so `decapsulate` is Algorithm 21's `ML-KEM.Decaps` on `D` for every
ciphertext (`decapsulate_fips`). `EncapsulationKey::new`, `encapsulate`, and
`Message::encapsulate` are FIPS 203's encapsulation key check and
`ML-KEM.Encaps_internal`. Each theorem that samples a matrix assumes
`SampleNTT` finishes on its inputs (`Halts`), as the entry points do. The
entry guards need `Runs`, SHA-3 `RunsSha3`, and `public_key`'s check for VG's
encapsulation `VgEncapsChecks`; each, like `Simd` and the VG hypotheses, reads
only the CPU.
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
abbrev alg (ps : ParameterSet) : high.kem.Algorithm := high.kem.mlkem (params ps)

/-! Each method of `params ps` calls its `_mitigated` function at `base ps`. -/

theorem params_keygen (ps : ParameterSet) (seed : Std.Array U8 64#usize) :
    (params ps).keygen () seed = mid.mlkem.DecapKey.keygen_mitigated (base ps) seed := by
  cases ps <;> rfl

theorem params_decaps (ps : ParameterSet) (key : DecapKey ps (Marker ps)) (c : CtBytes ps) :
    (params ps).decaps () key c = mid.mlkem.DecapKey.decaps_mitigated (base ps) key c := by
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

theorem alg_SeedInst (ps : ParameterSet) : (alg ps).SeedInst = mid.mlkem.FixedArray.array U8 64#usize := rfl
theorem alg_generate (ps : ParameterSet) : (alg ps).generate = mid.mlkem.DecapKey.generate (params ps) := rfl
theorem alg_from_seed (ps : ParameterSet) : (alg ps).from_seed = fun seed => do
    let key ← mid.mlkem.DecapKey.from_seed (params ps) seed
    ok (.Ok key) := rfl
theorem alg_public_key (ps : ParameterSet) :
    (alg ps).public_key = mid.mlkem.DecapKey.encapsulation_key (params ps) := rfl
theorem alg_decapsulate (ps : ParameterSet) : (alg ps).decapsulate = mid.mlkem.DecapKey.decaps (params ps) := rfl
theorem alg_encapsulate (ps : ParameterSet) : (alg ps).encapsulate = mid.mlkem.EncapKey.encaps (params ps) := rfl
theorem alg_ciphertext_as_ref (ps : ParameterSet) :
    (alg ps).ciphertext_as_ref = mid.mlkem.Ciphertext.as_ref (params ps) := rfl
theorem alg_parse_ciphertext (ps : ParameterSet) :
    (alg ps).parse_ciphertext = fun bytes => do
      let o ← mid.mlkem.Ciphertext.from_slice (params ps) bytes
      match o with
      | none => ok (.Err .WrongLength)
      | some c => ok (.Ok c) := rfl
theorem alg_shared_secret_as_ref (ps : ParameterSet) (s : high.kem.SharedSecret (alg ps)) :
    (alg ps).shared_secret_as_ref s = ok s := rfl
theorem alg_encapsulation_key_bytes (ps : ParameterSet) (ek : (alg ps).EncapKey) :
    (alg ps).encapsulation_key_bytes ek = Array.Insts.CoreConvertAsRefSlice.as_ref ek.bytes := by
  simp only [mid.mlkem.EncapKey.as_bytes, bind_ok]
  show (params ps).FixedArraySelf_EncapKeyBytesU8Inst.coreconvertAsRefSelfSliceInst.as_ref ek.bytes = _
  rw [(params_set ps).ek.as_ref]

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

/-! ## pyca/verified-garbage -/

/-- pyca/verified-garbage's key generation does not run for `ps`: it handles
only ML-KEM-768, and for that its check finds no token (`NoVgKeyPair`). -/
def NoVgKeyPairFor (ps : ParameterSet) : Prop := kU ps = 3#usize → NoVgKeyPair

/-- VG's encapsulation check, which reads only the CPU, returns, where it runs
at all: for ML-KEM-768. -/
def VgEncapsChecks (ps : ParameterSet) : Prop :=
  kU ps = 3#usize → ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o

theorem NoVgEncaps.checks {ps : ParameterSet} (h : NoVgEncaps ps) : VgEncapsChecks ps :=
  fun h3 => ⟨none, h h3⟩

theorem vg_key_pair_none (ps : ParameterSet) (hkp : NoVgKeyPairFor ps) {X : Type} (P : Params ps X)
    (hP : IsSet ps P) : mid.mlkem.vg_key_pair P = ok none := by
  unfold mid.mlkem.vg_key_pair
  simp only [hP.K, bind_ok]
  rcases ps
  · rfl
  · exact hkp rfl
  · rfl

theorem vg_encaps_checks (ps : ParameterSet) (hv : VgEncapsChecks ps) {X : Type} (P : Params ps X)
    (hP : IsSet ps P) : ∃ o, mid.mlkem.vg_encaps P = ok o := by
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  rcases ps
  · exact ⟨none, rfl⟩
  · exact hv rfl
  · exact ⟨none, rfl⟩

/-! ## The keys' invariants -/

/-- The encapsulation key `ek` holds `E`: its bytes, their hash, and, if it
has one, the decoded form rind's encryption reads. A key `public_key` returns
on a CPU where VG encapsulates has none. -/
structure EkHas (ps : ParameterSet) {X : Type} (ek : EncapKey ps X) (E : 𝔹 (384 * k ps + 32)) : Prop where
  bytes : toVec _ ek.bytes.val (ek_length ps ek.bytes) = E
  h_ek : toVec 32 ek.h_ek.val ek.h_ek.property = H E
  hashed : ek.hashed = true
  decoded : ∀ D, ek.decoded = some D → EkDecoded ps D E

theorem EkHolds.has {ps : ParameterSet} {X : Type} {ek : EncapKey ps X} {E : 𝔹 (384 * k ps + 32)}
    (h : EkHolds ps ek E) : EkHas ps ek E := by
  obtain ⟨hb, hh, hs, D, hD, hDE⟩ := h
  exact ⟨hb, hh, hs, fun D' hD' => by rw [hD] at hD'; cases hD'; exact hDE⟩

/-- The API's decapsulation key `sk` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkHolds`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds. -/
structure KeyHolds (ps : ParameterSet) (sk : high.kem.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) :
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
    exact ⟨he.bytes, he.h_ek, he.hashed, fun D hD => by cases hD⟩
  | none =>
    simp only [mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok]
    cases hd : key.ek_pke.decoded with
    | none =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, he.hashed, fun D hD => by cases hD⟩
    | some D =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone ps P hP,
        bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, he.hashed, fun D' hD' => by cases hD'; exact he.decoded D hd⟩

theorem from_parts_spec (h : Runs) (ps : ParameterSet) (hv : VgEncapsChecks ps) (key : DecapKey ps (Marker ps))
    (D : 𝔹 (768 * k ps + 96)) (hk : DkHolds ps key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts (alg ps) key seed ⦃ sk =>
      sk.key = key ∧ EkHas ps sk.public.key (dkEk ps D) ∧
        sk.seed.held = (if seed.isSome then 1#u64 else 0#u64) ∧ ∀ s, seed = some s → sk.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [alg_public_key]
  step with encapsulation_key_has h ps hv (params ps) (params_set ps) key (dkEk ps D) (EkHolds.has hk.ek)
    as ⟨ek, hek⟩
  cases seed with
  | none => simp [mid.mlkem.FixedArray.array, hek]
  | some s => simp [hek]

/-- `EncapsulationKey::as_ref` of a key holding `E` is `E`'s bytes. -/
theorem encapsulation_key_as_ref_spec (ps : ParameterSet) (ek : high.kem.EncapsulationKey (alg ps))
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E) :
    high.kem.EncapsulationKey.as_ref (alg ps) ek ⦃ s =>
      ∃ hs : s.length = 384 * k ps + 32, toVec _ s.val hs = E ⦄ := by
  unfold high.kem.EncapsulationKey.as_ref
  rw [alg_encapsulation_key_bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref]
  apply (WP.spec_ok _).2
  exact ⟨by simp [Slice.length, ek_length ps ek.key.bytes], by rw [← he.bytes]; exact toVec_congr _ _ _ _ _ (by simp)⟩

/-! ## Key generation -/

/-- `KeyGen_internal`'s decapsulation key holds its encapsulation key, whose
hash it holds too, so FIPS 203's input check passes on it. -/
theorem keygen_dkEk (ps : ParameterSet) (d z : 𝔹 32) :
    dkEk ps (KeyGen_internal ps d z).2 = (KeyGen_internal ps d z).1 ∧
      Decaps.KeyCheck ps (KeyGen_internal ps d z).2 = true := by
  have hsnd := keygen_internal_snd ps d z
  have hfst : (KeyGen_internal ps d z).1 = (K_PKE.KeyGen ps d).1 := rfl
  have hek : dkEk ps (KeyGen_internal ps d z).2 = (KeyGen_internal ps d z).1 := by
    apply Vector.toList_inj.mp
    rw [hfst, dkEk, slice_toList, hsnd]
    simp only [List.append_assoc]
    rw [List.drop_left' (by simp), List.take_left' (by simp)]
  refine ⟨hek, ?_⟩
  rw [decapsKeyCheck_iff, hek]
  apply Vector.toList_inj.mp
  rw [slice_toList, hsnd, hfst]
  simp only [List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.drop_append,
    List.drop_of_length_le (by simp; omega), List.nil_append, List.nil_append,
    show 768 * k ps + 32 - (K_PKE.KeyGen ps d).2.toList.length - (K_PKE.KeyGen ps d).1.toList.length = 0 by
      simp; omega]
  simp

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`. -/
theorem keygen_internal_fips (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkp : NoVgKeyPairFor ps) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.keygen_internal (params ps) seed ⦃ key =>
      DkHolds ps key (KeyGen_internal ps (seedD seed) (seedZ seed)).2 ⦄ := by
  unfold mid.mlkem.DecapKey.keygen_internal
  rw [params_keygen]
  apply WP.spec_mono (keygen_mitigated_fips hs h3 ps h8x _ (base_set ps)
    (vg_key_pair_none ps hkp _ (base_set ps)) seed hH)
  rintro key ⟨hek, hdk, hk⟩
  obtain ⟨hdkEk, -⟩ := keygen_dkEk ps (seedD seed) (seedZ seed)
  exact ⟨hdk, by rw [hdkEk, ← hek]; exact hk⟩

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes,
and from `d ‖ z` returns a key holding `ML-KEM.KeyGen_internal(d, z)`'s
decapsulation key, whose public key holds its encapsulation key, and the
seed, which `to_seed` returns. -/
theorem from_seed_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkp : NoVgKeyPairFor ps) (hv : VgEncapsChecks ps) (seed : Slice U8)
    (hH : ∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.from_seed (alg ps) seed ⦃ r =>
      if seed.length = 64 then ∃ sk, r = .Ok sk ∧ sk.seed.bytes.val = seed.val ∧ sk.seed.held = 1#u64 ∧
          KeyHolds ps sk (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).2 ∧
          toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
            (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).1
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.from_seed
  by_cases hl : seed.length = 64
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
    unfold mid.mlkem.DecapKey.from_seed
    step with new_secret_spec h
    set s := Std.Array.make 64#usize seed.val hl
    step with keygen_internal_fips hs h3 ps h8x hkp s (hH s (Std.Array.make_val _ _ _)) as ⟨key, hkey⟩
    step with from_parts_spec h ps hv key _ hkey (some s) as ⟨sk, hk1, hk2, hk3, hk4⟩
    have hb : sk.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk ps (seedD s) (seedZ s)
    refine ⟨sk, rfl, by rw [hb]; exact Std.Array.make_val _ _ _, by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `DecapKey::generate`: for the 64 bytes the system random source drew,
`keygen_internal` of them, and the seed; a failed draw is refused. -/
theorem decap_key_generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hkp : NoVgKeyPairFor ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.generate (params ps) ⦃ res =>
      match r with
      | .Ok _ => ∃ key s, res = core.result.Result.Ok (key, s) ∧ s.val = out.val ∧
          DkHolds ps key (KeyGen_internal ps (seedD s) (seedZ s)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold mid.mlkem.DecapKey.generate
  step with new_secret_spec h
  step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
  have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
    apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
  subst hsl0 hback
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [hfill, bind_ok]
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    set s := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
    have hval : s.val = out.val := Std.Array.from_slice_val _ _ hout
    step with keygen_internal_fips hs h3 ps h8x hkp s (hH s hval) as ⟨key, hkey⟩
    exact ⟨key, s, rfl, hval, hkey⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `DecapsulationKey::generate`: for the 64 bytes the system random source
drew, the key `from_seed` returns from them; a failed draw is refused. The
draw itself is outside the functional spec. -/
theorem generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hkp : NoVgKeyPairFor ps) (hv : VgEncapsChecks ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.generate (alg ps) ⦃ res =>
      match r with
      | .Ok _ => ∃ sk, res = core.result.Result.Ok sk ∧ sk.seed.bytes.val = out.val ∧ sk.seed.held = 1#u64 ∧
          KeyHolds ps sk (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).2 ∧
          toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
            (KeyGen_internal ps (seedD sk.seed.bytes) (seedZ sk.seed.bytes)).1
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.kem.DecapsulationKey.generate
  rw [alg_generate]
  step with decap_key_generate_fips h hs h3 ps h8x hkp r out hout hfill hH as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨key, s, rfl, hval, hkey⟩ := hres
    simp only
    step with from_parts_spec h ps hv key _ hkey (some s) as ⟨sk, hk1, hk2, hk3, hk4⟩
    have hb : sk.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk ps (seedD s) (seedZ s)
    refine ⟨sk, rfl, by rw [hb, hval], by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `DecapsulationKey::to_seed` returns the seed the key holds, if it holds
one. -/
theorem to_seed_spec (h : Runs) (ps : ParameterSet) (sk : high.kem.DecapsulationKey (alg ps)) :
    high.kem.DecapsulationKey.to_seed (alg ps) sk ⦃ o =>
      o = if sk.seed.held = 0#u64 then none else some sk.seed.bytes ⦄ := by
  unfold high.kem.DecapsulationKey.to_seed
  split
  · simp_all
  · rename_i hne
    step with new_secret_spec h
    simp only [mid.mlkem.FixedArray.array, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-! ## Decapsulation -/

/-- `DecapsulationKey::decapsulate` of a key holding `D` is Algorithm 21's
`ML-KEM.Decaps(D, c)` for every ciphertext `c`, implicit rejection included. -/
theorem decapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : high.kem.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (c : high.kem.Ciphertext (alg ps)) :
    high.kem.DecapsulationKey.decapsulate (alg ps) sk c ⦃ ss =>
      Decaps ps D (toVec _ c.val (ct_length ps c)) = some (toVec 32 ss.val ss.property) ⦄ := by
  unfold high.kem.DecapsulationKey.decapsulate
  rw [alg_decapsulate]
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  rw [params_decaps]
  apply WP.spec_mono (decaps_parsed_fips hs h3 ps _ (base_set ps) sk.key D hk.check hk.key c)
  intro ss hss
  exact hss.symm

/-- `DecapsulationKey::public_key` returns the key's public key. -/
theorem public_key_spec (ps : ParameterSet) (sk : high.kem.DecapsulationKey (alg ps)) :
    high.kem.DecapsulationKey.public_key (alg ps) sk = ok sk.public := rfl

/-! ## FIPS 203's expanded decapsulation key -/

/-- `DecapsulationKey::new` refuses an encoding of any length but
`768 k + 96` bytes, and of those accepts exactly the ones `DecapKey::parse`
accepts: FIPS 203's decapsulation input check, its encapsulation key check on
the `ek` the encoding holds, and the same modulus check on `dkPKE`
(`Accepted`). The key it returns holds the encoding, and no seed. -/
theorem new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hv : VgEncapsChecks ps) (bytes : Slice U8)
    (hH : ∀ dk : DkBytes ps, dk.val = bytes.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
        #v[(j : Byte)]).toList) :
    high.kem.DecapsulationKey.new (params ps) bytes ⦃ r =>
      if hl : bytes.length = 768 * k ps + 96 then
        match r with
        | .Ok sk => Accepted ps (toVec _ bytes.val hl) ∧ KeyHolds ps sk (toVec _ bytes.val hl) ∧
            sk.seed.held = 0#u64
        | .Err _ => ¬ Accepted ps (toVec _ bytes.val hl)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.new
  rw [params_dk]
  by_cases hl : bytes.length = 768 * k ps + 96
  · have hl' : bytes.length = (dkU ps).val := by rw [hl, dkU_val]
    simp only [mid.mlkem.FixedArray.array, hl', dkU_val, ↓reduceDIte, bind_ok]
    set dk := Std.Array.make (dkU ps) bytes.val hl'
    unfold mid.mlkem.DecapKey.parse
    step with new_secret_spec h
    rw [params_parse_decap_key]
    have hdk : toVec _ dk.val (dk_length ps dk) = toVec _ bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with MlKemDecapKey.parse_mitigated_fips hs h3 ps h8x _ (base_set ps) dk (hH dk (Std.Array.make_val _ _ _))
      as ⟨r, hr⟩
    rw [hdk] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key =>
      obtain ⟨hacc, hkey⟩ := hr
      step with from_parts_spec h ps hv key _ hkey none as ⟨sk, hk1, hk2, hk3, _⟩
      exact ⟨hacc, ⟨by rw [hk1]; exact hkey, hacc.1, hk2⟩, by simpa using hk3⟩
  · have hl' : ¬ bytes.length = (dkU ps).val := by rw [dkU_val]; exact hl
    simp only [mid.mlkem.FixedArray.array, hl', hl, ↓reduceDIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `DecapsulationKey::to_bytes` of a key holding `D` writes `D`. -/
theorem to_bytes_spec (h : Runs) (ps : ParameterSet) (sk : high.kem.DecapsulationKey (alg ps))
    (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) :
    high.kem.DecapsulationKey.to_bytes (params ps) sk ⦃ b => toVec _ b.val (dk_length ps b) = D ⦄ := by
  unfold high.kem.DecapsulationKey.to_bytes mid.mlkem.DecapKey.as_bytes
  step with new_secret_spec h
  apply WP.spec_mono (encode_spec ps _ (params_set ps) sk.key)
  intro b hb
  rw [hb]
  exact hk.key.bytes

/-! ## Encapsulation -/

/-- `EncapsulationKey::new` refuses a key of any length but `384 k + 32`
bytes, and of those, where pyca/verified-garbage's encapsulation does not
run, accepts exactly the ones FIPS 203's encapsulation key check does; the key
it returns holds them. -/
theorem encapsulation_key_new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hvg : NoVgEncaps ps) (bytes : Slice U8)
    (hH : ∀ ek : EkBytes ps, ek.val = bytes.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice (toVec _ ek.val (ek_length ps ek)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.EncapsulationKey.new (alg ps) bytes ⦃ r =>
      if hl : bytes.length = 384 * k ps + 32 then
        match r with
        | .Ok ek => Encaps.KeyCheck ps (toVec _ bytes.val hl) = true ∧ EkHas ps ek.key (toVec _ bytes.val hl)
        | .Err _ => Encaps.KeyCheck ps (toVec _ bytes.val hl) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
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
    step with MlKemKem.parse_mitigated_fips hs h3 ps h8x hvg _ (base_set ps) ek (hH ek (Std.Array.make_val _ _ _))
      as ⟨r, hr⟩
    rw [hek] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key => exact (WP.spec_ok _).2 ⟨hr.1, EkHolds.has hr.2⟩
  · have hl' : ¬ bytes.length = (ekU ps).val := by rw [ekU_val]; exact hl
    simp only [mid.mlkem.FixedArray.array, hl', hl, ↓reduceDIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `encaps_internal` from a key holding `E`, where pyca/verified-garbage's
encapsulation does not run, is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_fips (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hvg : NoVgEncaps ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_internal (params ps) ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.2.val (ct_length ps r.2) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_internal
  rw [params_encaps]
  exact encaps_mitigated_fips hs h3 ps h8x hvg _ (base_set ps) ek E he.bytes
    (fun D hD => ⟨he.decoded D hD, he.h_ek⟩) hH m

/-- `EncapKey::encaps` to a key holding `E`, where pyca/verified-garbage's
encapsulation does not run: for the 32 bytes `m` the system random source
drew, `ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a failed draw is
refused. -/
theorem encaps_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hvg : NoVgEncaps ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    mid.mlkem.EncapKey.encaps (params ps) ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ (ss : mid.mlkem.SharedSecret) (c : CtBytes ps), res = core.result.Result.Ok (ss, c) ∧
          toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
          toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold mid.mlkem.EncapKey.encaps
  step with new_secret_spec h
  step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
  have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
    apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
  subst hsl0 hback
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [hfill, bind_ok]
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    set m := Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out
    have hm : toVec 32 m.val m.property = toVec 32 out.val hout :=
      toVec_congr _ _ _ _ _ (Std.Array.from_slice_val _ _ hout)
    step with encaps_internal_fips hs h3 ps h8x hvg ek E he hH m as ⟨res, hss, hc⟩
    rw [hm] at hss hc
    exact ⟨res.1, res.2, rfl, hss, hc⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `EncapsulationKey::encapsulate` to a key holding `E`, where
pyca/verified-garbage's encapsulation does not run: for the 32 bytes `m` the
system random source drew, `ML-KEM.Encaps_internal(E, m)`'s ciphertext and
secret; a failed draw is refused. -/
theorem encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hvg : NoVgEncaps ps) (ek : high.kem.EncapsulationKey (alg ps)) (E : 𝔹 (384 * k ps + 32))
    (he : EkHas ps ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.kem.EncapsulationKey.encapsulate (alg ps) ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ (c : high.kem.Ciphertext (alg ps)) (ss : high.kem.SharedSecret (alg ps)),
          res = core.result.Result.Ok (c, ss) ∧
          toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
          toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.kem.EncapsulationKey.encapsulate
  rw [alg_encapsulate]
  step with encaps_fips h hs h3 ps h8x hvg ek.key E he hH r out hout hfill as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨ss, c, rfl, hss, hc⟩ := hres
    exact (WP.spec_ok _).2 ⟨c, ss, rfl, hss, hc⟩
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `Message::encapsulate` to a key holding `E`, where pyca/verified-garbage's
encapsulation does not run, is `ML-KEM.Encaps_internal(E, m)` of the
message's bytes. -/
theorem message_encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (ps : ParameterSet)
    (h8x : Probes8x (k ps)) (hvg : NoVgEncaps ps) (m : mid.mlkem.Message)
    (ek : high.kem.EncapsulationKey (alg ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.Message.encapsulate (params ps) m ek ⦃ r =>
      toVec 32 r.2.val r.2.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.1.val (ct_length ps r.1) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold high.kem.Message.encapsulate
  step with new_secret_spec h
  step with encaps_internal_fips hs h3 ps h8x hvg ek.key E he hH m as ⟨ss, c, hss, hc⟩
  exact ⟨hss, hc⟩

/-! ## Ciphertexts -/

/-- `Ciphertext::new` refuses all but `32 (d_u k + d_v)` bytes, and holds
those. -/
theorem ciphertext_new_spec (ps : ParameterSet) (bytes : Slice U8) :
    high.kem.Ciphertext.new (alg ps) bytes ⦃ r =>
      if bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) then ∃ c, r = .Ok c ∧ c.val = bytes.val
      else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  rw [alg_parse_ciphertext]
  simp only [mid.mlkem.Ciphertext.from_slice, params_ct, mid.mlkem.FixedArray.array]
  by_cases hl : bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) <;> simp [hl]

/-- `Ciphertext::as_ref` is its bytes. -/
theorem ciphertext_as_ref_spec (ps : ParameterSet) (c : high.kem.Ciphertext (alg ps)) :
    high.kem.Ciphertext.as_ref (alg ps) c ⦃ s => s.val = c.val ⦄ := by
  unfold high.kem.Ciphertext.as_ref
  rw [alg_ciphertext_as_ref]
  unfold mid.mlkem.Ciphertext.as_ref
  rw [(params_set ps).ct.as_ref]
  exact Array.Insts.CoreConvertAsRefSlice.as_ref.spec c

/-- `SharedSecret::as_ref` is its bytes. -/
theorem shared_secret_as_ref_spec (ps : ParameterSet) (ss : high.kem.SharedSecret (alg ps)) :
    high.kem.SharedSecret.as_ref (alg ps) ss = ok (Std.Array.to_slice ss) := by
  unfold high.kem.SharedSecret.as_ref
  rw [alg_shared_secret_as_ref, bind_ok]

end MlKemApi

end rind.x86_64
