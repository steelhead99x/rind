import Rind.X86_64.MlKemDecapKey
import Rind.X86_64.KemModel
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem

/-!
# ML-KEM-768's key generation and decapsulation API on x86_64

`high::kem`'s ML-KEM-768 methods, as `Rind.X86_64.KemModel` models them and
`impl Params for MlKem768`, over the entry points `Rind.X86_64.MlKemKem` and
`Rind.X86_64.MlKemDecapKey` prove, where rind's arithmetic runs: on a CPU
whose routines `Simd` names, and for key generation where
pyca/verified-garbage's does not run (`NoVgKeyPair`). `admin/prove` writes
each target's copy from x86_64's.

A key `DecapsulationKey::from_seed`, `generate`, or `new` returns holds the
FIPS 203 decapsulation key `D` it encodes (`KeyHolds`): its fields, its
encapsulation key's hash and decoded form, and the public key `public_key`
returns, which holds its decoded form only where VG's encapsulation does not
run, so `decapsulate` is Algorithm 21's `ML-KEM.Decaps` on `D` for every
ciphertext (`decapsulate_fips`). Each theorem that samples a matrix assumes
`SampleNTT` finishes on its inputs (`Halts`), as the entry points do. The
entry guards need `Runs`, SHA-3 `RunsSha3`, and `public_key`'s check for VG's
encapsulation `VgEncapsChecks`; each, like `Simd` and `NoVgKeyPair`, reads
only the CPU.
-/

namespace rind.x86_64

namespace MlKemApi

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemCbd (toVec_toList)
open MlKemSample (toVec_congr)
open scoped Spec.Notations

/-! ## `impl Params for MlKem768` -/

/-- `impl Params for MlKem768`. -/
abbrev params : mid.mlkem.MlKem768.Params := mid.mlkem.MlKem768.params

/-- ML-KEM-768's `impl Algorithm`. -/
abbrev alg : high.kem.Algorithm := high.kem.mlkem params

/-! Each of `alg`'s methods, which rewriting `alg` itself would leave
ill-typed: the API's types name `alg`'s. -/

theorem params_ek : params.FixedArraySelf_EncapKeyBytesU8Inst = mid.mlkem.FixedArray.array U8 1184#usize := rfl
theorem params_ct : params.FixedArraySelf_CiphertextBytesU8Inst = mid.mlkem.FixedArray.array U8 1088#usize := rfl
theorem params_dk : params.FixedArraySelf_DecapKeyBytesU8Inst = mid.mlkem.FixedArray.array U8 2400#usize := rfl

theorem alg_SeedInst : alg.SeedInst = mid.mlkem.FixedArray.array U8 64#usize := rfl
theorem alg_generate : alg.generate = mid.mlkem.DecapKey.generate params := rfl
theorem alg_from_seed : alg.from_seed = mid.mlkem.DecapKey.from_seed params := rfl
theorem alg_public_key : alg.public_key = mid.mlkem.DecapKey.encapsulation_key params := rfl
theorem alg_decapsulate : alg.decapsulate = mid.mlkem.DecapKey.decaps params := rfl
theorem alg_encapsulate : alg.encapsulate = mid.mlkem.EncapKey.encaps params := rfl
theorem alg_ciphertext_as_ref : alg.ciphertext_as_ref = mid.mlkem.Ciphertext.as_ref params := rfl
theorem alg_parse_ciphertext : alg.parse_ciphertext = mid.mlkem.Ciphertext.from_slice params := rfl
theorem alg_shared_secret_as_ref (s : high.kem.SharedSecret alg) : alg.shared_secret_as_ref s = ok s := rfl
theorem alg_encapsulation_key_bytes (ek : alg.EncapKey) :
    alg.encapsulation_key_bytes ek = Array.Insts.CoreConvertAsRefSlice.as_ref ek.bytes := by
  simp only [mid.mlkem.EncapKey.as_bytes, bind_ok]
  rfl

theorem isArray (T : Type) (L : Usize) : IsArray (mid.mlkem.FixedArray.array T L) where
  as_ref := rfl
  as_mut := rfl
  filled _ := rfl
  clone _ := rfl
  from_slice s h := by simp [mid.mlkem.FixedArray.array, h]; rfl

theorem from_slice_none (T : Type) (L : Usize) (s : Slice T) (h : ¬ s.length = L.val) :
    (mid.mlkem.FixedArray.array T L).from_slice s = ok none := by
  simp [mid.mlkem.FixedArray.array, h]

/-- `impl Params for MlKem768`'s constants and impls are ML-KEM-768's. -/
theorem base_is768 : Is768 mid.mlkem.MlKem768.base where
  K := rfl
  ETA1 := rfl
  DU := rfl
  DV := rfl
  vec := isArray _ _
  cache := isArray _ _
  enc := isArray _ _
  mat := isArray _ _
  ek := isArray _ _
  ct := isArray _ _
  dk := isArray _ _

/-- So are `params`', which differ from `base` only in their methods. -/
theorem params_is768 : Is768 params where
  K := rfl
  ETA1 := rfl
  DU := rfl
  DV := rfl
  vec := isArray _ _
  cache := isArray _ _
  enc := isArray _ _
  mat := isArray _ _
  ek := isArray _ _
  ct := isArray _ _
  dk := isArray _ _

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

/-! ## The keys' invariants -/

/-- The encapsulation key `ek` holds `E`: its bytes, their hash, and, if it
has one, the decoded form rind's encryption reads. A key `public_key` returns
on a CPU where VG encapsulates has none. -/
structure EkHas {X : Type} (ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (E : 𝔹 1184) : Prop where
  bytes : toVec 1184 ek.bytes.val ek.bytes.property = E
  h_ek : toVec 32 ek.h_ek.val ek.h_ek.property = H E
  hashed : ek.hashed = true
  decoded : ∀ D, ek.decoded = some D → EkDecoded D E

theorem EkHolds.has {X : Type} {ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc}
    {E : 𝔹 1184} (h : EkHolds ek E) : EkHas ek E := by
  obtain ⟨hb, hh, hs, D, hD, hDE⟩ := h
  exact ⟨hb, hh, hs, fun D' hD' => by rw [hD] at hD'; cases hD'; exact hDE⟩

/-- The API's decapsulation key `k` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkHolds`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds. -/
structure KeyHolds (k : high.kem.DecapsulationKey alg) (D : 𝔹 2400) : Prop where
  key : DkHolds k.key D
  check : Decaps.KeyCheck .ML_KEM_768 D = true
  «public» : EkHas k.public.key (dkEk D)

/-- VG's encapsulation check, which reads only the CPU, returns. -/
def VgEncapsChecks : Prop := ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o

theorem vg_key_pair_none (hkp : NoVgKeyPair) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) :
    mid.mlkem.vg_key_pair P = ok none := by
  unfold mid.mlkem.vg_key_pair
  simp only [hP.K, bind_ok]
  exact hkp

/-! ## The public key -/

/-- `DecapKey::encapsulation_key` returns the key's encapsulation key, with
its decoded form or, where VG encapsulates, without. -/
theorem encapsulation_key_has (h : Runs) (hv : VgEncapsChecks) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (he : EkHas key.ek_pke E) :
    mid.mlkem.DecapKey.encapsulation_key P key ⦃ ek => EkHas ek E ⦄ := by
  obtain ⟨o, ho⟩ := hv
  have hvg : mid.mlkem.vg_encaps P = ok o := by
    unfold mid.mlkem.vg_encaps
    simp only [hP.K, bind_ok]
    exact ho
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
      simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone P hP,
        bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, he.hashed, fun D' hD' => by cases hD'; exact he.decoded D hd⟩

theorem from_parts_spec (h : Runs) (hv : VgEncapsChecks) (key : mid.mlkem.MlKem768.DecapKey) (D : 𝔹 2400)
    (hk : DkHolds key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts alg key seed ⦃ k =>
      k.key = key ∧ EkHas k.public.key (dkEk D) ∧ k.seed.held = (if seed.isSome then 1#usize else 0#usize) ∧
        ∀ s, seed = some s → k.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [alg_public_key]
  step with encapsulation_key_has h hv params params_is768 key (dkEk D) (EkHolds.has hk.ek) as ⟨ek, hek⟩
  cases seed with
  | none => simp [mid.mlkem.FixedArray.array, hek]
  | some s => simp [hek]

/-- `EncapsulationKey::as_ref` of a key holding `E` is `E`'s bytes. -/
theorem encapsulation_key_as_ref_spec (ek : high.kem.EncapsulationKey alg) (E : 𝔹 1184) (he : EkHas ek.key E) :
    high.kem.EncapsulationKey.as_ref alg ek ⦃ s => ∃ hs : s.length = 1184, toVec 1184 s.val hs = E ⦄ := by
  unfold high.kem.EncapsulationKey.as_ref
  rw [alg_encapsulation_key_bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref]
  apply (WP.spec_ok _).2
  exact ⟨by simp [Slice.length, ek.key.bytes.property], by rw [← he.bytes]; exact toVec_congr _ _ _ _ _ (by simp)⟩

/-! ## Key generation -/

/-- `KeyGen_internal`'s decapsulation key holds its encapsulation key, whose
hash it holds too, so FIPS 203's input check passes on it. -/
theorem keygen_dkEk (d z : 𝔹 32) :
    dkEk (KeyGen_internal .ML_KEM_768 d z).2 = (KeyGen_internal .ML_KEM_768 d z).1 ∧
      Decaps.KeyCheck .ML_KEM_768 (KeyGen_internal .ML_KEM_768 d z).2 = true := by
  have hsnd := keygen_internal_snd d z
  have hfst : (KeyGen_internal .ML_KEM_768 d z).1 = (K_PKE.KeyGen .ML_KEM_768 d).1 := rfl
  have hek : dkEk (KeyGen_internal .ML_KEM_768 d z).2 = (KeyGen_internal .ML_KEM_768 d z).1 := by
    apply Vector.toList_inj.mp
    rw [hfst, dkEk, slice_toList, hsnd]
    simp
  refine ⟨hek, ?_⟩
  rw [decapsKeyCheck_iff, hek]
  apply Vector.toList_inj.mp
  rw [slice_toList, hsnd, hfst]
  simp only [List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append,
    List.drop_append, List.drop_of_length_le (by simp), List.nil_append]
  simp

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`. -/
theorem keygen_internal_fips (hs : Simd) (h3 : RunsSha3) (hkp : NoVgKeyPair) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.keygen_internal params seed ⦃ key =>
      DkHolds key (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 ⦄ := by
  unfold mid.mlkem.DecapKey.keygen_internal
  simp only [mid.mlkem.MlKem768.params]
  apply WP.spec_mono (keygen_mitigated_fips hs h3 _ base_is768 (vg_key_pair_none hkp _ base_is768) seed hH)
  rintro key ⟨hek, hdk, hk⟩
  obtain ⟨hdkEk, -⟩ := keygen_dkEk (seedD seed) (seedZ seed)
  exact ⟨hdk, by rw [hdkEk, ← hek]; exact hk⟩

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes,
and from `d ‖ z` returns a key holding `ML-KEM.KeyGen_internal(d, z)`'s
decapsulation key, whose public key holds its encapsulation key, and the
seed, which `to_seed` returns. -/
theorem from_seed_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hkp : NoVgKeyPair) (hv : VgEncapsChecks)
    (seed : Slice U8)
    (hH : ∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.from_seed alg seed ⦃ r =>
      if seed.length = 64 then ∃ k, r = .Ok k ∧ k.seed.bytes.val = seed.val ∧ k.seed.held = 1#usize ∧
          KeyHolds k (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).2 ∧
          toVec 1184 k.public.key.bytes.val k.public.key.bytes.property =
            (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).1
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.from_seed
  by_cases hl : seed.length = 64
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
    unfold mid.mlkem.DecapKey.from_seed
    step with new_secret_spec h
    set s := Std.Array.make 64#usize seed.val hl
    step with keygen_internal_fips hs h3 hkp s (hH s (Std.Array.make_val _ _ _)) as ⟨key, hkey⟩
    step with from_parts_spec h hv key _ hkey (some s) as ⟨k, hk1, hk2, hk3, hk4⟩
    have hb : k.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk (seedD s) (seedZ s)
    refine ⟨k, rfl, by rw [hb]; exact Std.Array.make_val _ _ _, by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `DecapKey::generate`: for the 64 bytes the system random source drew,
`keygen_internal` of them, and the seed; a failed draw is refused. -/
theorem decap_key_generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hkp : NoVgKeyPair)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.generate params ⦃ res =>
      match r with
      | .Ok _ => ∃ key s, res = core.result.Result.Ok (key, s) ∧ s.val = out.val ∧
          DkHolds key (KeyGen_internal .ML_KEM_768 (seedD s) (seedZ s)).2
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
    step with keygen_internal_fips hs h3 hkp s (hH s hval) as ⟨key, hkey⟩
    exact ⟨key, s, rfl, hval, hkey⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `DecapsulationKey::generate`: for the 64 bytes the system random source
drew, the key `from_seed` returns from them; a failed draw is refused. The
draw itself is outside the functional spec. -/
theorem generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hkp : NoVgKeyPair) (hv : VgEncapsChecks)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.generate alg ⦃ res =>
      match r with
      | .Ok _ => ∃ k, res = core.result.Result.Ok k ∧ k.seed.bytes.val = out.val ∧ k.seed.held = 1#usize ∧
          KeyHolds k (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).2 ∧
          toVec 1184 k.public.key.bytes.val k.public.key.bytes.property =
            (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).1
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.kem.DecapsulationKey.generate
  rw [alg_generate]
  step with decap_key_generate_fips h hs h3 hkp r out hout hfill hH as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨key, s, rfl, hval, hkey⟩ := hres
    simp only
    step with from_parts_spec h hv key _ hkey (some s) as ⟨k, hk1, hk2, hk3, hk4⟩
    have hb : k.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk (seedD s) (seedZ s)
    refine ⟨k, rfl, by rw [hb, hval], by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `DecapsulationKey::to_seed` returns the seed the key holds, if it holds
one. -/
theorem to_seed_spec (h : Runs) (k : high.kem.DecapsulationKey alg) :
    high.kem.DecapsulationKey.to_seed alg k ⦃ o =>
      o = if k.seed.held = 0#usize then none else some k.seed.bytes ⦄ := by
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
theorem decapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (k : high.kem.DecapsulationKey alg) (D : 𝔹 2400)
    (hk : KeyHolds k D) (c : high.kem.Ciphertext alg) :
    high.kem.DecapsulationKey.decapsulate alg k c ⦃ ss =>
      Decaps .ML_KEM_768 D (toVec 1088 c.val c.property) = some (toVec 32 ss.val ss.property) ⦄ := by
  unfold high.kem.DecapsulationKey.decapsulate
  rw [alg_decapsulate]
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  simp only [mid.mlkem.MlKem768.params]
  apply WP.spec_mono (decaps_parsed_fips hs h3 _ base_is768 k.key D hk.check hk.key c)
  intro ss hss
  exact hss.symm

/-- `DecapsulationKey::public_key` returns the key's public key. -/
theorem public_key_spec (k : high.kem.DecapsulationKey alg) :
    high.kem.DecapsulationKey.public_key alg k = ok k.public := rfl

/-! ## FIPS 203's expanded decapsulation key -/

/-- `DecapsulationKey::new` refuses an encoding of any length but 2,400
bytes, and of those accepts exactly the ones `DecapKey::parse` accepts:
FIPS 203's decapsulation input check, its encapsulation key check on the `ek`
the encoding holds, and the same modulus check on `dkPKE` (`Accepted`). The
key it returns holds the encoding, and no seed. -/
theorem new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hv : VgEncapsChecks) (bytes : Slice U8)
    (hH : ∀ dk : DkBytes, dk.val = bytes.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (dkEk (toVec 2400 dk.val dk.property)) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.DecapsulationKey.new params bytes ⦃ r =>
      if hl : bytes.length = 2400 then
        match r with
        | .Ok k => Accepted (toVec 2400 bytes.val hl) ∧ KeyHolds k (toVec 2400 bytes.val hl) ∧
            k.seed.held = 0#usize
        | .Err _ => ¬ Accepted (toVec 2400 bytes.val hl)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.new
  by_cases hl : bytes.length = 2400
  · simp only [params_dk, mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    set dk := Std.Array.make 2400#usize bytes.val hl
    unfold mid.mlkem.DecapKey.parse
    step with new_secret_spec h
    simp only [mid.mlkem.MlKem768.params]
    have hdk : toVec 2400 dk.val dk.property = toVec 2400 bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with parse_mitigated_fips hs h3 _ base_is768 dk (hH dk (Std.Array.make_val _ _ _)) as ⟨r, hr⟩
    rw [hdk] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key =>
      obtain ⟨hacc, hkey⟩ := hr
      step with from_parts_spec h hv key _ hkey none as ⟨k, hk1, hk2, hk3, _⟩
      exact ⟨hacc, ⟨by rw [hk1]; exact hkey, hacc.1, hk2⟩, by simpa using hk3⟩
  · simp only [params_dk, mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `DecapsulationKey::to_bytes` of a key holding `D` writes `D`. -/
theorem to_bytes_spec (h : Runs) (k : high.kem.DecapsulationKey alg) (D : 𝔹 2400) (hk : KeyHolds k D) :
    high.kem.DecapsulationKey.to_bytes params k ⦃ b => toVec 2400 b.val b.property = D ⦄ := by
  unfold high.kem.DecapsulationKey.to_bytes mid.mlkem.DecapKey.as_bytes
  step with new_secret_spec h
  apply WP.spec_mono (encode_spec _ base_is768 k.key)
  intro b hb
  rw [hb]
  exact hk.key.bytes

/-! ## Ciphertexts -/

/-- `Ciphertext::new` refuses all but 1,088 bytes, and holds those. -/
theorem ciphertext_new_spec (bytes : Slice U8) :
    high.kem.Ciphertext.new alg bytes ⦃ r =>
      if bytes.length = 1088 then ∃ c, r = .Ok c ∧ c.val = bytes.val else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  rw [alg_parse_ciphertext]
  simp only [mid.mlkem.Ciphertext.from_slice, params_ct, mid.mlkem.FixedArray.array]
  by_cases hl : bytes.length = 1088 <;> simp [hl]

/-- `Ciphertext::as_ref` is its bytes. -/
theorem ciphertext_as_ref_spec (c : high.kem.Ciphertext alg) :
    high.kem.Ciphertext.as_ref alg c ⦃ s => s.val = c.val ⦄ := by
  unfold high.kem.Ciphertext.as_ref
  rw [alg_ciphertext_as_ref]
  exact Array.Insts.CoreConvertAsRefSlice.as_ref.spec c

/-- `SharedSecret::as_ref` is its bytes. -/
theorem shared_secret_as_ref_spec (ss : high.kem.SharedSecret alg) :
    high.kem.SharedSecret.as_ref alg ss = ok (Std.Array.to_slice ss) := by
  unfold high.kem.SharedSecret.as_ref
  rw [alg_shared_secret_as_ref, bind_ok]

end MlKemApi

end rind.x86_64
