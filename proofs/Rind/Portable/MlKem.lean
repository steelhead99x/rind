module
public import Rind.Portable.MlKemApi
public import Rind.PanicFree
@[expose] public section
open Aeneas Aeneas.Std Result Spec.MLKEM rind.portable.mlkem

namespace rind.portable.MlKemApi

/-! The shared API proof splits on each CPU probe. The portable Rust, which
the portable backend and armv7 run, asks the CPU nothing and always returns
`none`, including at rank three, so every probe `MlKemLayout` states holds
outright. `admin/prove` writes armv7's copy of this file. -/

/-- Every parameter set uses rind's portable arithmetic in both directions. -/
theorem portable_dispatch (ps : ParameterSet) :
    MlKemLayout.Simd ∧ VgKeyPairChecks ps ∧ MlKemKem.VgEncapsChecks ps ∧
    mid.mlkem.vg_key_pair (base ps) = ok none ∧ mid.mlkem.vg_encaps (base ps) = ok none := by
  refine ⟨trivial, trivial, trivial, ?_, (MlKemKem.vg_encaps_none_iff ps _ (base_set ps)).2 trivial⟩
  unfold mid.mlkem.vg_key_pair
  simp only [(base_set _).K, bind_ok]
  cases ps <;> rfl

end rind.portable.MlKemApi

/-! ## Panic freedom without CPU assumptions -/

namespace rind.portable
open rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.portable.mlkem
open MlKemApi MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open scoped Spec.Notations

theorem mlkem_ciphertext_new_panic_free (ps : ParameterSet) (bytes : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (alg ps).inst bytes) :=
  .of_spec (ciphertext_new_spec ps bytes)

/-- `EncapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_encapsulation_key_new_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (bytes : Slice U8) :
    PanicFree (high.kem.EncapsulationKey.new (alg ps).inst bytes) := by
  obtain ⟨hs, -, hv, -, -⟩ := portable_dispatch ps
  obtain ⟨h1, h2⟩ := encapsulation_key_new_fips h hs h3 ps hv bytes
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hvg hl hkc
  by_contra hH
  exact hpf (.of_dspec (h2 hvg hl hkc hH))

/-- `DecapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulation_key_new_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (bytes : Slice U8) :
    PanicFree (high.kem.DecapsulationKey.new (high.kem.mlkemSet (params ps)) bytes) := by
  obtain ⟨hs, -, hv, -, -⟩ := portable_dispatch ps
  obtain ⟨h1, h2⟩ := new_fips h hs h3 ps hv bytes
  exact Classical.byContradiction fun hpf => hpf (.of_dspec (h2 fun hH => hpf (.of_spec (h1 hH))))

/-- Decapsulating any ciphertext never panics, with a key that holds `D`: it
returns, or diverges only where FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulate_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : high.kem.Impl.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (c : (alg ps).Ciphertext) :
    PanicFree (high.kem.DecapsulationKey.decapsulate (alg ps).inst sk c) := by
  obtain ⟨hs, hkc, -, -, -⟩ := portable_dispatch ps
  have hd := decapsulate_fips h hs h3 ps sk (fun _ _ => hkc) D hk c
  refine Classical.byContradiction fun hpf => hpf (.of_spec (hd.1 ?_))
  intro hn1 hn2
  by_contra hH
  exact hpf (.of_dspec (hd.2 hn1 hn2 hH))

end rind.portable
