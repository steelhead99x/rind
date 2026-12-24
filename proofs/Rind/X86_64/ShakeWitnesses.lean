module
public import Rind.HypothesisWitness
public import Rind.X86_64.Shake8Avx512
@[expose] public section

open Aeneas Aeneas.Std rind.spec
namespace rind.x86_64.witness

private abbrev inputs (n : Usize) :=
  Array.repeat n (Array.repeat 1#usize (Array.repeat 8#usize 0#u8).to_slice)

private theorem parts (n : Usize) (hn : 0 < n.val) : keccak4x.Parts (inputs n) := by
  intro q hq i hi
  rw [Array.repeat_val, List.getElem!_replicate _ hi, List.getElem!_replicate _ hn]
  change q < 1 at hq
  have : q = 0 := by omega
  subst q
  exact ⟨rfl, by decide⟩

theorem shake256x4 : hypotheses_of% keccak4x.shake256_spec :=
  ⟨1#usize, inputs 4#usize, parts _ (by decide), by decide,
    Array.repeat 4#usize (Array.repeat 32#usize 0#u8), trivial⟩

theorem shake256x4Vl : hypotheses_of% keccak4x.shake256_vl_spec :=
  ⟨1#usize, inputs 4#usize, parts _ (by decide), by decide,
    Array.repeat 4#usize (Array.repeat 32#usize 0#u8), trivial⟩

theorem shake256x8 : hypotheses_of% keccak8.shake256_spec :=
  ⟨1#usize, inputs 8#usize, parts _ (by decide), by decide,
    Array.repeat 8#usize (Array.repeat 32#usize 0#u8), trivial⟩

end rind.x86_64.witness
