import Rind.Keccak
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.DSimpPercent
import Rind.SymCrypt.MlKem

/-! SymCrypt's spec-test callers retain its sponge, padding, and sampler.
Only the permutation is replaced, using its equality on every input state. -/

namespace rind.spec

open Spec Spec.SHA3

private def stringToLanes (S : Vector Bool b) : List (BitVec 64) :=
  (List.range 25).map fun i => BitVec.ofFnLE fun j => S[64 * i + j.val]!

private theorem unpack_pack (S : Vector Bool b) : lanesToString (stringToLanes S) = S := by
  ext i hi
  change i < 1600 at hi
  simp only [lanesToString, Vector.getElem_ofFn, stringToLanes]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, BitVec.getLsbD_ofFnLE, show i % 64 < 64 by omega,
    dite_true]
  rw [show 64 * (i / 64) + i % 64 = i by omega, getElem!_pos S i hi]

private def permute (S : Vector Bool b) := lanesToString (keccak 24 (stringToLanes S))

@[csimp] private theorem compile_permutation : KECCAK_f = permute := by
  funext S
  rw [permute, keccak_eq_KECCAK_f, unpack_pack]

end rind.spec

namespace Spec.SHA3

-- Expose the permutation to compiler simplification at the test entry points.
-- Imported definitions have already been compiled with the bit permutation.
private def sha3_256C {n} (s : 𝔹 n) := dsimp% only [sha3_256, SHA3_256, KECCAK] sha3_256 s
private def shake128C {n} (s : 𝔹 n) (d : Nat) := dsimp% only [shake128, SHAKE128, KECCAK] shake128 s d
private def shake256C {n} (s : 𝔹 n) (d : Nat) := dsimp% only [shake256, SHAKE256, KECCAK] shake256 s d

@[csimp] private theorem compile_sha3_256 : @sha3_256 = @sha3_256C := rfl
@[csimp] private theorem compile_shake128 : @shake128 = @shake128C := rfl
@[csimp] private theorem compile_shake256 : @shake256 = @shake256C := rfl

end Spec.SHA3

namespace Spec.MLKEM

open SHA3

@[csimp] private theorem compile_H : @H = @sha3_256C := rfl
private def JC {n} (s : 𝔹 n) := dsimp% only [J, shake256, SHAKE256, KECCAK] J s
private def GC {n} (s : 𝔹 n) := dsimp% (zeta := false) only [G, sha3_512, SHA3_512, KECCAK] G s
private def PRFC (η : Η) (s : 𝔹 32) (b : Byte) :=
  dsimp% only [PRF, shake256, SHAKE256, KECCAK] PRF η s b
private def sampleNTTC (s : 𝔹 34) :=
  dsimp% (zeta := false) only [SampleNTT, XOF.Absorb, XOF.Squeeze, SHAKE128.absorb, SHAKE128.squeeze]
    SampleNTT s

private def decapsKeyCheckC (p : ParameterSet) (dk : 𝔹 (768 * k p + 96)) :=
  dsimp% only [Decaps.KeyCheck] Decaps.KeyCheck p dk

@[csimp] private theorem compile_J : @J = @JC := rfl
@[csimp] private theorem compile_G : @G = @GC := rfl
@[csimp] private theorem compile_PRF : PRF = PRFC := rfl
@[csimp] private theorem compile_sampleNTT : SampleNTT = sampleNTTC := rfl
@[csimp] private theorem compile_decapsKeyCheck : Decaps.KeyCheck = decapsKeyCheckC := rfl

end Spec.MLKEM
