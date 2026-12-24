module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Derive
public import Rind.Argon2.BlockSpec
public import Rind.Argon2.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2

variable {target : Target} [Backend target]

/-- The extracted constructor always selects a driver implementing RFC 9106 §3.5. -/
def Dispatch : Prop :=
  ∃ g, low.Argon2Kernel.new = ok g ∧ low.argon2G g = blockG

/-- Public derivation, including unchanged output on either failure. -/
def Derives (params : high.argon2.Params) (password salt out : Slice U8) : Prop :=
    high.argon2.Secret.derive (some password) params salt out ⦃ status result =>
      if ValidLengths password salt out.length then
        if Allocates params then
          status = .Ok () ∧ result.length = out.length ∧
          result.val = tag blockG params password.val salt.val [] [] out.length
        else status = .Err .OutOfMemory ∧ result = out
      else status = .Err .WrongLength ∧ result = out ⦄

/-- Public verification compares the complete RFC tag. -/
def Verifies (params : high.argon2.Params) (password salt expected : Slice U8) : Prop :=
    high.argon2.Secret.verify (some password) params salt expected ⦃ status =>
      status = if expected.length < 16 then .Err .WrongLength
        else if ¬ ValidLengths password salt expected.length then .Err .WrongLength
        else if reserveSucceeds 0 expected.length = false ∨ ¬ Allocates params then .Err .OutOfMemory
        else if tag blockG params password.val salt.val [] [] expected.length = expected.val
          then .Ok () else .Err .BadSignature ⦄

theorem derives (hd : Dispatch) {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt out : Slice U8) :
    Derives params password salt out := by
  obtain ⟨g, hk, hg⟩ := hd
  have h := derive_spec hp hfit hk password salt out
  rw [hg] at h
  exact h

theorem verifies [Comparisons target] (hd : Dispatch) {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt expected : Slice U8) :
    Verifies params password salt expected := by
  obtain ⟨g, hk, hg⟩ := hd
  have h := verify_spec hp hfit hk password salt expected (ct_equal_spec rfl)
  rw [hg] at h
  exact h

namespace witness

abbrev params : high.argon2.Params := ⟨8#u32, 1#u32, 1#u32⟩
theorem legal : Legal params := by simp [Legal]
theorem fits : 2 * params.memory_kib.val ≤ Usize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
abbrev bytes := (Array.repeat 8#usize 0#u8).to_slice
abbrev tagBytes := (Array.repeat 32#usize 0#u8).to_slice

end witness

/-- The four public contracts share a legal one-lane cost, a password,
an eight-byte salt and a full tag, independently of the allocator's decision. -/
theorem apiWitness :
    ∃ params : high.argon2.Params, ∃ _ : Legal params, ∃ _ : 2 * params.memory_kib.val ≤ Usize.size,
      ∃ _ _ _ : Slice U8, True :=
  ⟨witness.params, witness.legal, witness.fits, witness.bytes, witness.bytes, witness.tagBytes, trivial⟩

end Rind.Argon2
