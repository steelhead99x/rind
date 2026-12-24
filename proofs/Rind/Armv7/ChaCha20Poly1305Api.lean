module
public import Rind.Spec
public import Rind.Armv7.AeadDispatch
@[expose] public section
open rind.armv7.chacha20 rind.armv7.symmetric
open Aeneas Aeneas.Std Result

namespace rind.armv7.chacha20poly1305

abbrev bytes (s : List U8) := s.map (·.bv)

def disjoint (base size otherBase otherSize : Nat) : Prop :=
  size = 0 ∨ otherSize = 0 ∨ base + size ≤ otherBase ∨ otherBase + otherSize ≤ base

-- `low::portable::mac_poly1305::state_t` stores 25 u64 limbs in `block_state` itself.
abbrev blockStateBytes : Nat := 25 * 8

/-- The AAD, in-place message and HACL* block state occupy disjoint live ranges
in the same 32-bit address space. Aeneas models the bytes without addresses. -/
def JointInputs (aad message : Slice U8) : Prop :=
  ∃ aadBase messageBase stateBase : Nat,
    aadBase + aad.length ≤ 2 ^ 32 ∧ messageBase + message.length ≤ 2 ^ 32 ∧
    stateBase + blockStateBytes ≤ 2 ^ 32 ∧
    disjoint aadBase aad.length messageBase message.length ∧
    disjoint aadBase aad.length stateBase blockStateBytes ∧
    disjoint messageBase message.length stateBase blockStateBytes

/-- `JointInputs` limits only the two lengths: live ranges cannot overlap, so
they fit the address space together, and any that fit can be laid end to end. -/
theorem jointInputs_iff {aad message : Slice U8} :
    JointInputs aad message ↔ aad.length + message.length + blockStateBytes ≤ 2 ^ 32 := by
  simp only [JointInputs, disjoint, blockStateBytes]
  constructor
  · rintro ⟨a, m, s, ha, hm, hs, ham, has, hms⟩
    omega
  · intro fit
    exact ⟨0, aad.length, aad.length + message.length, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The complete RFC 8439 MAC input fits HACL*'s cumulative length limit. -/
def MacFits (aad ciphertext : Slice U8) : Prop :=
  (rind.spec.chacha20poly1305.macData (bytes aad.val) (bytes ciphertext.val)).length ≤ U32.max

/-- Every update through the end of the RFC 8439 MAC input fits HACL*'s
cumulative length limit, including the two paddings and the length fields. -/
theorem macData_fits (aad ciphertext : Slice U8) (live : JointInputs aad ciphertext) :
    MacFits aad ciphertext := by
  have fit : aad.length + ciphertext.length + 25 * 8 ≤ 2 ^ 32 := jointInputs_iff.1 live
  simp only [MacFits, rind.spec.chacha20poly1305.macData, rind.exec.bytesLE_eq, rind.spec.chacha20poly1305.pad16,
    List.length_append, List.length_replicate, BitVec.toLEBytes_length, List.length_map,
    Slice.length, U32.max_eq] at fit ⊢
  omega

/-- Reserving block zero for Poly1305 leaves room for every message whose MAC
input fits HACL*'s length limit. -/
theorem check_counter_spec (aad message : Slice U8) (hfit : MacFits aad message) :
    mid.chacha20.check_counter 1#u32 message.len ⦃ r => r = .Ok () ⦄ := by
  have hl : message.len.val < 2 ^ 32 := by
    simp only [MacFits, rind.spec.chacha20poly1305.macData, rind.exec.bytesLE_eq, List.length_append,
      List.length_map, U32.max_eq] at hfit
    rw [Slice.len_val, Slice.length]
    omega
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 1#u32 : U64).val = 1 := rfl
  have hm : (message.len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits =
      (message.len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]
    apply Nat.mod_eq_of_lt
    omega
  step*

/-- A prefix of a live message is live alongside the same AAD and state. -/
theorem JointInputs.prefix {aad message : Slice U8} (live : JointInputs aad message) (part : Slice U8)
    (hl : part.length ≤ message.length) : JointInputs aad part :=
  jointInputs_iff.2 (by have := jointInputs_iff.1 live; omega)

end rind.armv7.chacha20poly1305
