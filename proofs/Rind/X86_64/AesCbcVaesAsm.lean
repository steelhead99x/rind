module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.AesCbcVaes
@[expose] public section

open VG VG.X86_64 Rind.X86_64.AesCbcVaes rind.x86_64.taint

/-!
# rind's AES-CBC decryption on VAES runs in constant time

`constant_time`: the program `RindIsa/X86_64/AesCbcVaes.lean` gives as
`prog`, the body of rind's naked function
`low::x86_64::aes_cbc::aes_cbc_decrypt_vaes` before its `ret` (`admin/prove
lean` checks that body then `ret` is the machine code rind's Linux release
build emits, but the trace here ends before the return's stack read and
jump), takes the same branches and accesses the same addresses in any two
runs that both finish without a fault in rind's extension of VG's x86_64
model that agree on the arguments `rdi`, `rsi`, `rdx`, `rcx`, `r8`, and `r9`
(the schedule, the round count, the chaining value's address, the data, the
block count, and the scratch) and the stack pointer (`Pub`): whatever the key
schedule, chaining value, and data. `check` (`Rind/X86_64/Taint.lean`) shows
it in a computation the kernel checks.

That it computes CBC decryption, `Rind.Spec.Cbc.aesDecryptInvContract`, is
`Rind.X86_64.AesCbcVaes.correct` (`Rind/X86_64/AesCbcVaesCorrect.lean`).
-/

namespace rind.x86_64.aescbcvaesasm

/-- What two runs are known to agree on at the start: `rcx`, `rdx`, `rsp`,
`rsi`, `rdi`, `r8`, and `r9`. -/
def start : Taint := ⟨2 ^ 1 + 2 ^ 2 + 2 ^ 4 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8 + 2 ^ 9, false, false, 0⟩

/-- Two states agree on the arguments and the stack pointer. -/
def Pub (s₁ s₂ : Rind.X86_64.State) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧
    s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧ s₁.vg.gpr .rcx = s₂.vg.gpr .rcx ∧
    s₁.vg.gpr .r8 = s₂.vg.gpr .r8 ∧ s₁.vg.gpr .r9 = s₂.vg.gpr .r9 ∧
    s₁.vg.gpr .rsp = s₂.vg.gpr .rsp

theorem agree_of_pub {s₁ s₂ : Rind.X86_64.State} (h : Pub s₁ s₂) : Agree [] start s₁ s₂ := by
  obtain ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide), fun hf => absurd hf (by decide),
    fun n hn => by simp at hn⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

theorem check_prog : (check [] prog start).isSome = true := by decide +kernel

/-- The decryption's trace of branches and addresses depends only on its
arguments and the stack pointer. -/
theorem constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Pub prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_prog
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_pub hp) e₁ e₂

/-- The CBC contract makes every argument and the stack pointer public. -/
theorem contract_constant_time : ConstantTime Rind.X86_64.isa contract.pre contract.pub prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp h₁ h₂
  have hdi : (s₁.vg.gpr .rdi).setWidth 64 = (s₂.vg.gpr .rdi).setWidth 64 := hp.2.1 0 rfl
  have hsi : (s₁.vg.gpr .rsi).setWidth 64 = (s₂.vg.gpr .rsi).setWidth 64 := hp.2.1 1 rfl
  have hdx : (s₁.vg.gpr .rdx).setWidth 64 = (s₂.vg.gpr .rdx).setWidth 64 := hp.2.1 2 rfl
  have hcx : (s₁.vg.gpr .rcx).setWidth 64 = (s₂.vg.gpr .rcx).setWidth 64 := hp.2.1 3 rfl
  have h8 : (s₁.vg.gpr .r8).setWidth 64 = (s₂.vg.gpr .r8).setWidth 64 := hp.2.1 4 rfl
  have h9 : (s₁.vg.gpr .r9).setWidth 64 = (s₂.vg.gpr .r9).setWidth 64 := hp.2.1 5 rfl
  simp only [BitVec.setWidth_eq] at hdi hsi hdx hcx h8 h9
  exact constant_time s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial ⟨hdi, hsi, hdx, hcx, h8, h9, hp.1.1⟩ h₁ h₂

end rind.x86_64.aescbcvaesasm

/-- info: 'rind.x86_64.aescbcvaesasm.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aescbcvaesasm.constant_time
