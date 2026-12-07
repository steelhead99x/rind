module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.AesGcmAvx512
@[expose] public section

open VG VG.X86_64 Rind.X86_64.AesGcmAvx512 rind.x86_64.taint

/-!
# rind's copies of BoringSSL's AVX-512 AES-GCM update kernels run in constant time

`enc_update_constant_time` and `dec_update_constant_time`: the programs
`RindIsa/X86_64/AesGcmAvx512.lean` gives as `encUpdate` and `decUpdate`, the
bodies of rind's naked functions
`low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512` and
`aes_gcm_dec_update_vaes_avx512` before their `ret` (`admin/prove lean` checks
that body then `ret` is the machine code rind's Linux release build emits,
but the trace here ends before the return's stack read and jump), take the
same branches, access the same addresses, and mask their last partial
vector's load and store by the same opmask in any two runs that both
finish without a fault in rind's extension of VG's x86_64 model that agree
on the arguments `rdi`, `rsi`, `rdx`, `rcx`, `r8`, and `r9` (the data, the
key's length, the data's length, and the addresses of the key, the counter
block and GHASH accumulator, and the key powers) and the stack pointer
(`Pub`): whatever the key, counter block, accumulator, key powers, and data.
Their statics are read by RIP-relative addressing, whose leak is the same in
every run, and the mask is the data's length's low bits (`bzhi`), which
`check` (`Rind/X86_64/Taint.lean`) follows into `k1` and `k2` through `kmovq`; it
shows all of it in a computation the kernel checks.

That the kernels compute GCM's update is not yet proven: the quest
`quest/m4/verified/aes-gcm-x86-vaes.md` owns that.
-/

namespace rind.x86_64.aesgcmavx512asm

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

theorem check_enc_update : (check [] encUpdate start).isSome = true := by decide +kernel

theorem check_dec_update : (check [] decUpdate start).isSome = true := by decide +kernel

/-- The AVX-512 encrypting update's trace of branches and addresses depends only
on its arguments and the stack pointer. -/
theorem enc_update_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Pub encUpdate := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_enc_update
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_pub hp) e₁ e₂

/-- The AVX-512 decrypting update's trace of branches and addresses depends only
on its arguments and the stack pointer. -/
theorem dec_update_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Pub decUpdate := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_dec_update
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_pub hp) e₁ e₂

end rind.x86_64.aesgcmavx512asm

/-- info: 'rind.x86_64.aesgcmavx512asm.enc_update_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.enc_update_constant_time

/-- info: 'rind.x86_64.aesgcmavx512asm.dec_update_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.dec_update_constant_time
