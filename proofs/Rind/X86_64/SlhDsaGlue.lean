module
public import Rind.X86_64.Shake4xAvx2
public import Rind.X86_64.Shake8Avx512
public import Rind.X86_64.SlhDsaShake
public import Rind.X86_64.Sha
public import Rind.X86_64.ShaBlocks
@[expose] public section

/-! SLH-DSA's four- and eight-lane SHAKE256 dispatch is translated with
its kernels. `SlhDsa.FunsExternal` imports this module, so the translation
reads those kernels through the imports above; `SlhDsaGlueSpec` proves
the translated eight-way SHA-256 finish. -/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.SlhDsaGlue

open rind.x86_64.slhdsa

open SlhDsaShake

/-! ## The SHAKE256 kernels -/

/-- Four-lane dispatch, which `batch4` calls. -/
abbrev keccak4x {P : Usize} : KernelFn 4#usize P :=
  low.generic.keccak4x.sha3_keccak4x_shake256

/-- Eight-lane dispatch, which `batch8` calls. -/
abbrev keccak8x {P : Usize} : KernelFn 8#usize P :=
  low.generic.keccak4x.sha3_keccak8x_shake256

theorem keccak4x_kernel (h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out hP hlen
  obtain ⟨-, -, ⟨a, ha⟩, ⟨v, hv⟩⟩ := h
  unfold keccak4x low.generic.keccak4x.sha3_keccak4x_shake256
  rw [ha, bind_ok]
  cases a with
  | none => simp
  | some _ =>
    simp only [low.x86_64.sha3_keccak4x_avx2.sha3_keccak4x_shake256]
    rw [hv, bind_ok]
    cases v with
    | some _ =>
      simp only
      step with keccak4x.shake256_vl_spec full hP hlen out as ⟨r, hr⟩
      exact fun _ => hr
    | none =>
      simp only
      step with keccak4x.shake256_spec full hP hlen out as ⟨r, hr⟩
      exact fun _ => hr

theorem keccak8x_kernel (h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
  intro full out hP hlen
  obtain ⟨-, -, -, ⟨v, hv⟩⟩ := h
  unfold keccak8x low.generic.keccak4x.sha3_keccak8x_shake256
  rw [hv, bind_ok]
  cases v with
  | some _ =>
    simp only [low.x86_64.sha3_keccak8_f1600.sha3_keccak8x_shake256]
    step with keccak8.shake256_spec full hP hlen out as ⟨r, hr⟩
    exact fun _ => hr
  | none => simp

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b := by
  obtain ⟨t, ht⟩ := h.2.2.2
  exact ⟨t.isSome, by simp [low.generic.keccak4x.sha3_keccak8x_available, ht, core.option.Option.is_some]⟩

end rind.x86_64.SlhDsaGlue
