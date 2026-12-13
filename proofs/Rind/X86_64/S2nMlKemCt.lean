module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.S2nMlKem
public import RindIsa.X86_64.S2nKeccak4
@[expose] public section

/-!
# Constant time of s2n-bignum's AVX2 ML-KEM and four-way Keccak blocks

The listed registers are the pointers in each `asm!` block's operands.
All memory may differ and shared inputs may overlap. Four-way Keccak
also uses the stack and loops on a public round count in R10.
-/

namespace rind.x86_64.s2n

open VG Rind.X86_64.S2nMlKem taint

/-- Branches and addresses of `mlkem_ntt` depend only on its pointers. -/
theorem mlkem_ntt_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi])) ntt :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_intt` depend only on its pointers. -/
theorem mlkem_intt_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi])) intt :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_basemul_k2` depend only on its pointers. -/
theorem mlkem_basemul_k2_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi, .rdx, .rcx])) (baseMul 2) :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_basemul_k3` depend only on its pointers. -/
theorem mlkem_basemul_k3_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi, .rdx, .rcx])) (baseMul 3) :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_basemul_k4` depend only on its pointers. -/
theorem mlkem_basemul_k4_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi, .rdx, .rcx])) (baseMul 4) :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_mulcache_compute` depend only on its pointers. -/
theorem mlkem_mulcache_compute_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi, .rdx])) mulcache :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_tomont` depend only on its pointers. -/
theorem mlkem_tomont_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi])) toMont :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_frombytes` depend only on its pointers. -/
theorem mlkem_frombytes_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi])) fromBytes :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_tobytes` depend only on its pointers. -/
theorem mlkem_tobytes_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi])) toBytes :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `mlkem_unpack` depend only on its pointers. -/
theorem mlkem_unpack_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi])) unpack :=
  constantTime_of_regs (by decide +kernel)

/-- Branches and addresses of `sha3_keccak4_f1600_alt` depend only on its pointers. -/
theorem sha3_keccak4_f1600_alt_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] (entry [.rdi, .rsi, .rdx, .rcx, .rsp])) Rind.X86_64.S2nKeccak4.prog :=
  constantTime_of_regs (by decide +kernel)

end rind.x86_64.s2n
