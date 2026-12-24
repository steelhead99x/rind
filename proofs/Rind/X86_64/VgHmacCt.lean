module
import Rind.Program
public import Rind.Leakage
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Hmac.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.HmacSha384.X86_64
import all Rind.VgAudit.Artifacts.HmacSha512.X86_64
import all VgOwned.Artifacts.HmacSha384.X86_64
import all VgOwned.Artifacts.HmacSha512.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The key is secret, but not its length.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Both variants use two 192-byte streaming states and a variable-length secret key. -/
@[expose] def hmacInitInputs : rind.leakage.Inputs X86_64.isa :=
  rind.leakage.inputs X86_64.abi 3136 { params := [
    ("inner", .array true .u8 192), ("outer", .array true .u8 192),
    ("key", .slice false .u8 "key_len")] }

@[expose] noncomputable def hmacSha384InitProgram :=
  specialize_program% whnf (Cosim.ProgsX86_64.hmacInit "sha384" 48 Spec.Sha512.H0_384)

theorem vg_hmac_sha384_init_avx512_ct :
    ConstantTime X86_64.isa hmacInitInputs.pre
      hmacInitInputs.pub
      hmacSha384InitProgram :=
  rind.vg.x86_64.vg_hmac_sha384_init_avx512.ct

theorem vg_hmac_sha384_init_avx512_ct.witness : hypotheses_of% vg_hmac_sha384_init_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_hmac_sha384_init_avx512.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def hmacSha512InitProgram :=
  specialize_program% whnf (Cosim.ProgsX86_64.hmacInit "sha512" 64 Spec.Sha512.H0_512)

theorem vg_hmac_sha512_init_avx512_ct :
    ConstantTime X86_64.isa hmacInitInputs.pre
      hmacInitInputs.pub
      hmacSha512InitProgram :=
  rind.vg.x86_64.vg_hmac_sha512_init_avx512.ct

theorem vg_hmac_sha512_init_avx512_ct.witness : hypotheses_of% vg_hmac_sha512_init_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_hmac_sha512_init_avx512.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
