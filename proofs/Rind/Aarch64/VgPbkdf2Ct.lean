module
import Rind.Program
public import Rind.Leakage
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64
public import VerifiedGarbage.Spec.Pbkdf2.Generic
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
import all Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
import all VgOwned.Artifacts.Pbkdf2Sha1.AArch64
import all VgOwned.Artifacts.Pbkdf2Sha256.AArch64
import all VgOwned.Artifacts.Pbkdf2Sha384.AArch64
import all VgOwned.Artifacts.Pbkdf2Sha512.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The password and salt are secret. Their lengths and the iteration count are
public, as are the addresses of the indirect callees.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The public indirect callees, stack footprint and lengths for the registered variant. -/
@[expose] def pbkdf2CtInputs (hash family suffix : String) (digest scratch state : Nat) :
    Inputs AArch64.isa :=
  let abi := AArch64.abi.withFns ["vg_" ++ family ++ "_update_scratch" ++ suffix,
    "vg_" ++ family ++ "_finalize_scratch" ++ suffix,
    "vg_hmac_" ++ hash ++ "_init_scratch" ++ suffix,
    "vg_hmac_" ++ hash ++ "_finalize_scratch" ++ suffix,
    "vg_" ++ family ++ "_compress" ++ suffix]
  inputs abi (16 + 8 * (scratch + state) + 64)
    { params := [("password", .slice false .u8 "password_len"), ("salt", .slice false .u8 "salt_len"),
      ("c", .int .u32 true), ("out", .slice true .u8 "out_len")] }
    (fun _ _ _ _ c _ outLen _ => 0 < c.toNat ∧ outLen.toNat ≤ (2 ^ 32 - 1) * digest)

@[expose] noncomputable def pbkdf2Sha1Program :=
  specialize_program% whnf Cosim.Progs.pbkdf2 "sha1" "sha1" "_sha2" Impl.Sha1.AArch64.Stream.params 20 56
        Impl.Sha1.AArch64.Stream.init Impl.Sha1.AArch64.Sha2.compress

theorem vg_pbkdf2_hmac_sha1_sha2_ct :
    ConstantTime AArch64.isa (pbkdf2CtInputs "sha1" "sha1" "_sha2" 20 56 84).pre
      (pbkdf2CtInputs "sha1" "sha1" "_sha2" 20 56 84).pub
      pbkdf2Sha1Program :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha1_sha2.ct

theorem vg_pbkdf2_hmac_sha1_sha2_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha1_sha2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha1_sha2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def pbkdf2Sha256Program :=
  specialize_program% whnf Cosim.Progs.pbkdf2 "sha256" "sha256" "_sha2" Impl.Sha256.AArch64.Stream.params 32 104
        Impl.Sha256.AArch64.Stream.init Impl.Sha256.AArch64.Sha2.compress

theorem vg_pbkdf2_hmac_sha256_sha2_ct :
    ConstantTime AArch64.isa (pbkdf2CtInputs "sha256" "sha256" "_sha2" 32 104 96).pre
      (pbkdf2CtInputs "sha256" "sha256" "_sha2" 32 104 96).pub
      pbkdf2Sha256Program :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha256_sha2.ct

theorem vg_pbkdf2_hmac_sha256_sha2_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha256_sha2_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha256_sha2.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def pbkdf2Sha384Program :=
  specialize_program% whnf Cosim.Progs.pbkdf2 "sha384" "sha512" "_sha512" Impl.Sha512.AArch64.Stream.params 48 234
        (Impl.Sha512.AArch64.Stream.init Spec.Sha512.H0_384) Impl.Sha512.AArch64.Sha3.compress

theorem vg_pbkdf2_hmac_sha384_sha512_ct :
    ConstantTime AArch64.isa (pbkdf2CtInputs "sha384" "sha512" "_sha512" 48 234 192).pre
      (pbkdf2CtInputs "sha384" "sha512" "_sha512" 48 234 192).pub
      pbkdf2Sha384Program :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha384_sha512.ct

theorem vg_pbkdf2_hmac_sha384_sha512_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha384_sha512_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha384_sha512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def pbkdf2Sha512Program :=
  specialize_program% whnf Cosim.Progs.pbkdf2 "sha512" "sha512" "_sha512" Impl.Sha512.AArch64.Stream.params 64 234
        (Impl.Sha512.AArch64.Stream.init Spec.Sha512.H0_512) Impl.Sha512.AArch64.Sha3.compress

theorem vg_pbkdf2_hmac_sha512_sha512_ct :
    ConstantTime AArch64.isa (pbkdf2CtInputs "sha512" "sha512" "_sha512" 64 234 192).pre
      (pbkdf2CtInputs "sha512" "sha512" "_sha512" 64 234 192).pub
      pbkdf2Sha512Program :=
  rind.vg.aarch64.vg_pbkdf2_hmac_sha512_sha512.ct

theorem vg_pbkdf2_hmac_sha512_sha512_ct.witness : hypotheses_of% vg_pbkdf2_hmac_sha512_sha512_ct :=
  rind.vg.paired rind.vg.aarch64.vg_pbkdf2_hmac_sha512_sha512.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
