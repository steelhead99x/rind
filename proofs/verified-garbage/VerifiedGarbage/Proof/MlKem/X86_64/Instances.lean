module

public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
public import VerifiedGarbage.Proof.MlKem.X86_64.EncBase
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
public import VerifiedGarbage.Proof.MlKem.X86_64.Top768
public import VerifiedGarbage.Impl.MlKem.X86_64.EncapsHP16
meta import VerifiedGarbage.Proof.MlKem.X86_64.Top768
import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
meta import VerifiedGarbage.Proof.MlKem.X86_64.DjP16
import VerifiedGarbage.Impl.MlKem.X86_64.KeyGenH16

/-!
# ML-KEM on x86-64: the stack pointer, for each implementation of `Sample4`

That no instruction of ML-KEM-768's and ML-KEM-1024's functions writes the
stack pointer, made with any implementation `v` of the four-way sampler,
which `Generic/MlKemSample4/X86_64/MlKem.lean` registers.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

theorem keyGen_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.keyGen v.callee).all (fun i => !X86_64.isa.writesSp i) = true :=
  keyGenHSel_sp v (fun b p B P => by kgh_sp v b p B P kgRows768)
    (keyGenSel_sp v (fun _ c S => by s16_sp v c S kpke768) (by s4_sp v))

theorem encapsH_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.encapsH v.callee).all (fun i => !X86_64.isa.writesSp i) = true :=
  encapsHPSel_sp v (fun g p G P => by ecp_sp v g p G P kpke768)
    (encapsHSel_sp v (fun _ c S => by s16_sp v c S kpke768) (by s4_sp v))

theorem encaps_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.encaps v.callee).all (fun i => !X86_64.isa.writesSp i) = true :=
  encapsSel_of (P := fun c => c.all (fun i => !X86_64.isa.writesSp i) = true) v (fun h => absurd h (by decide))
    (fun _ c b S B => by ek16_sp v c b S B kpke768) (by s4_sp v)

theorem decaps_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.decaps v.callee).all (fun i => !X86_64.isa.writesSp i) = true :=
  decapsSel_of (P := fun c => c.all (fun i => !X86_64.isa.writesSp i) = true) v (fun b B => by ek16_sp v b b B B kpke768)
    (fun _ c b S B => by ek16_sp v c b S B kpke768) (by s4_sp v)

end VG.Proof.MlKem.X86_64
