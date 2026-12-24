module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.Framework.AArch64.StraightV

/-! # The implementations of `AesGcm` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.AesGcm.AArch64

def aes : Proof.AesGcm.AArch64.GcmVariant := ⟨.aese, .aese, .aes, false⟩

def aesSha3 : Proof.AesGcm.AArch64.GcmVariant := ⟨.aese, .aese, .aes, true⟩

end VG.Proof.Variants.AesGcm.AArch64
