module

public import VerifiedGarbage.Proof.Aes.X86_64.Variant

/-! # The implementations of `AesCtr32` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.AesCtr32.X86_64

open VG.Proof.Aes.X86_64

def aesNi : Ctr32Impl := .aesni

def vaes : Ctr32Impl := .vaes

end VG.Proof.Variants.AesCtr32.X86_64
