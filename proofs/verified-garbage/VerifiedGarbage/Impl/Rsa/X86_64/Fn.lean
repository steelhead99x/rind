module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Rsa.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv
public import VerifiedGarbage.Impl.Rsa.X86_64.Crt
public import VerifiedGarbage.Impl.Rsa.X86_64.Checked
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFn
public import VerifiedGarbage.Impl.Bignum.X86_64.MontFnAdx
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Adx

/-! # RSA's key functions on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use zeroed.
-/

@[expose] public section

namespace VG.Impl.Rsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)
open VG.Impl.Bignum.X86_64

/-- Montgomery multiplication as a call of `vg_rsa_mont_mul_adx`. -/
abbrev mmAdx : Nat → Nat → Nat → Prog isa := MontFn.call "vg_rsa_mont_mul_adx" MontFn.mulAdx

/-- `Spec.Rsa.publicPrecomputeApi`'s function with ADX as emitted. -/
def publicPrecomputeAdx : Prog isa := scrubAll .sse 32 8 (Precompute.code mmAdx (R2Adx.choice mmAdx))

end VG.Impl.Rsa.X86_64.Fn
