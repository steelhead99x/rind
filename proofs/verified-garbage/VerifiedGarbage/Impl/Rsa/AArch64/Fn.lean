module

public import VerifiedGarbage.Impl.Rsa.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Inv
public import VerifiedGarbage.Impl.Bignum.CrtLayout
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightCall
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-!
# RSA's key functions on AArch64, as emitted

Each function is its code, then its cleanup: the registers it writes that the
calling convention does not preserve, stated here, are cleared, but the 32
bits of its result (`Impl.Scrub.AArch64.scrubAll`; these functions use no
stack beyond what they wipe themselves), so that it returns without secret
residue. The two precomputations multiply with the Montgomery product the
other RSA functions use (`Impl.Bignum.AArch64.SquareEightCall.mm`).
-/

@[expose] public section

namespace VG.Impl.Rsa.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64 (scrubAll)

/-- `vg_rsa_public_precompute`. -/
def publicPrecompute : Prog isa :=
  scrubAll 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v29, .v30, .v31],
     []⟩
    (Precompute.code Impl.Bignum.AArch64.SquareEightCall.mm)

end VG.Impl.Rsa.AArch64.Fn
