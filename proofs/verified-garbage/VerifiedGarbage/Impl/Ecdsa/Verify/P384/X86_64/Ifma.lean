module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA or AVX2

The public joint method (`Cfg.jointVerifyWith`) with the table of `Q`'s odd multiples and the loop over the
digits of both scalars in vectors (`jwindow`), and where that does not apply the
loop in scalar code of the baseline verification (`windowP384`), a function that they share.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P384.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

open VG.Impl.Fe48.X86_64 (Vec)

/-- `R = [u]G + [v]Q`, with ECDH's functions (`part`) for the parts of the table and of the loop. -/
def points384Vec (a : Vec) : Prog isa :=
  Impl.Fe48.X86_64.P384.jwindow (Impl.Ecdh.X86_64.Cfg.jwinCfgO p384x) publicJointAdx (Impl.Ecdh.X86_64.Cfg.invJAProg p384x)
    (2 * (p384x.R * p384x.R) % p384x.C.p) Impl.Fe48.X86_64.P384.rInv (p384vx.sl U) (p384vx.sl V) windowP384 a
    (Impl.Fe48.X86_64.P384.part a "add_or_set" (Impl.Fe48.X86_64.P384.addOrSet a (Impl.Fe48.X86_64.P384.part a))) (Impl.Fe48.X86_64.P384.part a)

def jointVerifyP384Ifma : Prog isa := Cfg.jointVerifyWith p384vx (points384Vec .ifma)
def jointVerifyP384Avx2 : Prog isa := Cfg.jointVerifyWith p384vx (points384Vec .avx2)

end VG.Impl.Ecdsa.Verify.X86_64
