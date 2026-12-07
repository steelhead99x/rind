module
public import VerifiedGarbage.Impl.ChaCha20Poly1305.AArch64.SealGather
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# The code of VG's routines that rind states leakage axioms about

Each is the `Prog` pyca/verified-garbage's (VG's) registration builds the
function from, written as its `Artifacts/<Routine>/<Arch>.lean` writes it, so
that `proofs/Rind/<Arch>/Vg<Routine>Ct.lean`'s axioms are about it, and
`vg-print` prints it, for `admin/vg-bytes` to check against VG's assembly
text and rind's machine code.
-/

namespace Cosim.Progs

open VG VG.Impl

/-- `Artifacts/ChaCha20Poly1305/AArch64.lean`'s `seal` as emitted with its
cleanup, `Impl.ChaCha20Poly1305.AArch64.Fn.sealWhole`, at the SVE2 variant
`Proof.ChaCha20.AArch64.XorImpl.sve2` (its callee `XorCallee.sve2`, stitched). -/
def chacha20Poly1305SealSve2 : Prog AArch64.isa :=
  ChaCha20Poly1305.AArch64.Fn.sealWhole ChaCha20.AArch64.XorCallee.sve2 true

/-- The same file's `open_zero`, `vg_chacha20_poly1305_open`, at the same
variant: `Fn.openZero`. -/
def chacha20Poly1305OpenSve2 : Prog AArch64.isa :=
  ChaCha20Poly1305.AArch64.Fn.openZero ChaCha20.AArch64.XorCallee.sve2 true

end Cosim.Progs
