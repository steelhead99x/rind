module
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
public import VerifiedGarbage.TCB.X86_64.Target
@[expose] public section

/-!
# The code of VG's x86_64 P-256 ECDH with AVX-512 IFMA

As `Cosim/ProgsX86_64.lean`, in a module of its own: its closure reaches
P-256's point tables, which `admin/import-vg-models --tables` generates, so
only the P-256 leakage axiom and `vg-print` import it, and the ML-KEM-768,
AES-CTR, and AVX-IFMA builds need neither that closure nor the tables.
-/

namespace Cosim.ProgsX86_64

open VG

/-- `vg_ecdh_p256_ifma` as VG registers it, including the register and stack cleanup. -/
def ecdhP256Ifma : Prog VG.X86_64.isa :=
  Impl.Ecdh.X86_64.Fn.exchangeP256Ifma

end Cosim.ProgsX86_64
