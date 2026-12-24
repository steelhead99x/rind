module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.X86_64
import all VgOwned.Artifacts.ChaCha20Poly1305.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The open contract includes the authentication outcome in the public data.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage

theorem vg_chacha20_poly1305_seal_ifma_ct :
    ConstantTime X86_64.isa (sealContract X86_64.abi 1768).pre
      (sealContract X86_64.abi 1768).pub
      (Impl.ChaCha20Poly1305.X86_64.Fn.seal .avx .avx512 .ifma) :=
  rind.vg.x86_64.vg_chacha20_poly1305_seal_ifma.ct

theorem vg_chacha20_poly1305_seal_ifma_ct.witness : hypotheses_of% vg_chacha20_poly1305_seal_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_chacha20_poly1305_seal_ifma.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_chacha20_poly1305_open_ifma_ct :
    ConstantTime X86_64.isa (openZeroContract X86_64.abi 1784).pre
      (openZeroContract X86_64.abi 1784).pub
      (Impl.ChaCha20Poly1305.X86_64.Fn.open .avx .avx512 .ifma) := by
  rw [openZero_eq]
  exact rind.vg.x86_64.vg_chacha20_poly1305_open_ifma.ct

theorem vg_chacha20_poly1305_open_ifma_ct.witness : hypotheses_of% vg_chacha20_poly1305_open_ifma_ct := by
  rw [openZero_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_chacha20_poly1305_open_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
