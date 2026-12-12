module
public import Cosim.ProgsX86_64P256
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.TCB.X86_64.Target
@[expose] public section

/-!
# The leakage of VG's P-256 ECDH with AVX-512 IFMA on x86_64

`Rind.X86_64.VgP256` restates what VG's P-256 routines return. This axiom
states that the IFMA ECDH routine's leakage trace depends only on what its
contract declares public. `admin/ct-binsec` checks rind's Rust wrapper with
the assembly stubbed by that contract.

`Cosim.ProgsX86_64.ecdhP256Ifma` is VG's registered
`Impl.Ecdh.X86_64.Fn.exchangeP256Ifma`, including its register and stack
cleanup. `admin/vg-bytes --progs` compares the printed program and its callees
with VG's assembly and rind's object code.
-/

namespace rind.x86_64

open VG VG.Spec.Ecdh.Instance

/-- `vg_ecdh_p256_ifma` meets `exchangeContract` for its x86_64 ABI and 16
bytes of stack, the contract `Spec.Ecdh.P256.exchangeApi` provides.
Its leakage includes the peer's public key.
VG registers the emitted program at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/EcdhP256/X86_64.lean#L94
with `exchangeIfma_scrubbed` at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Ecdh/X86_64/VerifiedIfma.lean#L233. -/
axiom vg_ecdh_p256_ifma_ct :
    ConstantTime X86_64.isa (exchangeContract Spec.EcKey.P256.inst X86_64.abi 16).pre
      (exchangeContract Spec.EcKey.P256.inst X86_64.abi 16).pub Cosim.ProgsX86_64.ecdhP256Ifma

end rind.x86_64
