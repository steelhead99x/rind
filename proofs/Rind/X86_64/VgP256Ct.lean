module
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.TCB.X86_64.Target
@[expose] public section

/-!
# The leakage of VG's P-256 ECDH with AVX512_IFMA on x86_64

On a CPU with AVX512_IFMA, rind's x86_64 P-256 ECDH runs
pyca/verified-garbage's (VG's) `vg_ecdh_p256_ifma`. `Rind.X86_64.VgP256`
restates what it returns. This axiom states the other half of VG's
`Verified`: that its leakage trace, its addresses and branches, depends only
on what its contract declares public, the peer's public key
(`VG.ConstantTime`, in the vendored `VerifiedGarbage/TCB/Code.lean`). It says
nothing about rind's Rust wrapper.

The code is VG's own term, `Impl.Ecdh.X86_64.Fn.exchangeP256Ifma` as
`admin/import-vg-models` vendors it: the `Prog` VG's
`Artifacts/EcdhP256/X86_64.lean` registers, the function as emitted with its
cleanup (`Impl.Scrub.X86_64.scrubAll` at level `evex`, a 32-bit result, and
16 bytes of stack, over `Impl.Ecdh.X86_64.exchangeP256Ifma`). `vg-print
x86_64` prints it and the functions it calls, `admin/vg-bytes --progs` checks
that text is VG's assembly of `vg_ecdh_p256_ifma` line for line, and rind's
machine code is checked against that text, so the link from `Prog` to bytes
rests on VG's printer and encoder, as for ML-KEM-768 (`VgMlKem768Ct.lean`).
`admin/vg-binding` checks that the `Prog` this axiom names is the one
`vg-print` registers for the routine.
-/

namespace rind.x86_64

open VG VG.Spec.Ecdh.Instance

/-- `vg_ecdh_p256_ifma` is constant time under `exchangeContract` for its
16 bytes of stack, whose public data are the peer's public key:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Ecdh/X86_64/VerifiedIfma.lean#L233
(`exchangeIfma_scrubbed`, `VerifiedScrubbed` of `Fn.exchangeP256Ifma` under
`exchangeApi.contract X86_64.abi 16`, whose `verified` field is `Verified`),
the `verified` the registration at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/EcdhP256/X86_64.lean#L94
binds to that code. -/
axiom vg_ecdh_p256_ifma_ct :
    ConstantTime X86_64.isa (exchangeContract Spec.EcKey.P256.inst X86_64.abi 16).pre
      (exchangeContract Spec.EcKey.P256.inst X86_64.abi 16).pub Impl.Ecdh.X86_64.Fn.exchangeP256Ifma

end rind.x86_64
