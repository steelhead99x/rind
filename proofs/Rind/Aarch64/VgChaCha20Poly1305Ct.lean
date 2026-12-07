module
public import Cosim.Progs
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# The leakage of VG's SVE2 ChaCha20-Poly1305 on aarch64

On a CPU with SVE2, `low::aarch64::chacha20poly1305`'s `seal` and `open` run
pyca/verified-garbage's (VG's) `vg_chacha20_poly1305_seal_sve2` and
`vg_chacha20_poly1305_open_sve2`. `Rind.Aarch64.VgChaCha20Poly1305` restates
what they return. These two axioms state the other half of VG's `Verified`:
that each routine's leakage trace, its addresses and branches, depends only
on what its contract declares public (`VG.ConstantTime`, which VG's
`VG.Verified` is made of, in the vendored `VerifiedGarbage/TCB/Code.lean`,
over the vendored `VerifiedGarbage/TCB/Artifact.lean`'s `Sig.contract`).
Each says nothing about rind's Rust wrapper.

The code is VG's own term, `VG.Impl.*` as `admin/import-vg-models` vendors
it, written as `Cosim/Progs.lean` writes the `Prog` VG registers: its
`Artifacts/ChaCha20Poly1305/AArch64.lean` registers `seal` as
`Fn.sealWhole v.callee v.stitched` and `open` as `Fn.openZero v.callee
v.stitched`, the functions as emitted with their cleanup, at the variant
`Proof.ChaCha20.AArch64.XorImpl.sve2`, whose callee is `XorCallee.sve2` and
which is stitched. The contracts are `Spec.ChaCha20Poly1305.sealContract`
and `openZeroContract` for the stack that code uses, under which VG's
`Fn.sealWhole` and `Fn.openZero` theorems prove `VerifiedScrubbed` of it,
whose `verified` field is `Verified`.

What these rest on: VG's Lean proof, and that rind's object code is that
`Prog`. `admin/vg-bytes` checks rind's bytes against VG's printed assembly
of the same `Prog`, so the link from `Prog` to bytes rests on VG's printer
and encoder (`TCB/AArch64/Print.lean`, `Encode.lean`), which are vendored and
in the trusted base: `admin/prove vg` checks the model of each instruction
against the CPU, not that the printer prints what a `Prog` is.
-/

namespace rind.aarch64

open VG VG.Spec.ChaCha20Poly1305

/-- `vg_chacha20_poly1305_seal_sve2` is constant time under `sealContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/ChaCha20Poly1305/AArch64/Scrub.lean#L99
(`Fn.sealWhole`, its `verified` field's second conjunct, at the SVE2 variant). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/ChaCha20Poly1305/AArch64.lean#L19 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/ChaCha20Poly1305/AArch64/Verified.lean#L2785 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/ChaCha20Xor/AArch64.lean#L15. -/
axiom vg_chacha20_poly1305_seal_sve2_ct :
    ConstantTime AArch64.isa (sealContract AArch64.abi 1280).pre (sealContract AArch64.abi 1280).pub
      Cosim.Progs.chacha20Poly1305SealSve2

/-- `vg_chacha20_poly1305_open_sve2` is constant time under `openZeroContract`,
whose public data include whether it returns 1 (`openLeak`):
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/ChaCha20Poly1305/AArch64/Scrub.lean#L107
(`Fn.openZero`, its `verified` field's second conjunct, at the SVE2 variant). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/ChaCha20Poly1305/AArch64.lean#L23 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/ChaCha20Poly1305/AArch64/Verified.lean#L2802 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/ChaCha20Xor/AArch64.lean#L15. -/
axiom vg_chacha20_poly1305_open_sve2_ct :
    ConstantTime AArch64.isa (openZeroContract AArch64.abi 1312).pre (openZeroContract AArch64.abi 1312).pub
      Cosim.Progs.chacha20Poly1305OpenSve2

end rind.aarch64
