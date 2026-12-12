module
public import Cosim.Progs
public import VerifiedGarbage.Spec.Gcm.Powers8
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# The leakage of VG's AES-GCM on aarch64 cores without SHA-3

`Rind.Aarch64.VgAesGcm` restates what pyca/verified-garbage's (VG's)
`vg_aes_gcm_seal_with_powers_aes`, `vg_aes_gcm_open_with_powers_aes`, and
`vg_aes_gcm_store_powers_aes` compute for `low::aarch64::aes_gcm_vg`. These
three axioms state the other half of VG's `Verified` of each: that its
leakage trace, its addresses and branches, depends only on what its contract
declares public (`VG.ConstantTime`). Each says nothing about rind's Rust
wrapper.

The code is VG's own term, `VG.Impl.*` as `admin/import-vg-models` vendors
it, as `Cosim/Progs.lean` writes the `Prog` VG registers: its
`Artifacts/AesGcm/AArch64.lean` registers the seal and open as
`Fn.sealWithPowers g.calls w.fn` and `Fn.openWithPowers g.calls w.fn` at the
`aes` variant and its `GhashWithImpl.aes`, and the store as
`Impl.Gcm.AArch64.Fn.keyPowers`. Their frames are the variant's
`Calls.pwWn + 32`, 800 bytes, as the vendored seal's and open's safety
comments say. VG's `*_scrubbed` theorems prove `VerifiedScrubbed` of each,
whose `verified` field is `Verified`.

What these rest on: VG's Lean proof, and that rind's object code is that
`Prog`, which `admin/vg-bytes` checks through VG's printer and encoder, as
`Rind.Aarch64.VgChaCha20Poly1305Ct` describes.
-/

namespace rind.aarch64

open VG VG.Spec.Gcm

/-- `vg_aes_gcm_seal_with_powers_aes` is constant time under `sealWithPowersContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1862
(`sealWithPowers_scrubbed`, its `verified` field's second conjunct, at the `aes` variant), registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L106
at the `aes` variant,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12 -/
axiom vg_aes_gcm_seal_with_powers_aes_ct :
    ConstantTime AArch64.isa (sealWithPowersContract AArch64.abi 800).pre
      (sealWithPowersContract AArch64.abi 800).pub Cosim.Progs.aesGcmSealWithPowers

/-- `vg_aes_gcm_open_with_powers_aes` is constant time under `openWithPowersContract`,
whose public data include whether authentication succeeded (`openWithPowersLeak`):
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1872
(`openWithPowers_scrubbed`, as above), registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L110
at the `aes` variant,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesGcm/AArch64.lean#L12 -/
axiom vg_aes_gcm_open_with_powers_aes_ct :
    ConstantTime AArch64.isa (openWithPowersContract AArch64.abi 800).pre
      (openWithPowersContract AArch64.abi 800).pub Cosim.Progs.aesGcmOpenWithPowers

/-- `vg_aes_gcm_store_powers_aes` is constant time under `storePowersContract`,
which uses no stack:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesGcm/AArch64/GhashImpls.lean#L1930
(`storePowersAes_scrubbed`), registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesGcm/AArch64.lean#L149 -/
axiom vg_aes_gcm_store_powers_aes_ct :
    ConstantTime AArch64.isa (storePowersContract AArch64.abi).pre
      (storePowersContract AArch64.abi).pub Cosim.Progs.aesGcmStorePowers

end rind.aarch64
