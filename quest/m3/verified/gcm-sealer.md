# [S] Publish the incremental AES-GCM proofs on armv7 and portable

## Goal

`benchmarks/verified.toml` credits the `aes128-gcm-sealer/*` and
`aes256-gcm-sealer/*` rows on armv7 and the portable backend with the proofs
that already cover them.

## Plan

`aes_gcm_sealer` proves `aead::Sealer` for every partition on armv7 and both
portable widths, as [AES-GCM](/proofs/docs/aes-gcm.md) describes. Its rows were
left out of that change so it would not conflict with others editing
`benchmarks/`.

- Register `rind.armv7.aes_gcm_sealer`, and `rind.portable.aes_gcm_sealer` with
  `rind.mcu.aes_gcm_sealer` under the
  [composition rule](/quest/m2/verified/README.md#composition-rule), for the
  sealer rows measured there. armv7's stay `?` until
  [an audited AArch32 ISA](/quest/m3/verified/hol-light-to-lean-armv7.md) exists.
- List each target's `GcmSealer` in `admin/lean-reviewed`, as x86_64's and
  aarch64's are.
- New theorem roots need a full `admin/prove lean`, which rewrites
  `benchmarks/lean-proofs.json`. [The portable AES quest](/quest/m3/verified/aes-portable.md)
  registers more roots there, so one run can serve both.
