# [S] The flake builds acvptool unpatched

## Goal

`acvptool` receives ML-DSA prompts whose external-interface groups carry no `externalMu`, as NIST's prompt files do, and `flake.nix` builds aws-lc's `acvptool` with no `postPatch`, with `rind-acvp`'s offline test still passing. The `UPSTREAM.md` entry "acvptool sends ML-DSA's externalMu for the external interface" goes, along with `rind-acvp/README.md`'s paragraph on the patched tool.

## Plan

The upstream triage of 2026-12-09 found this is not aws-lc's bug: NIST's prompt files leave `externalMu` off external groups, and only the `internalProjection.json` that `admin/sync-acvp` copies adds `externalMu: false`, which `acvptool` then forwards. The brief named `admin/sync-acvp` as the place to strip it, but `rind/src/mid/mldsa.rs`'s ACVP tests read the field from `thirdparty/acvp` through `Acvp::flag`, which panics when it is missing. So strip it where the offline test turns an `internalProjection.json` into a prompt, in `rind-acvp/tests/offline.rs`'s `strip_answers`, for groups whose `signatureInterface` is `external`, leaving the vector files unchanged. Then remove the flake's patch, its `internalOnly` helper, and the comment citing the entry.
