# [L] SLH-DSA's spec is proven equal to an audited one

## Goal

`Rind.Exec.SlhDsa`'s FIPS 205 SLH-DSA is proven equal to a publicly maintained upstream spec with named human reviewers (hash-pinned as `transliterated-spec` if non-Lean) and leaves `SPECS_AWAITING_GROUNDING`.

## Plan

- Recheck every `assumed` SLH-DSA row in `benchmarks/verified.toml` once the spec is grounded. armv7's proofs also wait on review of the `Rind.Armv7.SlhDsa*` modules and on an audited AArch32 model under its SHA-256, SHA-512 and Keccak-f ([its Lean port](/quest/m3/verified/hol-light-to-lean-armv7.md)), so keep a quest in `m3/verified/` for whatever still holds its `✓`.

## Waiting

- Upstream: no audited FIPS 205 spec exists in Lean, HOL Light, HACL*, Vale, SymCrypt, s2n-bignum or aws-lc-verification (checked 2026-12-20); recheck those before starting.
