# [M] ML-DSA's FIPS 204 spec is grounded in a publicly maintained upstream spec

## Goal

`Rind.MlDsaSpec`, the FIPS 204 spec every ML-DSA proof is stated against, is proven equal in Lean to a publicly maintained FIPS 204 spec with named human reviewers, so ML-DSA's rows no longer carry footnote ⁴. [The other foundations](/proofs/docs/ledger.md#tcb--axiom-ledger) they reach belong to other quests.

## Plan

The proofs this quest was opened for have landed. ML-DSA-44, ML-DSA-65 and ML-DSA-87 key generation, signing and verification are proven through the API on every x86_64 CPU, with or without AVX2, on armv7, and on the portable backend, and `benchmarks/verified.toml` registers them as `assumed`.

- ✅ Decided 2026-12-20 ([maintainer](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one, so ML-DSA stays `?` until a publicly maintained FIPS 204 spec with named human reviewers exists (rejected: accepting `Rind.MlDsaSpec` on its ACVP and Wycheproof vectors; a Rind-authored Lean port of Galois's Cryptol spec, which would itself be unaudited).
- `Rind.S2nMlDsa` and `Rind.MlDsaRounding` already prove the spec's NTTs, decompose and use_hint equal to s2n-bignum's HOL Light specs. The parameters, the encodings, the samplers, Power2Round, MakeHint, KeyGen, Sign and Verify have no audited counterpart.
- Once one exists, vendor it with its provenance (owner, pin, and review evidence), prove each remaining definition equal to it, and drop it from `SPECS_AWAITING_GROUNDING`. Then replay, and rerun `admin/lean_dependencies.py --reach` to see what still blocks each row.

## Waiting

- microsoft/SymCrypt: it, or another foundation `AGENTS.md` lists, publishes a publicly maintained FIPS 204 spec with named human reviewers covering KeyGen, Sign and Verify in Lean or HOL Light, to ground `Rind.MlDsaSpec`. None existed on 2026-12-20:
  - SymCrypt's Lean specs (`feature/verifiedcrypto` at c2e575a) stop at SHA-3, ML-KEM, AES and CLMUL. Check that branch and `main` for an ML-DSA spec first.
  - mldsa-native's and s2n-bignum's HOL Light specs cover only the routines. Check mldsa-native's `proofs/hol_light` for more.
  - libcrux's F* spec covers only arithmetic and the NTT. HACL* and aws-lc-verification have none.
  - Galois's `cryptol-specs` has a complete one in Cryptol, but SAW exports Cryptol only to Rocq. Check for a Lean backend.

## Related

- [Ground Rind-authored specs in publicly maintained upstream specs](/quest/m2/tcb/spec-grounding/README.md) - does the same for the specs that have an audited counterpart
