# [M] ML-DSA's FIPS 204 spec is grounded in an audited one

## Goal

`Rind.MlDsaSpec`, the FIPS 204 spec every ML-DSA proof is stated against, is proven equal in Lean to an audited, human-written FIPS 204 spec, so it no longer holds ML-DSA's rows at `?`. A row turns `✓` only once [the other unaudited foundations](/proofs/docs/mldsa.md#foundations) it reaches are grounded too, which other quests own.

## Plan

The proofs this quest was opened for have landed. ML-DSA-44, ML-DSA-65 and ML-DSA-87 key generation, signing and verification are proven through the API on every x86_64 CPU, with or without AVX2, and on the portable backend, and `benchmarks/verified.toml` registers them as `assumed`.

- ✅ Decided 2026-12-20 ([maintainer](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one, so ML-DSA stays `?` until an audited FIPS 204 spec exists (rejected: accepting `Rind.MlDsaSpec` on its ACVP and Wycheproof vectors; a Rind-authored Lean port of Galois's Cryptol spec, which would itself be unaudited).
- `Rind.S2nMlDsa` and `Rind.MlDsaRounding` already prove the spec's NTTs, decompose and use_hint equal to s2n-bignum's HOL Light specs. The parameters, the encodings, the samplers, Power2Round, MakeHint, KeyGen, Sign and Verify have no audited counterpart.
- Once one exists, vendor it with its provenance, prove each remaining definition equal to it, review the lemma modules `Rind.MlDsa{Coding,Ntt,Rounding,Sample,SeedWitnesses}` for `admin/lean-reviewed`, and add it to the foundations in `AGENTS.md`. Then replay, and rerun `admin/lean_dependencies.py --reach` to see what still blocks each row.

## Waiting

- microsoft/SymCrypt: it, or another foundation `AGENTS.md` lists, publishes an audited, human-written FIPS 204 spec of KeyGen, Sign and Verify in Lean or HOL Light, to ground `Rind.MlDsaSpec`. None existed on 2026-12-20:
  - SymCrypt's Lean specs (`feature/verifiedcrypto` at c2e575a) stop at SHA-3, ML-KEM, AES and CLMUL. Check that branch and `main` for an ML-DSA spec first.
  - mldsa-native's and s2n-bignum's HOL Light specs cover only the routines. Check mldsa-native's `proofs/hol_light` for more.
  - libcrux's F* spec covers only arithmetic and the NTT. HACL* and aws-lc-verification have none.
  - Galois's `cryptol-specs` has a complete one in Cryptol, but SAW exports Cryptol only to Rocq. Check for a Lean backend.

## Related

- [ARMv7 ML-DSA is proven](/quest/m3/verified-armv7/mldsa.md) - reuses the portable proofs, and stays at `?` until this lands
- [Ground Rind-authored specs in audited upstream specs](/quest/m2/tcb/spec-grounding/README.md) - does the same for the specs that have an audited counterpart
