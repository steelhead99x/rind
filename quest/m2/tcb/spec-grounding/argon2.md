# [L] Argon2id's spec is proven equal to an audited one

## Goal

`Rind.Argon2.Spec`, `HashSpec`, `BlakeSpec` (`Rind.Argon2.Hashes`), `BlockSpec`, `MixingSpec` and `TraversalSpec` are proven equal to a publicly maintained upstream RFC 9106 spec with named human reviewers (hash-pinned as `transliterated-spec` if non-Lean) and leave `SPECS_AWAITING_GROUNDING`.

## Waiting

- Upstream: no audited Argon2id spec exists in Lean, HOL Light, HACL*, Vale, SymCrypt, s2n-bignum, fiat-crypto or aws-lc-verification (checked 2026-12-20); recheck those before starting.
