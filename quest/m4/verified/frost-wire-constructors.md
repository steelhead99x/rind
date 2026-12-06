# [S] Prove FROST's Commitments::new and SignatureShare::new establish ComRep and SigShareRep

## Goal

Lean proves on x86_64 and aarch64 that FROST's peer wire-input constructors `Commitments::new` and `SignatureShare::new` establish the exact `ComRep` and `SigShareRep` invariants that `SigningPackage::new`, `verify_share`, and `aggregate` assume, retiring the caveat in `proofs/README.md:2091-2094`.

Non-goals: adding FROST benchmark rows to `benchmarks/verified.toml` or completing P-521 OPRF in [protocols-vrf-oprf-frost](/quest/m4/verified/protocols-vrf-oprf-frost.md).

## Plan

Follow-up from [kixel-ai/rind#1533](https://github.com/kixel-ai/rind/pull/1533) (and CodeRabbit's finding on `Commitments::new`).

- Both `Commitments::new` (`rind/src/high/frost.rs:1362-1384`) and `SignatureShare::new` (`rind/src/high/frost.rs:1732-1750`) are already extracted by Charon/Aeneas (`admin/prove:2160,2164`), and `admin/prove:3131,3194` auto-generates the aarch64 copies of `FrostGroup`, `FrostApi`, `FrostP256`, `FrostRistretto`, and `FrostEd25519`.
- In `proofs/Rind/X86_64/FrostGroup.lean` and `proofs/Rind/X86_64/FrostApi.lean`, prove that a successful `Commitments::new` establishes `ComRep` (strengthening `commitments_check_spec`'s `ComOk`) and a successful `SignatureShare::new` establishes `SigShareRep` across all three suites (`ED25519-SHA512`, `RISTRETTO255-SHA512`, `P256-SHA256`).
- Pin the new theorems in both `Axioms.lean` ledgers, remove the unproven-constructor caveat from `proofs/README.md:2091-2094` and `FrostApi.lean`, and verify with `admin/prove lean`.

## Closes

- [#1592](https://github.com/kixel-ai/rind/issues/1592)

## Related

- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - parent protocol proof quest from [kixel-ai/rind#1533](https://github.com/kixel-ai/rind/pull/1533)
