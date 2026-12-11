# [L] Cortex-A72 and Cortex-A76's P-256 key generation, ECDH, and signing are proven end to end

## Goal

On Cortex-A72 and Cortex-A76, `cpu::narrow_p256_core` sends P-256 key generation, ECDH, and signing's nonce point through s2n-bignum's narrow `p256_scalarmulbase` and `p256_scalarmul`. rind's Lean proofs cover those operations end to end there, as they already do on every other aarch64 core, without adding axioms. The aarch64 P-256 ECDH, key-load, and signing ✓ in `benchmarks/verified.toml` then covers every core again.

## Plan

[steelhead99x/rind#141](https://github.com/steelhead99x/rind/pull/141) made the selection. On a Linux host where `MIDR_EL1` names a Cortex-A72 or A76 and every CPU in sysfs names the same part, `P256::check_public_key` and `P256::check_ecdh` in `low/aarch64/p256_vg.rs` return `None`, so rind's own code runs instead of pyca/verified-garbage's (VG's). Verification keeps VG's routine everywhere. Measured on a Pi 4 and a Pi 5 against `main` at 0bf486bcb ([board results](https://github.com/steelhead99x/rind/pull/141#issuecomment-7560864824)), rind's routines took 0.709 to 0.945 of VG's time (0.945 is ECDSA key generation on the Pi 4) for keygen, ECDH, and signing.

Decided 2026-12-11 (maintainer, [#141](https://github.com/steelhead99x/rind/pull/141#issuecomment-7637065673)): ✅ land the selection before this proof, as AGENTS.md says ("run the fastest and plan its proof"), and track the proof here (rejected: holding #141 until it was proven). ✅ keep the sysfs check that every CPU is the same core, with the seccomp limit documented in PLATFORMS.md (rejected: selecting from `MIDR_EL1` alone).

Today the proofs cover two cases. `RunsP256` in `Rind/X86_64/P256Agree.lean`, which `admin/prove` also writes for aarch64, assumes the three VG checks return. Where a check passes, the theorems use VG's axioms. Where it fails, they use rind's own code, whose `wide_mux` calls `Rind/Aarch64/FunsExternal.lean` models as the `_alt` routines only ("The narrow schedules are outside this claim"). `Rind/Aarch64/S2nBignum.lean` restates only `P256_SCALARMUL_ALT_SUBROUTINE_CORRECT` and `P256_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`. So the fallback branch is proven for a wide core, which never takes it on aarch64, and not for the A72 and A76, which do.

The work:

1. State the narrow routines' HOL Light theorems (`arm/proofs/p256_scalarmul.ml` and `p256_scalarmulbase.ml`, at the s2n-bignum pin `S2nBignum.lean` cites) by reusing or generalizing the existing `p256_scalarmul_spec` and `p256_scalarmulbase_spec`. Their conclusions match the `_alt` ones, and both wrappers take the same arguments (`low/aarch64/wide_mux.rs`), so one statement over either routine may do. `admin/prove bytes` already checks both routines' bytes.
2. Model the dispatch: `wide_mux`'s choice by `cpu::wide_multiplier`, and `cpu::narrow_p256_core` behind `check_public_key` and `check_ecdh`, same-core condition included, in the aarch64 Funs and dispatch externals, in place of the abbrevs that equate each mux name with its `_alt` routine.
3. Case-split on that dispatch through `P256.lean`, `P256Agree.lean`, `P256Ecdsa.lean`, `P256Signature.lean`, and `KeyLoad.lean`, so each theorem covers VG, the `_alt` fallback, and the narrow fallback.
4. Run `admin/prove lean` and confirm the axiom list did not grow. Then drop `cpu = ["p256_vg"]` from the two aarch64 P-256 entries in `benchmarks/verified.toml`, drop the "not yet composed" sentences from ALGORITHMS.md and proofs/README.md, and re-render the benchmark report.

If step 1 cannot reuse the existing axioms, stop and ask the maintainer before adding one.

## Related

- [aarch64 without the crypto extension is proven](/quest/m5/verified/aarch64-no-crypto.md) - the other A72-specific proof work
