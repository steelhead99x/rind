# [S] Drop the aarch64 AES-192-GCM VG path

## Goal

Remove VG's AES-192-GCM routines (`rind/src/low/aarch64/aes_gcm_vg.rs`), which run only on aarch64 cores without SHA-3 and pull `Rind.Aarch64.VgAesGcm` into every aarch64 AES-GCM proof. `docs/benchmarks.md` publishes this path as the `aes192-gcm/*` and `aes192-gcm-open/*` rows of the `no SHA-3` tier.

Maintainer: keep this code for now, and decide again after https://github.com/kixel-ai/rind/pull/2539 lands (https://github.com/kixel-ai/rind/pull/2490#issuecomment-7960895626).

Non-goals: dropping `vg_hmac_sha{384,512}_init_avx512` (which beats non-VG on Granite Rapids; left to [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs.md)'s remaining AVX-512 FP16 measurement), splitting `p384_generate` out of `p384-ecdh` (since `p384-ecdh` benchmarks `PrivateKey::generate + public_key + agree` and runs VG's `vg_ec_p384_public_key`), or grounding remaining VG ISA models.

## Plan

1. https://github.com/kixel-ai/rind/pull/2490 holds the removal: `aes_gcm_vg.rs`, its VG `.byte` files, the `long_aes192` dispatch checks, and the `Rind.Aarch64.VgAesGcm` proof and ledger references. Without SHA-3 it runs AES-192-GCM as AES-CTR and PMULL GHASH, and paired `swole` on Neoverse V3 with SHA-3 disabled put that 5.2% to 9.3% slower from 1200 bytes up.
2. After https://github.com/kixel-ai/rind/pull/2539 replaces the short path with assembly, measure again with paired `swole`: AES-192-GCM without SHA-3, and short AES-128/256-GCM, whose opens were about 2 ns (2% to 4%) slower with the check removed, for no cause found, while seals held.
3. **Verify:** run `just ci`, `admin/ledger check`, `admin/prove bytes`, `admin/prove lean --changed` on Linux, and `admin/bench-report render`.

## Waiting

- rind: https://github.com/kixel-ai/rind/pull/2539 lands. Then remeasure, and the maintainer decides again.

## Hosts

- linux - `admin/prove lean` and `admin/prove bytes` run on Linux

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - broader VG routine audit and module pruning (including AVX-512 FP16 HMAC measurement)
