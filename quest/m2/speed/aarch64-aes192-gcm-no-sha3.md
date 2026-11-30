# [M] aarch64 AES-192-GCM without SHA-3 via pyca/verified-garbage

## Goal

`aes192-gcm` and `aes192-gcm-open` close their 1.13-1.23x gap against `pyca/verified-garbage` on aarch64 cores with `aes` and `pmull` but without `FEAT_SHA3` (`no SHA-3` tier, where rind already matches `aws-lc-rs` within 5%: 5221 ns vs 4985 ns at 16 KB, while VG takes 4248 ns) by running VG's already-proven AArch64 AES-192-GCM from the length where it wins (as `kixel-ai/rind#1139` did on Zen 5), or record why VG cannot be used, while preserving AES-192-GCM's formal verification on that tier.

## Plan

- On aarch64 cores without `FEAT_SHA3`, `rind/src/low/aarch64/aes_gcm.rs` runs unstitched AES-CTR + PMULL GHASH for AES-192-GCM (`Rind/Aarch64/AesGcmComposed.lean` proves it), matching `aws-lc-rs` within 5% while trailing `pyca/verified-garbage`'s already-proven AArch64 AES-192-GCM by up to 1.23x at 16 KB (`benchmarks/data/tiers.json:8846-8850`).
- Measure VG's prepared AArch64 AES-192-GCM seal and open under rind's glue across 32 B to 16 KB on aarch64 with `sha3` denied (preparing VG's key context lazily on a key's first long message if key setup is slower, as `kixel-ai/rind#1139` did on Zen 5).
- If VG wins from a length threshold without regressing short messages or key setup:
  - vendor the routines via `admin/import-vg`, cosimulate any new instructions via `admin/prove vg`, and restate VG's functional and `ConstantTime` theorems as axioms in `proofs/Rind/Aarch64/` composing into `AesGcmAead.lean` (pinning in `Axioms.lean`);
  - verify constant time via VG's Lean `ConstantTime` contract plus a wrapper check (avoiding full-routine aarch64 BINSEC, which `AUDIT.md:341` notes times out on AES-GCM);
  - document the proof in `proofs/README.md` (only adding a `benchmarks/verified.toml` entry if an `aes192-gcm` row is first registered in `admin/bench-report`'s `OPERATIONS`, along with any needed `benchmarks/gaps.toml` decision).
- If VG loses under rind's glue at every length or cannot be used without regressing key setup/short messages, keep rind's proven composed path and record the measured numbers in `/quest/m2/verified-garbage/README.md`.

## Related

- [aarch64's eight-way AES-192-GCM kernels are proven](/quest/m4/verified/aes-gcm-aarch64-192.md) - proves the `FEAT_SHA3` 8-way AES-192-GCM path on the same Lean AArch64 model
