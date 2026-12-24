# [S] Refresh the benchmark report before rind 0.7.0

## Goal

Before the rind 0.7.0 release, regenerate [the report](/docs/benchmarks.md) and the README heatmap from the code about to ship on every host in `admin/bench-report`'s `HOSTS`. Triage every new gap.

## Plan

Decided with the maintainer on 2026-11-09: ✅ refresh the benchmark report once before each minor release (rejected: at the end of each milestone; leaving it stale). `CONTRIBUTING.md`'s Releases section holds the `rind` 0.7.0 minor-version release PR until this refresh lands. Carried forward from the 0.5.0 refresh ([kixel-ai/rind#1480](https://github.com/kixel-ai/rind/pull/1480)).

- Run `admin/bench-report collect` for every host in `admin/bench-report`'s `HOSTS`, including both core types on `desktop`, then `admin/bench-report render --from DIR`. Review the diff for regressions and triage gaps above 10% into follow-up issues or recorded reasons in `benchmarks/gaps.toml`, which `render` requires.
- Before triaging a gap or regression on any shared host, compare it with a second collection of the same commit: in the 0.5.0 refresh, `fedora`'s first run, with 16 other CPUs busy, showed VRF-P256 1.5 to 1.6× slower and three gaps that its quieter second run did not.
- Drop each `benchmarks/gaps.toml` entry that says the next refresh measures or rechecks it once this run's data shows it closed.
- Every host must give a quiet, successful result: rerun any noisy, busy, failed, or unreachable host until it does, since `render --from` preserves stale data for missing hosts.
- Settled rules (do not reopen): each host on its native path; libraries rind, aws-lc-rs, ring, RustCrypto with dalek, graviola, libcrux, BoringSSL, OpenSSL, and pyca/verified-garbage; a ✓ only where a published proof covers the whole computation run on that host (for Rind: functional correctness + Rust panic-freedom resting strictly on publicly maintained upstream foundations with named human reviewers, local upstream HOL Light replays, and transitive hash-pinned CODEOWNERS-reviewed non-upstream Lean declarations published verbatim on the website, with constant time tracked in its own badge/column); speed bar of the fastest permissively licensed source usable from Rust at symmetric sizes 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, and 16 KB (plus 64 B and 8 KB for hashes); 1.10x threshold for `gaps.toml` triage.
- Recheck `README.md`'s opening performance claims against the new results.
- Check that ML-KEM-512, -768 and -1024 key generation, encapsulation and decapsulation and ML-DSA-44, -65 and -87 key generation, signing and verification still render the status `benchmarks/verified.toml` registers for each CPU. ML-DSA stays `?` until [a publicly maintained FIPS 204 spec with named human reviewers exists](/quest/m3/verified/mldsa-cold-tiers.md).
- Recur before every minor release while rind ships minor versions. Update this quest for the next minor release and keep the milestone link current.
