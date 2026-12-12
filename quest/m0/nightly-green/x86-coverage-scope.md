# [S] Scope x86 coverage reruns to the code each CPU mask exercises

## Goal

The x86_64 native coverage job finishes well within its GitHub Actions timeout without losing merged function, region, or branch coverage, by running each `RIND_CPU_DISABLE_*` mask and Intel SDE pass only over the primitive and adapter tests whose code path changes under that configuration.

## Plan

- On 2026-12-01, `coverage.yml`'s x86 native job timed out at 5h20m (`admin/coverage:99-114`): after a full workspace `SLOW_TESTS=1 cargo test`, it repeats the entire workspace (`--exclude rind-fips`) under seven `RIND_CPU_DISABLE_*` masks, then repeats the full workspace again under `sde -dmr --` (61m by itself), before running `-p rind --lib` under SDE without AVX-512.
- Keep the complete native workspace pass. For each CPU mask and SDE configuration, map which `rind` primitives and which adapters actually change dispatch (on `no-aes`, include `rind-rustls`, `rind-dimpl`, and `rind-str0m` so str0m's DTLS peer handshake is tested under `rind-dimpl`'s reordered cipher suite preference), and run only those targeted packages/tests under each mask.
- Compare merged function, region, and branch coverage on the same commit against a complete un-scoped run (including adapter dispatch decisions and fallback paths) to confirm no coverage drops.
- If the SDE pass still needs sharding after scoping, share one instrumented build across shards.

## Hosts

- linux - x86_64 coverage and Intel SDE runs require x86_64 Linux

## Related

- [The nightly coverage gate passes, and stops failing on drift alone](/quest/m0/coverage-gate-baseline.md) - separate baseline-drift issue in the `gate` job

## Closes

- [#1335](https://github.com/kixel-ai/rind/issues/1335)
