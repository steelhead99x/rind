# [S] Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts

## Goal

Fix the failing `Rind.Armv7.Rsa.Axioms` target in `.github/workflows/nanoda.yml` so weekly independent external-kernel checking passes, refresh the stale P-256, P-384, and P-521 ECDSA verdicts in `benchmarks/lean-proofs.json` ([kixel-ai/rind#2468](https://github.com/kixel-ai/rind/issues/2468)), and add a non-strict proof-mark integrity check to `.github/workflows/site-deploy.yml` so malformed or mismatched marks cannot publish without blocking ordinary Rust/docs deploys.

Non-goals: replacing `nanoda` with `con-leche` or `lean4lean` (independent rechecks, not foundations), requiring exact `input_digest` equality on every site deploy (which would block normal Rust/docs deploys per `CONTRIBUTING.md:133`), building replay-freshness / 1-failure-stale / 2-failure-demotion UI or bot-PR refreshes (owned by [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)), changing how `admin/lean_dependencies.py` classifies proofs, or re-running full benchmarks.

## Plan

Observed 2026-12-21 (pre-announcement audit): all four recent `.github/workflows/nanoda.yml` runs failed or were cancelled—most recently on `Rind.Armv7.Rsa.Axioms` on 2026-12-21—even though `site/src/lib/rigor.ts:34` states that `nanoda` (`kixel-ai/nanoda`, an independent recheck rather than a foundation) rechecks Rind's proofs each week; and `benchmarks/lean-proofs.json` holds stale ECDSA verdicts and removed spec keys ([kixel-ai/rind#2468](https://github.com/kixel-ai/rind/issues/2468)) that will cause the next full `admin/prove lean` run to exit at `admin/lean_dependencies.py:438`.

- **Fix `Rind.Armv7.Rsa.Axioms` and `nanoda.yml`:**
  - Diagnose and fix the build failure in `proofs/Rind/Armv7/Rsa/Axioms.lean` (and verify the full `nanoda` root list builds cleanly under `admin/external-kernels`).
  - Run a dispatched `nanoda.yml` check (or local `admin/external-kernels` replay on Linux) to confirm `nanoda_bin` succeeds end-to-end.
- **Refresh `benchmarks/lean-proofs.json` ([kixel-ai/rind#2468](https://github.com/kixel-ai/rind/issues/2468)):**
  - Take `benchmarks/lean-proofs.json` for the current `main` tree from main's nightly run (its `lean-proofs` artifact), clearing the stale ECDSA verdicts and removed spec keys (`Rind.Spec:rind.spec.nist.ecdsa*`, `Rind.Ed25519:*`, `Rind.Exec.HashSpec:rind.spec.{sha1,sha256.hash,md5}`), and refresh `benchmarks/verified.toml`, `docs/benchmarks.md`, and `benchmarks/report.json` via `admin/bench-report render` if any mark changes. `.github/CODEOWNERS` covers `benchmarks/lean-proofs.json` and `benchmarks/verified.toml`, so the maintainer approves the PR ([signed foundations](/CONTRIBUTING.md#signed-foundations)).
- **Guard published proof-mark structure in `site-deploy.yml` without duplicating freshness logic:**
  - Run `admin/bench-report` / `admin/lean_dependencies.py`'s structural non-strict check (`check_inputs=False`: schema, checksum, pinned root set, and `verified.toml` mark consistency against `benchmarks/lean-proofs.json`) in `.github/workflows/site-deploy.yml` before deploying `rind.kixel.me`, avoiding exact `input_digest` checks that would reject ordinary Rust/docs merges; leave replay freshness SHA, stale-on-1-failure, and demote-on-2-failures metadata to [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md).
- **Verify:** run `admin/test-lean-dependencies`, `admin/bench-report-test`, `just ci`, and confirm `nanoda` passes on the updated commit.

## Hosts

- linux - `admin/prove lean` and `admin/external-kernels` run on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2468](https://github.com/kixel-ai/rind/issues/2468)

## Related

- [Publish replay freshness with automatic stale/demotion rules and a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - owns replay freshness metadata, stale/demotion behavior, and honest `nanoda`/`con-leche` recheck status on `/rigor`
