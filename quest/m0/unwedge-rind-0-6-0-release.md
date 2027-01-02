# [S] Gate and ship rind 0.6.0 as the settled pre-1.0 API release

## Goal

Hold `rind` `0.6.0` (and its eight published adapters) until the remaining
breaking monomorphic/RSA API wave ([verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md),
including `#3157`), the refreshed six-host benchmark report with populated
`build_cost` ([bench-report-refresh](/quest/m0/bench-report-refresh.md)),
yanking the six removed `rind-*` crates
([yank-removed-crates](/quest/m0/yank-removed-crates.md)), and clean scheduled
nightly/weekly prove runs with a fresh `admin/replay_status.py` on
`rind.kixel.me` all pass—so `0.6.0` ships the settled API surface, compatible
work after `0.6.0` ships on `0.6.x` per `docs/stability.md`, and the post-`0.6.0`
zero-break `0.7.0` → Phase 1 audit → `1.0.0` path is tracked in `m4`
([audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md),
[one-dot-zero-and-audit](/quest/m4/one-dot-zero-and-audit.md)).

Non-goals: coupling `0.6.0` to `0.7.0`, the Phase 1 audit, or `1.0.0` (tracked separately in `m4`), backporting `#3098` to
`0.5.1`, or publishing crates by hand outside the release workflow.

## Plan

Decided 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ hold
`0.6.0` for the remaining monomorphic/RSA breaking API wave (`#3152`
`monomorphic-digest`, `monomorphic-hmac-hkdf-pbkdf2` closing `#3157`,
`monomorphic-ecdsa`, `#3238` `monomorphic-agreement`, `#3171`
`rsa-key-floors-and-oid-separation`, `rsa-public-key-floor-and-pss-any-salt`)
plus `verify-pre-1-0-api`, promote `bench-report-refresh` (requiring
`build_cost` populated) and `yank-removed-crates` into `m0` as `0.6.0` blockers,
keep `0.6.x` for compatible follow-ups and `0.7.0` as the next minor release
rather than planning `1.0.0`, and explicitly accept delaying the Windows x64
AVX2 SHA-2 `-8(%rsp)` red-zone fix ([PR #3098](https://github.com/kixel-ai/rind/pull/3098))
until `0.6.0` ships rather than backporting a `0.5.1` exception to `SECURITY.md`
(rejected: shipping `0.6.0` early as a checkpoint and taking a second breaking
wave in `0.7.0`; backporting `#3098` as `0.5.1`; planning a `1.0.0` readiness
epic now—superseded on 2027-01-01 by [audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md)
and [one-dot-zero-and-audit](/quest/m4/one-dot-zero-and-audit.md) in `m4`, keeping `0.6.0` uncoupled).

After all `## Required` quests land:

- Confirm the daily release PR (currently [#3122](https://github.com/kixel-ai/rind/pull/3122),
  or the `stable` Promotion PR once [release-gate](/quest/m0/release-gate.md)
  cuts over) proposes `rind 0.6.0` and all eight adapters, carrying every
  breaking change since `0.5.0`, and verify `.release-plz.toml`'s `"Migrating
  from 0.5"` notes for `0.6.0` accurately document the final monomorphic/RSA API
  (no stale static ECDSA or agreement `==` instructions).
- Verify clean scheduled nightly and weekly prove runs (as of 2026-12-31,
  `admin/replay_status.py` is `demoted` after four failures since 2026-12-27:
  nightly [52610584145](https://github.com/kixel-ai/rind/actions/runs/52610584145)
  timed out `prove / lean` in [#3209](https://github.com/kixel-ai/rind/issues/3209)
  and [52831471149](https://github.com/kixel-ai/rind/actions/runs/52831471149)
  failed `prove / bytes` and `check / Check`). Run
  `python3 admin/replay_status.py` and confirm replay is neither `stale` nor
  `demoted`, then verify promotion/release readiness. Leave publishing to the
  release workflow.

## Required

- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - finishes the remaining breaking monomorphic/RSA API wave (including `#3157`) before cutting `0.6.0`
- [Enforce symmetric 1024-bit RSA prime floor in rind core and fix MultiPrimeRsa error reporting](/quest/m0/fix-rsa-prime-floor-and-multiprime-der.md) - tightens `rind::rsa`'s private-key prime floor in the `0.6.0` breaking RSA wave rather than a `0.6.x` patch
- [Refresh the benchmark report before rind 0.6.0](/quest/m0/bench-report-refresh.md) - refreshes benchmarks and populates `build_cost` on the final `0.6.0` code
- [Yank removed crates still live on crates.io](/quest/m0/yank-removed-crates.md) - yanks the six removed `rind-*` crates before publishing `0.6.0`

## Waiting

- GitHub Actions: scheduled nightly and weekly prove must pass and replay must leave `stale`/`demoted`. Check the scheduled runs and `python3 admin/replay_status.py`.

## Related

- [Fix nightly prove/lean 6-hour timeout and partial verdict persistence](https://github.com/kixel-ai/rind/pull/3294) - unblocks nightly `prove / lean` stability behind `#3209`
- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - moves publishing onto `stable`
