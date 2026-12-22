# [M] Composite benchmark rows inherit their components' marks

## Goal

A `benchmarks/verified.toml` entry for a construction built from other proven rows (X-Wing now, HPKE next) names those rows, and `admin/bench-report` gives each host the weakest mark among the entry and the rows it needs on that host, with that row's note. Composite entries then stop restating their components' CPU splits, `since` dates and "assumed" notes by hand.

## Plan

- Add an optional `needs = [...]` key naming component operations, and have `proof_for` take the weakest mark among the entry and each needed row's own `proof_for` result on the same host.
- Rewrite X-Wing's entries with no `cpu` or `since` inherited by hand: `xwing-encaps` needs `mlkem768-encaps` and `x25519-ecdh`, and `xwing-decaps` needs `mlkem768-decaps` and `x25519-ecdh`, whose benchmark times the variable-base ladder they run. `xwing-keygen` needs only `mlkem768-keygen` and keeps its own fixed-base X25519 proof and date, since no row times the base point alone and inheriting `x25519-ecdh` would tie it to a ladder it never runs. Each proof string keeps only X-Wing's glue: the cached key, the reparse and the SHA3-256 combiner.
- Found in review of [#1806](https://github.com/kixel-ai/rind/pull/1806): its hand-picked X-Wing dates (VG import, then #1597 for the AVX-IFMA ladder) are earlier than ML-KEM-768's own rows on AVX-512 (c36bd9a8, #1726), which no checked-in host hits today but an older import could.

## Waiting

- Maintainer: should composite verified entries inherit their components' marks through a `needs` key instead of hand-copied CPU splits and dates?
  - Add `needs` (Recommended) - one place per component date or CPU split, and HPKE's entries stay small
  - Keep hand-copied entries - no new report semantics, but each component change must be mirrored by hand

## Related

- [HPKE](/quest/m1/hpke.md) - its planned entries would multiply every component's split without this
