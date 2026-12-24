# [S] Confirm the bytes timeout on public-async-arm64 after the printer speedup

## Goal

Measure an uncached Sunday run and a cache-miss push on `main` with the faster HOL Light statement printers. Record both `public-async-arm64` job times in [TESTING.md](/TESTING.md#proofs-on-public-async-arm64) and keep the `bytes` timeout at about twice the slower of the hosted and self-hosted measurements, excluding queue time.

## Plan

The [hosted dispatch](https://github.com/kixel-ai/rind/actions/runs/50311225057) passed in 50m25s, so the limit is 105 minutes. The [34m38s nightly](https://github.com/kixel-ai/rind/actions/runs/50165036128) predates the speedup. Check the push log for printers that actually ran after cache restore.

## Waiting

- GitHub Actions: A Sunday run and a push that reprints statements must finish on `main` after [the move to azure-arm](https://github.com/kixel-ai/rind/pull/2623) lands.
