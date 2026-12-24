# [M] Lower the AVX-512 AES-GCM masked tail threshold where it wins

## Goal

Close the measured AES-GCM open gap below 256 bytes on AVX-512 by
reusing the existing masked tail, or document where it loses.

## Plan

On a Ryzen 9 9950X, the [short SSE sweep](https://github.com/kixel-ai/rind/pull/1865)
found that the current AES-256-GCM open with empty AAD at 192, 224 and
240 bytes took 1.10, 1.15 and 1.16 times aws-lc-rs's time. Try lowering
`AVX512_MINIMUM_CIPHER_LEN` for `_cipher_avx512` and its `_mul_tail`.
Keep the bulk VAES crossover separate. Measure at block boundaries and
adjacent lengths on Zen 5 and Granite Rapids with empty, partial and full
AAD blocks, all key sizes and both directions. Check against `AGENTS.md`'s
published-row / narrow-length-bracket rule before taking a change; keep
only measured wins that preserve proofs without growing untrusted Lean LOC
(refreshing `HUMAN_REVIEWED_FOUNDATIONS` CODEOWNERS hash-pins if
`AVX512_MINIMUM_CIPHER_LEN` sits in a `✓` dispatch closure), with Lean,
SDE, constant-time, and differential checks covering the new crossover.
