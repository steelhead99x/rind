# [XL] armv7's NEON ChaCha20 is proven

## Goal

`proofs/hol-light/armv7/chacha_armv4.ml` proves that `ChaCha20_ctr32_neon`, called in place on a buffer of at least 192 bytes as `low::arm::chacha_armv4::chacha20_ctr32` calls it, leaves the buffer equal to the fork's RFC 8439 `chacha20_encrypt` under the key, 32-bit block counter, and nonce, from entry to return for a caller in A32 or T32.

## Plan

Split from `quest/m5/verified-armv7/chacha20-poly1305.md` after [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295) proved `ChaCha20_ctr32_nohw`. PR #1295 tracked the remaining pieces as GitHub issues only because quest v0.33 refuses new quest files on a non-planning branch; decided 2026-12-01 (maintainer, `/quest-import` in [kixel-ai/rind#1382](https://github.com/kixel-ai/rind/pull/1382)): ✅ promote `#1359`-`#1362` into four flat sibling quests replacing `chacha20-poly1305.md` and close `#1358` (HOL Light byte-lemma deduplication) as not planned (rejected: keeping them only as issues under one parent quest; tracking `#1358`).

- The routine is ~540 instructions. Each pass of `.Lchacha_oop_neon` computes four blocks (three in NEON lanes, one in integer registers) interleaving their double rounds. `.Lchacha_tail_neon` handles 192-, 128-, and 64-byte tails and the byte loop; `.Lchacha_break_neon` moves a remainder of <= 128 bytes onto the integer routine's frame and jumps to `.Lchacha_oop`, so `CHACHA_LOOP` carries the proof from there.
- Reuse the existing `ChaCha20_ctr32_nohw-32..ChaCha20_ctr32_neon` extraction and the integer routine's byte and keystream lemmas (`chacha_bnum`, `chacha20_kbyte`, `CHACHA20_STATE_BNUM`, etc.).
- Split into a NEON double round over lanes, ten double rounds, four-block step, tails, and handoff, stating output lemmas over abstract words and composing with `AARCH32_BIGSTEP_TAC` so no step reads a transfer at symbolic `buf + 64 i`.
- Account for `d8`-`d15` (`Q4`-`Q7`) saved by `vstmdb sp!` and restored before `.Lchacha_break_neon`, per [the armv7 epic's README](/quest/m5/verified-armv7/README.md). Add any missing NEON instructions to the AArch32 model with cosimulation cases per [RIND.md](/thirdparty/s2n-bignum/RIND.md#rinds-aarch32-model).
- Update `low::arm::chacha_armv4`'s doc and `proofs/README.md`.
- If [the Lean composition](/quest/m5/verified-armv7/chacha20-poly1305-lean.md) has already landed with the NEON routine's contract as a hypothesis, discharge it in `Rind/Armv7/Axioms.lean`. Once all NEON and CT hypotheses are discharged, add armv7's `benchmarks/verified.toml` entries.

## Related

- [armv7's ChaCha20 routines are constant-time](/quest/m5/verified-armv7/chacha20-ct.md) - edits `chacha_armv4.ml` in parallel
- [armv7's ChaCha20-Poly1305 seal and open are proven](/quest/m5/verified-armv7/chacha20-poly1305-lean.md) - discharges this routine's hypothesis for the armv7 ✓

## Closes

- [#1360](https://github.com/kixel-ai/rind/issues/1360)
