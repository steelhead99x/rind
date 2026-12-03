# [L] armv7's ChaCha20-Poly1305 seal and open are proven

## Goal

Lean composes armv7's ChaCha20 and Poly1305 routine proofs with the Rust wrappers, CPU dispatch, and AEAD glue up to the public API: the proof holds unconditionally without NEON and under the NEON routines' contracts with NEON, so `cipher::ChaCha20`, ChaCha20-Poly1305, and XChaCha20-Poly1305 earn armv7's ✓ once the NEON and constant-time hypotheses are discharged.

## Plan

Split from `quest/m5/verified-armv7/chacha20-poly1305.md` after [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295) proved `ChaCha20_ctr32_nohw`. PR #1295 tracked the remaining pieces as GitHub issues only because quest v0.33 refuses new quest files on a non-planning branch; decided 2026-12-01 (maintainer, `/quest-import` in [kixel-ai/rind#1382](https://github.com/kixel-ai/rind/pull/1382)): ✅ promote `#1359`-`#1362` into four flat sibling quests replacing `chacha20-poly1305.md` and close `#1358` (HOL Light byte-lemma deduplication) as not planned (rejected: keeping them only as issues under one parent quest; tracking `#1358`).

- ChaCha20: restate `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` as a Lean axiom about the opaque wrapper in `Rind/Armv7/` over `Rind/S2nChaCha20Poly1305.lean`'s transliteration of `chacha20_encrypt`, checked in `Rind/Armv7/Axioms.lean`. Extract HACL*'s state setup in `low/arm/chacha20.rs` and `chacha_armv4::chacha20_ctr32` via Aeneas and prove dispatch (empty buffer skips both, NEON from 192 bytes, integer below 192 or without NEON, `mid::chacha20::check_counter` prevents counter wrap).
- Poly1305 without NEON: verify that the pinned libcrux source in `low/portable/poly1305.rs` matches HACL*'s proven `Hacl_MAC_Poly1305`, restate its streaming contracts against `Rind/Spec.lean`'s Poly1305, and prove rind's wrapper satisfies them.
- AEAD glue: prove `low/generic/chacha20poly1305.rs` (block-zero key derivation, AAD/ciphertext padding, length encoding, tag verification), shared with [the portable ChaCha20-Poly1305 proof](/quest/m5/verified/chacha20-poly1305-portable.md) (whichever lands first proves it for both). Reuse `Rind/X86_64/ChaCha20Poly1305Api.lean` for the public API and `mid` glue if armv7 reaches the same code.
- NEON hypotheses: where [NEON ChaCha20](/quest/m5/verified-armv7/chacha20-neon.md), [ChaCha20 constant time](/quest/m5/verified-armv7/chacha20-ct.md), or [NEON Poly1305](/quest/m5/verified-armv7/poly1305-neon.md) has not yet landed, take its contract as an explicit hypothesis (as `AwsLc` on aarch64 and `OnePass` on x86_64 do) for its quest to discharge.
- Check bytes and axioms and update `proofs/README.md`. Add armv7's `chacha20poly1305/*` and `xchacha20poly1305/*` entries to `benchmarks/verified.toml` (with no `cpu` filter, covering both tiers per [the epic's README](/quest/m5/verified-armv7/README.md)) only once no NEON or CT hypothesis remains.

## Related

- [Portable ChaCha20-Poly1305 proofs](/quest/m5/verified/chacha20-poly1305-portable.md) - shares the RFC 8439 spec and separate-pass glue
- [armv7's ChaCha20 routines are constant-time](/quest/m5/verified-armv7/chacha20-ct.md) - discharges ChaCha20 CT contracts
- [armv7's NEON ChaCha20 is proven](/quest/m5/verified-armv7/chacha20-neon.md) - discharges NEON ChaCha20 contract
- [armv7's NEON Poly1305 is proven](/quest/m5/verified-armv7/poly1305-neon.md) - discharges NEON Poly1305 contract

## Closes

- [#1362](https://github.com/kixel-ai/rind/issues/1362)
