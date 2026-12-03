# [XL] armv7's NEON Poly1305 is proven

## Goal

On armv7 with NEON, `low::arm::poly1305_arm::Poly1305Neon` computes RFC 8439's Poly1305 tag for every key and every split of the message into `add_bytes` calls: aws-lc's `openssl_poly1305_neon2_addmulmod` and `openssl_poly1305_neon2_blocks` are proven on the AArch32 model (constant time included), and rind's Rust port of `poly1305_arm.c` around them is proven in Lean.

## Plan

Split from `quest/m5/verified-armv7/chacha20-poly1305.md` after [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295) proved `ChaCha20_ctr32_nohw`. PR #1295 tracked the remaining pieces as GitHub issues only because quest v0.33 refuses new quest files on a non-planning branch; decided 2026-12-01 (maintainer, `/quest-import` in [kixel-ai/rind#1382](https://github.com/kixel-ai/rind/pull/1382)): ✅ promote `#1359`-`#1362` into four flat sibling quests replacing `chacha20-poly1305.md` and close `#1358` (HOL Light byte-lemma deduplication) as not planned (rejected: keeping them only as issues under one parent quest; tracking `#1358`).

- HOL Light (`proofs/hol-light/armv7/poly1305_arm.ml`): prove `openssl_poly1305_neon2_addmulmod` (`r = x * y + c` per lane mod `2^130 - 5`) and `openssl_poly1305_neon2_blocks` over two interleaved 26-bit-limb accumulators (`Fe1305x2`: lane 0 in even words, lane 1 in odd words), with the limb bounds preserved across calls, plus a `_SAFE` constant-time theorem for each.
- Extraction: add `armv7 poly1305_arm.bin openssl_poly1305_neon2_blocks..openssl_poly1305_neon2_addmulmod` to `admin/prove` and add a `.size` directive for `openssl_poly1305_neon2_addmulmod` in `poly1305_arm.rs`'s `global_asm!`.
- Lean: extract `low/arm/poly1305_arm.rs` via Aeneas and prove it against `Rind/Spec.lean`'s Poly1305 (key clamping, buffered partial blocks, combining the two lanes, final reduction, tag encoding), restating the HOL Light theorems as axioms in `Rind/Armv7/` checked in `Axioms.lean` (reusing `Rind/Poly1305Limbs.lean` where applicable).
- If [the Lean composition](/quest/m5/verified-armv7/chacha20-poly1305-lean.md) has landed with this contract as a hypothesis, discharge it. Once all NEON and CT hypotheses are discharged, add armv7's `benchmarks/verified.toml` entries.
- Update `low/arm/poly1305_arm.rs`'s doc header and `proofs/README.md`.

## Related

- [armv7's ChaCha20-Poly1305 seal and open are proven](/quest/m5/verified-armv7/chacha20-poly1305-lean.md) - discharges this routine's hypothesis for the armv7 ✓

## Closes

- [#1361](https://github.com/kixel-ai/rind/issues/1361)
