# [L] armv7's ChaCha20-Poly1305 seal and open are proven

## Goal

Lean composes armv7's ChaCha20 and Poly1305 routine proofs with the Rust wrappers, CPU dispatch, and AEAD glue up to the public API: the proof holds unconditionally without NEON and under the NEON routines' contracts with NEON, so `cipher::ChaCha20`, ChaCha20-Poly1305, and XChaCha20-Poly1305 earn armv7's ✓ once the NEON and constant-time hypotheses are discharged.

## Plan

Split from `quest/m5/verified-armv7/chacha20-poly1305.md` after [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295) proved `ChaCha20_ctr32_nohw`. PR #1295 tracked the remaining pieces as GitHub issues only because quest v0.33 refuses new quest files on a non-planning branch; decided 2026-12-01 (maintainer, `/quest-import` in [kixel-ai/rind#1382](https://github.com/kixel-ai/rind/pull/1382)): ✅ promote `#1359`-`#1362` into four flat sibling quests replacing `chacha20-poly1305.md` and close `#1358` (HOL Light byte-lemma deduplication) as not planned (rejected: keeping them only as issues under one parent quest; tracking `#1358`).

- Done ([kixel-ai/rind#1451](https://github.com/kixel-ai/rind/pull/1451)): `Rind/Armv7/ChaCha20Cipher.lean` restates both `_SUBROUTINE_CORRECT` theorems and proves the dispatch; `Rind/Armv7/HaclPoly1305.lean` proves rind's copy of HACL*'s streaming Poly1305; `Rind/Armv7/ChaCha20Poly1305.lean` proves the state setup, the separate-pass glue in `low/generic/chacha20poly1305.rs`, and ChaCha20-Poly1305's public `aead::Key` seal and open, which `Rind/Armv7/Axioms.lean` checks.
- `cipher::ChaCha20`: port x86_64's `apply_keystream_spec` to armv7 over `chacha.cipher_spec`, including the counter-wrap refusal. The armv7 translation already starts from `ChaCha20::apply_keystream`.
- XChaCha20-Poly1305: armv7's `AeadDispatch` leaves out `RandomizedNonceKey`; extract its HChaCha20 subkey path and compose it with the ChaCha20-Poly1305 proofs, as x86_64's `ChaCha20Poly1305Api.lean` does.
- Restate the two ChaCha20 entry-to-return `_SAFE` theorems from `proofs/hol-light/armv7/chacha_armv4.ml`.
- Add armv7's `chacha20poly1305/*` and `xchacha20poly1305/*` entries to `benchmarks/verified.toml` (with no `cpu` filter, covering both tiers per [the epic's README](/quest/m5/verified-armv7/README.md)) only once no constant-time hypothesis remains.

- **Cumulative MAC length** (maintainer, 2026-12-04) ✅ Model the AAD, in-place message buffer and Poly1305 state as disjoint live ranges in the same 32-bit address space. Carry the witness through the public proof and derive the length bound for the padded RFC 8439 input (rejected: change the portable backend to a block interface). [Decision](https://github.com/kixel-ai/rind/pull/1451#issuecomment-7405170718)
- **Streaming Poly1305 source** (maintainer, 2026-12-04) ✅ Vendor HACL*'s streaming `Hacl_MAC_Poly1305` from libcrux-poly1305 0.0.8 into rind, with `reset` and `update` borrowing `state[0]` once, and translate it directly (rejected: a libcrux release, which AGENTS.md now rules out; an equivalence proof on 0.0.8; axiomatizing HACL*'s F* theorem). [Decision](https://github.com/kixel-ai/rind/pull/1451#issuecomment-7420778586)

## Related

- [Portable ChaCha20-Poly1305 proofs](/quest/m5/verified/chacha20-poly1305-portable.md) - shares the RFC 8439 spec and separate-pass glue

## Closes

- [#1362](https://github.com/kixel-ai/rind/issues/1362)
