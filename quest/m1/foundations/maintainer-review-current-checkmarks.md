# [XS] Maintainer reviews and hash-pins the foundations of today's live ✓ entries

## Goal

Without waiting on `quarantine-layout` or ABI axioms, the maintainer reviews and signs off in `HUMAN_REVIEWED_FOUNDATIONS` (via a bot-opened PR approved by `@kixelated` with no merge-queue App bypass) every non-upstream Lean item reached by today's five live `✓` entries (`aarch64 x25519-ecdh`, `aarch64 sha3`, `x86_64 sha3` added by [kixel-ai/rind#2542](https://github.com/kixel-ai/rind/pull/2542), `portable sha3`, and `md5` on every architecture, which [kixel-ai/rind#2494](https://github.com/kixel-ai/rind/pull/2494) cleared and which reaches no HOL Light axiom): the six generated HOL Light axioms (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`), their reached transliterated specs (`HolX25519`, `Keccak`, and MD5's), and their reached slice of `Rind/Core.lean` and `Dispatch.lean`, and confirms GitHub rulesets enforce `.github/CODEOWNERS` on trust-boundary paths with no queue-App bypass.

Non-goals: signing off post-quarantine tiny specs or ABI call axioms (tracked in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), or reviewing `Rind.Der` or ISA models.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ split immediate human sign-off for today's live `✓` entries away from `quarantine-layout` and ABI axioms so our live `✓` marks carry real maintainer signatures over their generated HOL axioms and reached specs/shims right away (rejected: holding all sign-off behind `quarantine-layout`).

**State** ([PR #2593](https://github.com/kixel-ai/rind/pull/2593)). [Signed foundations](/CONTRIBUTING.md#signed-foundations) holds the rules. The 27 theorems behind the five entries are in `AWAITING_HUMAN_REVIEW` (`admin/lean_foundations.py`), so they keep their `✓` unsigned; any other `✓` is refused until its foundations are signed. They need 348 signatures (329 names, some of which differ between targets) over about 1,800 lines of Lean: 184 for X25519, 131 for SHA-3, and 127 for MD5, some of them shared. 44 of X25519's cannot be signed yet ([Waiting](#waiting)). One signature covers every target's identical copy.

- Print each foundation's text, digest, and size with `python3 admin/lean_dependencies.py --foundations <dir> --json`, where `<dir>` is the `dependencies` directory of `just prove lean`'s kernel replay.
- Empty `AWAITING_HUMAN_REVIEW` in the same PR, then delete it with the code that reads it.
- Open a bot-authored PR populating `HUMAN_REVIEWED_FOUNDATIONS` with the verified reviewer (`@kixelated`), review date, upstream links/pins, and transitive-closure SHA-256 digests for every non-upstream Lean item in those five closures.
- Have `@kixelated` inspect each declaration against its upstream theorem/spec/Rust source, approve the bot-opened PR, confirm GitHub rulesets enforce `.github/CODEOWNERS` on trust-boundary paths with no queue-App bypass (following `repo-settings`), and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, and `docs/benchmarks.md` (keeping compatible with [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)).

## Role

- advice - human review of the exact axiom, spec, and shim closures behind live `✓` entries

## Waiting

- Maintainer: `aarch64 x25519-ecdh` reads its keys through `Rind.Der`, whose theorems name 44 declarations in `Rind.Der.FunsExternal` (190 lines): 42 `opaque` stand-ins for encoders and `Debug` impls, which say nothing about what they return, and the shims `low::ct::into_public` and `low::ct::is_zero`. The 2026-12-22 rule refuses to sign anything in `Rind.Der`, so X25519 cannot keep its `✓` once its awaiting entry goes. May these be signed?
  - Sign `Rind.Der.FunsExternal` as `core-or-shim` (Recommended) - it defines no DER rule, and every other `Rind.Der` module stays refused
  - Restructure X25519's theorems so they never reach it - keeps the rule literal, but needs proof work before the `✓` can be signed
  - Drop X25519's `✓` until `Rind.Der` is grounded - loses a published mark over code that makes no DER claim
- Maintainer (action): inspect the six generated HOL Light axioms, reached transliterated specs (`HolX25519`, `Keccak`, and MD5's), and reached `Core.lean`/dispatch shims for today's five live `✓` entries, approve their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` on a bot-opened PR, and configure GitHub rulesets to enforce `.github/CODEOWNERS` on trust-boundary paths with no merge-queue App bypass. Check: `admin/ledger check` passes with the signed hashes and `gh api repos/kixel-ai/rind/rulesets` shows code-owner review required on `main` without bypass for trust-boundary paths.

## Related

- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - renders these signed declarations verbatim on `rind.kixel.me`
- [Maintainer reviews and hash-pins the eligible tiny specs and minimal ABI axioms](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - covers the post-quarantine wave
