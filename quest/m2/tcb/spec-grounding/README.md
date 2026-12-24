# Ground Rind-authored specs in publicly maintained upstream specs

## Goal

Every spec `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` lists is proven equal to a publicly maintained upstream spec with named human reviewers (with any LLM-transliterated non-Lean upstream spec also hash-pinned in `HUMAN_REVIEWED_FOUNDATIONS`) and leaves the list, so the rows it holds at `?` can earn a ✓ on their other foundations.

## Plan

Decided 2026-12-20 (maintainer, `/quest-yolo`, [rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)): ✅ strict, external only. A Rind-authored spec is a foundation only when it is audited upstream or proven equal to one; a vector-tested one leaves a row `?` at best (rejected: accepting vector-tested standard specs; holding only VG-derived specs to external equivalence).

Amended 2026-12-21 & 2026-12-22 (maintainer, `/quest-plan` pre-announcement & `✓` audits):
- ✅ Tiny standard specs (RFC 9001 5-byte AES/ChaCha header masks, SP 800-38A CBC/CTR, RFC 8017 PKCS#1 v1.5/OAEP, P-384/P-521 ECDSA) may leave `SPECS_AWAITING_GROUNDING` early via transitive-closure content-hash-pinned maintainer review in `HUMAN_REVIEWED_FOUNDATIONS` (`tiny-spec`) under `.github/CODEOWNERS` ([signed foundations](/CONTRIBUTING.md#signed-foundations), [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), while larger specs (including `Rind.Der`) still require external upstream grounding.
- ✅ Zero-loophole rule: only verbatim vendored upstream Lean specs (such as `Rind.SymCrypt.*`) pass without an inventory entry; any LLM-transliterated non-Lean upstream spec (HACL* F*, Vale, Cryptol, HOL Light) reached by `✓` ALSO requires transitive-closure hash-pinned CODEOWNERS sign-off in `HUMAN_REVIEWED_FOUNDATIONS` (`transliterated-spec`) and verbatim website display before unblocking `✓`.

- Ground a spec by preferring verbatim vendored upstream Lean (like `Rind.SymCrypt.*`), or by transliterating pinned publicly maintained upstream definitions with named human reviewers (HACL*'s F*, Vale's, aws-lc-verification's Cryptol, HOL Light's) into Lean, registering the transliteration in `HUMAN_REVIEWED_FOUNDATIONS` (`transliterated-spec`), and proving the Rind spec equal to it in Lean. Keep the Rind spec as the statement, delete its `SPECS_AWAITING_GROUNDING` entry, and refresh `benchmarks/lean-proofs.json` and any row it unblocks.
- A Lean port of an unaudited spec, such as Galois's `cryptol-specs` outside what aws-lc-verification proves, grounds nothing. Where no publicly maintained upstream spec exists and the spec is not signed off in `HUMAN_REVIEWED_FOUNDATIONS`, the quest waits on one.
- Thin glue over grounded specs, such as RFC 9001's five-byte masks, stays in `SPECS_AWAITING_GROUNDING` until either grounded externally or explicitly signed off by the maintainer with a transitive content hash in `HUMAN_REVIEWED_FOUNDATIONS`.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows
