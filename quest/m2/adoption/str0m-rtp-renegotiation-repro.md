# [XS] Reproduce str0m 0.26 keeping a removed RTP header extension after renegotiation

## Goal

Determine with a minimal reproduction against `str0m` 0.26.0 whether an RTP header extension removed during SDP renegotiation stays active on sent or received packets; if it reproduces, draft an upstream issue for `algesten/str0m` (for maintainer approval before posting); if not, record the evidence and close the issue.

Non-goal: changing `rind-str0m` (which only implements `str0m::crypto::CryptoProvider` and does not touch RTP header extensions).

## Plan

Surfaced during retroactive review of [kixel-ai/rind#1258](https://github.com/kixel-ai/rind/pull/1258) (`rind-str0m` on `str0m` 0.26) and recorded in [kixel-ai/rind#1377](https://github.com/kixel-ai/rind/pull/1377).

Decided 2026-12-02 (maintainer, `/quest-run`, settling [kixel-ai/rind#1386](https://github.com/kixel-ai/rind/issues/1386)): ✅ write a minimal reproduction against `str0m` 0.26.0 first; if it reproduces, draft an issue for `algesten/str0m` and ask the maintainer before posting (since `algesten/str0m` is outside the orgs agents may post in); if it does not reproduce, close with the evidence.

- Write a small standalone reproduction test against `str0m` 0.26.0 (and check upstream `algesten/str0m` HEAD as well): negotiate an initial SDP offer/answer with an RTP header extension, re-offer without that extension, and inspect whether the extension remains mapped/applied on newly sent or received packets (distinguishing a stale negotiated mapping from packets queued before renegotiation).
- Before drafting any upstream issue, read `algesten/str0m`'s AI/LLM policy (`AGENTS.md` / `CONTRIBUTING.md`; `str0m`'s `AGENTS.md` forbids generated-by lines in PR descriptions). Never post to `algesten/str0m` without explicit maintainer approval.
- Delete any temporary scratch harness before completing the quest, recording the outcome and evidence in the PR body (and on the issue).

## Closes

- [#1386](https://github.com/kixel-ai/rind/issues/1386)
