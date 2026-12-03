# [XS] kixel-ai/rind hears of OPAQUE's reflected-evaluation fix

## Goal

kixel-ai/rind gets a report that registration's `store` and login's `LoginState::finish` (`rind/src/high/opaque.rs`) stretch a server's evaluated element that equals the client's own blinded element, offering this fork's fix, so the next sync does not bring the old code back.

## Plan

- Found by the full review of steelhead99x/rind#349, which brought `opaque.rs` in unchanged from kixel-ai/rind. The owner decided (2026-11-28) to land the sync with upstream's code as is and plan this here, to fix in rind or raise upstream.
- Fixed in this fork ([#372](https://github.com/steelhead99x/rind/pull/372)): both paths compare the evaluated element's encoding with the blinded element the client sent, in constant time, and return `Error::BadSignature` before Argon2id. RFC 9807 and RFC 9497 do not name the case. `high::opaque::tests::refuses_reflected_evaluation` checks both groups and both paths with a stretch that fails if it runs.
- Report it in the [upstream-reports](/quest/m2/upstream-reports.md) batch, with the fix's PR linked.

## Required

- [upstream-reports](/quest/m2/upstream-reports.md) - the report goes out in its batch, at the maintainer's call
