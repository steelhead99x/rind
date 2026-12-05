# [XS] kixel-ai/rind hears of OPAQUE's account-presence timing fix

## Goal

kixel-ai/rind is offered this fork's fix for the account-presence branch in `respond` (`rind/src/high/opaque.rs`), so the next sync does not bring the old code back.

## Plan

- Fixed in this fork: `Credential::record` is always a record, `ServerSetup::fake_record` supplies RFC 9807's fake one for an unknown account and `ServerSetup::load_record` loads either from one lookup, and `respond` selects the masking key and `ServerLogin::finish` its verdict on a secret flag, without a branch. `high::opaque::tests::account_presence_stays_secret` checks it under ctgrind.
- Offer it with the other fork changes in m5's upstream-reports (`quest/m5/upstream-reports.md`), drafted in [upstream-report-drafts](/admin/upstream-report-drafts.md#opaque-login-without-a-branch-on-account-presence). The maintainer dropped it as a kixel-reports advisory on 2026-12-05 ([steelhead99x/rind#435](https://github.com/steelhead99x/rind/pull/435)), since kixel-ai/rind#1054 kept the branch on purpose.

## Waiting

- Maintainer: the offer now lives in m5's upstream-reports, which an m2 quest cannot require. Delete this quest with `quest rm`, since m5 tracks the offer (recommended), or move it to m5 with `quest mv`.
