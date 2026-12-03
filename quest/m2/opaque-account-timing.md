# [XS] kixel-ai/rind hears of OPAQUE's account-presence timing fix

## Goal

kixel-ai/rind gets a report of the account-presence branch in `respond` (`rind/src/high/opaque.rs`), offering this fork's fix, so the next sync does not bring the old code back.

## Plan

- Fixed in this fork: `Credential::record` is always a record, `ServerSetup::fake_record` supplies RFC 9807's fake one for an unknown account and `ServerSetup::load_record` loads either from one lookup, and `respond` selects the masking key and `ServerLogin::finish` its verdict on a secret flag, without a branch. `high::opaque::tests::account_presence_stays_secret` checks it under ctgrind.
- Report it in the [upstream-reports](/quest/m2/upstream-reports.md) batch, with the fix's PR linked.

## Required

- [upstream-reports](/quest/m2/upstream-reports.md) - the report goes out in its batch, at the maintainer's call
