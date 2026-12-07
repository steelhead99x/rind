# [S] Correct SPDX headers on files embedding narrower-licensed upstream code

## Goal

Every file in the repository that embeds narrower-licensed upstream code carries an accurate `SPDX-License-Identifier` and copyright notice matching its upstream provenance, and both code generators and a manifest-driven check prevent future drift.

Non-goals: changing crate-level licensing in `Cargo.toml` or rewriting third-party repositories.

## Plan

Requested by the maintainer during [kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294) as one repo-wide pass.

- Inventory files across the repo that embed upstream code or machine-code word lists under `Apache-2.0 OR ISC OR MIT-0` (focusing on `proofs/hol-light/` word lists such as `proofs/hol-light/armv7/{chacha_armv4,sha256_armv4,aes_hw_encrypt}.ml`, structured assembly copies such as `aes_gcm_vaes/*.s` and `chacha20poly1305/*.s`, and Rust ports of upstream routines under `rind/src/low/`). Note that `rind/src/low/arm/aws_lc/aesv8-armx.s:1-2` already carries `SPDX-License-Identifier: Apache-2.0` from `admin/import-aws-lc:907-917`; its Rust wrapper `aesv8_armx.rs` only `include_str!`s it.
- Map each flagged file back to its exact upstream source and license, and update its SPDX header (and copyright line where required by the upstream license).
- Update any generator script that emits embedded upstream code/word lists so regenerated files keep the narrower SPDX header.
- Add a lightweight, manifest-driven check (running in `just ci` without brittle heuristics) verifying that every tracked imported/embedded file carries its declared narrower SPDX header.

## Closes

- [#1541](https://github.com/kixel-ai/rind/issues/1541)
