# [S] armv7's HOL Light proofs share one copy of the code-read lemmas

## Goal

`proofs/hol-light/armv7/vpaes_encrypt.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml` reuse `proofs/hol-light/armv7/lib.ml`'s shared code-read lemmas instead of maintaining duplicate copies, with identical exported theorem statements and passing `admin/prove hol-light armv7`.

## Plan

Follow-up from [kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294), which creates `proofs/hol-light/armv7/lib.ml` with shared 128-bit, block, flag, and code-read helpers (`LOADED_BYTES64`). Currently `vpaes_encrypt.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml` each define their own copies (`VPAES_LOADED_BYTES64`, `SHA256_LOADED_BYTES64`, `SHA512_LOADED_BYTES64`, `SHA256_LOADED_BYTES32`, and `*_READ_BYTELIST_EQ_BYTES`).

- Wait until the open PRs editing `lib.ml` and those three files land ([kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294), [kixel-ai/rind#1453](https://github.com/kixel-ai/rind/pull/1453), [kixel-ai/rind#1455](https://github.com/kixel-ai/rind/pull/1455), [kixel-ai/rind#1456](https://github.com/kixel-ai/rind/pull/1456)).
- Add `needs "armv7/lib.ml";;` to `vpaes_encrypt.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml`, move `SHA256_LOADED_BYTES32` and the shared `READ_BYTELIST_EQ_BYTES` lemmas into `lib.ml` as single copies, replace duplicate uses, and delete the local copies (retaining any local corollary where a caller needs a distinct premise).
- Replay `admin/prove hol-light armv7` in a clean session and confirm exported theorem statements and `check_axioms ()` are unchanged.

## Required

- [aes-crypto-extension](/quest/m5/verified-armv7/aes-crypto-extension.md) - introduces `proofs/hol-light/armv7/lib.ml`
- [sha256](/quest/m5/verified-armv7/sha256.md) - edits `sha256_armv4.ml`
- [neon-aes-key-schedule](/quest/m5/verified-armv7/neon-aes-key-schedule.md) - coordinates with `vpaes` edits in [kixel-ai/rind#1455](https://github.com/kixel-ai/rind/pull/1455)

## Closes

- [#1466](https://github.com/kixel-ai/rind/issues/1466)
