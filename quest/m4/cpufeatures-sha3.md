# [XS] ctgrind builds the oracle's Keccak with its default backend

## Goal

`admin/ctgrind` no longer passes `--cfg keccak_backend="soft"`, and the aarch64 release ctgrind jobs pass `high::kem::tests::crosscheck`. The `UPSTREAM.md` entry "cpufeatures reports SHA3 from SHA-512 alone" goes.

## Plan

cpufeatures reports `sha3` on aarch64 Linux from `HWCAP_SHA512` alone through 0.3.1 ([RustCrypto/utils#1627](https://github.com/RustCrypto/utils/issues/1627)); [RustCrypto/utils#1565](https://github.com/RustCrypto/utils/pull/1565) fixed it on master. Once a release carries it and `Cargo.lock` takes it (through Dependabot or a `cargo update -p cpufeatures`), drop the flag and its comment, and run the entry's reproduction on an arm64 Linux host.

## Waiting

- RustCrypto/utils: a cpufeatures release after 0.3.1 that contains [#1565](https://github.com/RustCrypto/utils/pull/1565) (check: `cargo search cpufeatures --limit 1` shows a newer version, and its `src/aarch64.rs` requires both `HWCAP_SHA3` and `HWCAP_SHA512` for `sha3`).
