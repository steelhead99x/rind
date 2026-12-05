# [S] The portable backend's SHA-1 is as fast as aws-lc's integer code

## Goal

On the weekly bench's portable row, SHA-1 and HMAC-SHA-1 take no more than aws-lc's time from 1200 B up, closing the 1.11 to 1.24× gap that `benchmarks/gaps.toml`'s portable SHA-1 entry records, without slowing armv7 without NEON, which already runs aws-lc's integer `sha1_block_data_order_nohw`.

## Plan

Planned 2026-11-27 (owner: close the top five benchmark gaps, overriding the entry's reason that SHA-1 is too rare on targets without assembly to speed up).

- Done in [steelhead99x/rind#348](https://github.com/steelhead99x/rind/pull/348): the portable `generic::sha1` writes out all 80 rounds, so every schedule index is a constant, as aws-lc's integer code does. It passes `admin/ctgrind` on the portable backend, where `hmac::tests::secret_key_and_message` marks the key and message secret, and a differential test against RustCrypto's block function. armv7 keeps `arm::sha_armv4`'s aws-lc routine, so it can't slow down.
- Re-measured on fork main e193ce229 (2026-12-05, shared 2-core Xeon VM, the bench's portable row forced: `--cfg rind_portable`, aws-lc with `AWS_LC_SYS_NO_ASM=1` at opt-level 2). `swole sim` counts rind at 0.93 to 0.95× aws-lc's instructions from 1200 B up for SHA-1 and 0.86 to 0.94× for HMAC-SHA-1, and 0.63 to 0.93× its estimated cycles across both. Wall-clock times on this VM swung by up to 1.7× between runs, so they decide nothing.
- The report's portable column can't confirm it yet. That column comes from kixel-ai/rind's weekly run (46185734689), and upstream main still runs the rolled loop. The fork's own scheduled `bench` runs have failed since 2026-11-12.
- If both rows hold at or under 1.0× from 1200 B up, the report refresh removes the gap's entry and this quest. If either does not, the next step goes here.
- If the Xtensa block grew much, keep a rolled body there, as `sha512_rolled` does for SHA-384/512, since its small instruction cache is why (ALGORITHMS.md).

## Waiting

- Maintainer (PC): time the portable row's `sha1/*` and `hmac-sha1/*` for a fork commit that has #348, on a report host or a fork `bench` run (`benches='sha1 hmac'`, row `x86_64-unknown-linux-gnu` portable `generic`), and put the numbers in `benchmarks/report.json` with the next refresh. Done when both rows show from 1200 B up, either at or under 1.0× (remove the gap entry and this quest) or over it (write the next step under Plan).
- Maintainer (PC): on a host with the riscv64 target and QEMU, and with an ESP-IDF Xtensa toolchain, time `generic::sha1` on riscv64 against the rolled loop at 1350 B and 16 KB, and compare the Xtensa `.text` size of `sha1_compress_block` against the rolled loop's. The writers' hosts had neither toolchain. Done when riscv64 is no slower and the Xtensa block grew by a few hundred bytes at most, or else Xtensa gets a rolled body.
