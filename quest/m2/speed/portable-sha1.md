# [S] The portable backend's SHA-1 is as fast as aws-lc's integer code

## Goal

On the weekly bench's portable row, SHA-1 and HMAC-SHA-1 take no more than aws-lc's time from 1200 B up, closing the gap that `benchmarks/gaps.toml`'s portable SHA-1 entry records (up to 1.26× aws-lc's time for SHA-1 and up to 1.30× for HMAC-SHA-1 in [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689)), without slowing armv7 without NEON, which already runs aws-lc's integer `sha1_block_data_order_nohw`.

## Plan

Planned 2026-11-27 (owner: close the top five benchmark gaps, overriding the entry's reason that SHA-1 is too rare on targets without assembly to speed up).

- Done in [steelhead99x/rind#348](https://github.com/steelhead99x/rind/pull/348): the portable `generic::sha1` writes out all 80 rounds, so every schedule index is a constant, as aws-lc's integer code does. It passes `admin/ctgrind` on the portable backend, where `hmac::tests::secret_key_and_message` marks the key and message secret, and a differential test against RustCrypto's block function. armv7 keeps `arm::sha_armv4`'s aws-lc routine, so it can't slow down.
- Re-measured on fork main e193ce229 (2026-12-05, shared 2-core Xeon VM, the bench's portable row forced: `--cfg rind_portable`, aws-lc with `AWS_LC_SYS_NO_ASM=1` at opt-level 2). `swole sim` counts rind at 0.93 to 0.95× aws-lc's instructions from 1200 B up for SHA-1 and 0.86 to 0.94× for HMAC-SHA-1, and 0.63 to 0.93× its estimated cycles across both. Wall-clock times on this VM swung by up to 1.7× between runs, so they decide nothing.
- The report's portable column can't confirm it yet. `admin/bench-report weekly` imports only kixel-ai/rind's scheduled `bench` runs on main (46185734689 is the current one), and upstream main still runs the rolled loop. Timings from a report host or a fork dispatch can back the case, but they can't clear the gap. Such a run would use the x86_64 `generic` row's flags from `bench.yml` locally on `sha1` and `hmac` only, since a dispatch still runs every native row.
- #348 is offered to kixel-ai/rind among [upstream-reports](/quest/m5/upstream-reports.md)'s offers. CONTRIBUTING.md#upstream routes offers of fork changes there, and AGENTS.md forbids filing them to unblock rind. That rule supersedes the placement in the kixel-reports (the m2 quest, deleted once every finding was filed) batch decided on [steelhead99x/rind#412](https://github.com/steelhead99x/rind/pull/412) (2026-12-05, [steelhead99x/rind#432](https://github.com/steelhead99x/rind/pull/432)). No agent posts #348 to kixel-ai/rind directly. Accepted (maintainer, 2026-12-05, #432): this m2 quest waits on m5's maturity gate, since the offer goes out only when the maintainer says rind is mature enough, and the decline fallback below can start only after that.
- If upstream declines, the imported weekly tier keeps timing the rolled loop and still shows the slowdown, so `benchmarks/gaps.toml` keeps an `on = ["portable"]` entry for `sha1/*` and `hmac-sha1/*`, with a `reason` saying upstream declined and citing the fork's own measurement. This Goal is then rewritten to that measurement (a report host timing the portable row's flags).
- Once an upstream weekly run times the unrolled body: if both rows hold at or under 1.0× from 1200 B up, the report refresh removes the gap's entry and this quest. If either does not, the next step goes here.

## Waiting

- kixel-ai/rind: the offer waits with [upstream-reports](/quest/m5/upstream-reports.md)'s offers, for the maintainer to say rind is mature enough to offer its changes. Upstream main still compresses with the rolled `for t in (0..20).step_by(5)` loop, so its weekly portable row times the old code. This clears once upstream main has #348's unrolled `generic::sha1` (check: at the commit the refreshed `benchmarks/data/tiers.json` names, `git show <commit>:rind/src/low/generic/sha1.rs` succeeds and has `rounds5!(CH, 0x5a827999, 15);` but no `for t in` loop) and a scheduled weekly run after that lands in a refresh, or once kixel-ai/rind declines the offer, which starts the fallback above.
- Maintainer (PC): on a host with the riscv64 target and QEMU, time `generic::sha1` against the rolled loop at 1350 B and 16 KB. The writers' hosts had no riscv target. Done when riscv64 is no slower; a slowdown gets its own follow-up issue.
- Maintainer (PC): with an ESP-IDF Xtensa toolchain, compare the SHA-1 compression `.text` size against the rolled loop's, in matching optimized builds: `sha1_compress_padded`, which is `#[inline(never)]` (`rind/src/low/portable/sha.rs`), plus any SHA-1 helper the compiler emits out of line, such as `sha1_compress_block` or `sha1_compress_blocks`, since the wrapper's attribute does not force its callees inline. Done when it grew by a few hundred bytes at most; past that, Xtensa gets a rolled body.

## Related

- [rind's fork changes and proofs are offered upstream](/quest/m5/upstream-reports.md) - offers #348 to kixel-ai/rind, which this quest's gap waits on
