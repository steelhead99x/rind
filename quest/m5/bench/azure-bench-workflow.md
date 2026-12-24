# [M] Run weekly bench.yml on azure-ci and azure-arm

## Goal

`.github/workflows/bench.yml`'s `main` runs on `kixel-ai/rind` run on `azure-ci` (`[self-hosted, public-async]`) for `instructions` (once cross-vendor SwoleSim parity with hosted bisect runners is verified) and all nine `x86_64-unknown-linux-gnu` `native` matrix rows, and on `azure-arm` (`[self-hosted, public-async-arm64]`) for the three `aarch64-unknown-linux-gnu` `native` matrix rows, while keeping `armv7-unknown-linux-gnueabihf` (two rows), `gate`, and all branch, fork, and non-`main` bisect dispatches on GitHub's hosted runners. Before-and-after runs confirm clean NixOS execution (without `apt-get`, `dtolnay/rust-toolchain`, or compiling `cargo-swole`), repeatable ratios under `async.slice` load verified via `admin/bench-report gate`, no merge-queue latency regression on `public` or `public-linux-arm64`, and updated `benchmarks/gaps.toml`, `admin/bench-report` generated prose, `TESTING.md`, and workflow comments for the fixed Xeon 6973P-C and Cobalt 200 CPUs.

Non-goals: moving `armv7-unknown-linux-gnueabihf` rows off hosted `ubuntu-24.04-arm` (Cobalt 200 lacks AArch32, so `setarch linux32` fails); moving `timing.yml` or `ctgrind.yml`.

## Plan

Decided 2026-12-12 (maintainer): ✅ revisit the earlier 2026-12-12 `public-async` non-goal for `bench.yml` and run `bench.yml`'s x86_64 and aarch64 `main` jobs on `azure-ci` and `azure-arm` (rejected: keeping `bench.yml` on GitHub-hosted runners).

- Add a Nix dev shell in `flake.nix` for `native` timing rows (e.g., `bench-native`, providing pinned `rust-stable.minimal`, `packages.swole`, `jq`, `util-linux` for `lscpu`/`setarch`, `python3`, `cmake`, `pkg-config`, and `openssl`) separate from `devShells.bench`, which carries SwoleSim's `swole sim` toolchain. Keep `devShells.bench` unchanged for `instructions` (`swole sim`).
- Before switching `instructions` onto `azure-ci`, verify that `swole sim` instruction counts match between `azure-ci` (Intel Xeon 6973P-C) and hosted `ubuntu-24.04` (AMD EPYC) for the same commit so Kixel Quest bisects running on hosted non-`main` refs stay comparable to `main`'s `kixel-metrics` artifact; if vendor-specific CPUID differences cause counts to diverge, keep `instructions` on hosted `ubuntu-24.04` and document why.
- Apply the upstream-`main` allowlist guard so branch, fork, and non-`main` bisect dispatches stay on hosted runners instead of sitting queued for 24 hours:
  - `instructions` (if parity holds) and `x86_64-unknown-linux-gnu` `native` rows: `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-async"]') || 'ubuntu-24.04'`
  - `aarch64-unknown-linux-gnu` `native` rows: `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-async-arm64"]') || 'ubuntu-24.04-arm'`
  - `armv7-unknown-linux-gnueabihf` `native` rows stay on `'ubuntu-24.04-arm'`, and `gate` stays on `'ubuntu-24.04'`.
- In `native`, guard `dtolnay/rust-toolchain`, `Install swole`, and `Install OpenSSL` (`apt-get`) with `runner.environment != 'self-hosted'`, and run all non-skipped `native` shell steps (`Select benchmarks`, `Record the CPU`, `Run benchmarks`, `Save results`, and `Summarize`) inside `nix develop .#bench-native` on self-hosted NixOS runners (reusing Nix-cached `packages.swole`, `jq`, and `util-linux`, which the `ci-slot` runner PATH omits).
- Before merging, verify the branch fallback by dispatching a scoped `bench.yml` (`-f benches='sha2'`) on the PR branch and confirming every job runs on hosted Ubuntu runners.
- After merging to `main`, dispatch `bench.yml` twice on `main`, download both runs' `bench-*` artifacts, and run `admin/bench-report gate <second> --previous <first>` directly (since `bench.yml`'s `gate` job runs only on `github.event_name == 'schedule'` and compares only against the previous scheduled run), then observe the next scheduled run to confirm:
  - Ratio repeatability under concurrent matrix and `azure-ci`/`azure-arm` CI/agent load (`async.slice` `CPUWeight=20`) without spurious >10% gate failures.
  - `public` and `public-linux-arm64` merge-queue latency during concurrent `bench.yml` runs.
  - Any `benchmarks/gaps.toml` tier entries that close or open once x86_64 runs consistently on Intel Xeon 6973P-C (such as the AMD EPYC-only `aes*-kw-unwrap` gap) and aarch64 runs consistently on Cobalt 200.
- Size `timeout-minutes` on switched jobs from measured durations, and update `bench.yml` comments, `admin/bench-report`'s generated CPU-tiers prose and `gate` docstring (which currently say GitHub's runners draw random CPUs and run `armv7` on the same core as `aarch64`), and `TESTING.md`.

## Waiting

- kixel-ai/dotfiles: `azure-ci` is resized ([kixel-ai/dotfiles#1019](https://github.com/kixel-ai/dotfiles/pull/1019)), `azure-arm` is provisioned ([kixel-ai/dotfiles `quest/m0/azure-offload/azure-arm-host.md`](https://github.com/kixel-ai/dotfiles/blob/main/quest/m0/azure-offload/azure-arm-host.md)), and [kixel-ai/dotfiles#1024](https://github.com/kixel-ai/dotfiles/issues/1024) lands and deploys `bench.yml@refs/heads/main` admission for `public-async` on `azure-ci` and `public-async-arm64` on `azure-arm`; check that `gh issue view 1024 -R kixel-ai/dotfiles --json state --jq .state` prints `CLOSED`, `gh api --paginate orgs/kixel-ai/actions/runners --jq '[.runners[] | select(.status == "online" and (.name | startswith("azure-ci-kixel-ai-public-async")))] | length'` is at least `1`, and `gh api --paginate orgs/kixel-ai/actions/runners --jq '[.runners[] | select(.status == "online" and (.name | startswith("azure-arm-kixel-ai-public-async-arm64")))] | length'` is at least `1`.

## Related

- [Second public-async rollout](/TESTING.md#second-public-async-rollout) - results for the other Nix-backed x86_64 workflows
