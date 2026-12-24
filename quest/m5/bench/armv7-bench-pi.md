# [S] Run bench.yml main native armv7 rows on public-aarch32 (pi)

## Goal

Route `.github/workflows/bench.yml`'s `main` native `armv7-unknown-linux-gnueabihf` rows (`native` and `no-crypto`) onto the Raspberry Pi 5 `public-aarch32` runner (`[self-hosted, public-aarch32]`) once `pi` is provisioned and `kixel-ai/dotfiles` admits `bench.yml@refs/heads/main`, while keeping branch, fork, and non-`main` dispatches on hosted `ubuntu-24.04-arm`, preserving the loud `setarch linux32` preflight failure on unsupported hardware, and establishing the Cortex-A76 comparison baseline.

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ route `bench.yml`'s `main` native `armv7` rows to `public-aarch32` once the Pi 5 exists and `kixel-ai/dotfiles` admits `bench.yml` (rejected: closing and accepting hosted `ubuntu-24.04-arm` AArch32 failures).

- Update the two `armv7-unknown-linux-gnueabihf` matrix rows in `.github/workflows/bench.yml` to select `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-aarch32"]') || 'ubuntu-24.04-arm'`, matching the upstream-`main` allowlist guard pattern in [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md) so branch, fork, and non-`main` dispatches stay on hosted runners.
- Guard the Ubuntu-only `apt-get` / `sudo dpkg --add-architecture armhf` / `dtolnay/rust-toolchain` / `Install swole` steps with `runner.environment != 'self-hosted'`, and run the self-hosted `armv7` timing steps through a Nix shell with the armhf cross toolchain and pinned `packages.swole` (reusing `bench-native` from [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md) if it has landed, or adding it if this quest lands first), unsetting `CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER` if any shell sets `qemu-arm` (Swole refuses configured Cargo runners and `pi` executes AArch32 natively), without breaking the hosted `ubuntu-24.04-arm` fallback.
- Preserve `Record the CPU`'s `setarch linux32` hard preflight failure on hardware without AArch32 EL0 support, and record the runner, actual CPU model (Cortex-A76), and selected tier/mask in the step summary.
- Update `.github/workflows/bench.yml` comments, `UPSTREAM.md` ("Some GitHub arm64 runners lack AArch32"), `TESTING.md`, and `admin/bench-report` prose/docs so `armv7` timings on `pi`'s Cortex-A76 are documented as a separate CPU baseline rather than a continuation of hosted Neoverse timings.
- Verify: before merging, run `just ci` (`gh` workflow checks) and dispatch a scoped `bench.yml` (`-f benches='cipher'`) on the PR branch to confirm the hosted fallback runs cleanly; after merging to `main`, run a `main` dispatch verifying both `armv7` rows (`native` and `no-crypto`) route to and complete cleanly on `public-aarch32` in one dispatch, and let the first scheduled Pi run establish scheduled Cortex-A76 history (`admin/bench-report`'s `previous_run` reads only `--event schedule` runs; keep its existing cross-CPU gap confirmation intact since `tier_name` intentionally keys tiers independently of CPU and `pair` rebuilds the base commit on the same runner).

## Waiting

- kixel-ai/dotfiles: `quest/m2/runner-pi.md` provisions `pi` with a `public-aarch32` runner and [kixel-ai/dotfiles#1191](https://github.com/kixel-ai/dotfiles/issues/1191) admits `kixel-ai/rind`'s `bench.yml@refs/heads/main` to `public-aarch32`; check that `gh issue view 1191 -R kixel-ai/dotfiles --json state --jq .state` prints `CLOSED` and `gh api --paginate orgs/kixel-ai/actions/runners --jq '[.runners[] | select(.status == "online" and any(.labels[]; .name == "public-aarch32"))] | length'` is at least `1`.

## Closes

- [#2106](https://github.com/kixel-ai/rind/issues/2106)

## Related

- [Run weekly bench.yml on azure-ci and azure-arm](/quest/m5/bench/azure-bench-workflow.md) - sibling migration for x86_64 and aarch64 `bench.yml` rows and Nix `bench-native` shell
- [rind's armv7 and Android ARM release legs run natively on the Pi](/quest/m4/release-aarch32-pi.md) - sibling quest using the same `public-aarch32` Pi 5 runner class
