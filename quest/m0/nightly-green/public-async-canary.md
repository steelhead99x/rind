# [S] Switch lints and prove x86 jobs onto self-hosted public-async runners

## Goal

`.github/workflows/lints.yml` (`powerset`) and `.github/workflows/prove.yml`'s existing Nix-backed x86_64 Linux jobs (`bytes`, `keys`, `hol-light-aarch64`, `hol-light-x86_64`, `hol-light-armv7`, `cosim`, `vg`'s x86_64 row, `spec-server-build`, and `spec-tests`) run on `azure-ci`'s self-hosted `[self-hosted, public-async]` runners for scheduled, push-to-`main`, and `main`-dispatch runs on `kixel-ai/rind`, while keeping GitHub's hosted runners on branches and forks. `.github/actions/nix` and `prove.yml`'s `vg` AppArmor `sysctl` step skip cleanly on self-hosted NixOS runners. Before-and-after measurements confirm the `lints.yml` canary (unblocking `kixel-ai/dotfiles`' `public-async-slots.md`) and `prove.yml` complete reliably on `public-async` without regressing `public` merge-queue latency (keeping `vg`'s x86_64 row hosted with the reason documented if Intel SDE hits a container restriction), and each switched job's `timeout-minutes` is sized from its measured duration.

Non-goals: switching `prove.yml`'s `select` (non-Nix, always exits 1 on `main` when `inputs.jobs` is set) or `neon` (ARM, non-Nix); switching the remaining async workflows ([public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md)); re-adding `prove.yml`'s `lean` job ([prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)); moving ARM/macOS/Windows legs, measurement jobs (`bench`, `timing`, `ctgrind`), or release/publishing workflows.

## Plan

Decided 2026-12-12 (maintainer, `/quest-import` of [kixel-ai/rind#1863](https://github.com/kixel-ai/rind/issues/1863)): ✅ roll out `public-async` in two phases limited to Nix-backed x86_64 Linux jobs: first `lints` and `prove` as the canary and primary timeout win (and point [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) at `public-async`), then the remaining Nix-backed x86 jobs in [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md), keeping non-Nix Ubuntu/Docker jobs hosted (rejected: switching all nine workflows in one PR; migrating `sanitizers`, `build`'s `musl`/`ubuntu-latest`, and `fuzz` libfuzzer jobs into Nix shells).

- Route each switched x86_64 job with the `public-async` allowlist guard so branch and fork dispatches keep using hosted runners instead of sitting queued for 24 hours:
  ```yaml
  runs-on: ${{ github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-async"]') || 'ubuntu-24.04' }}
  ```
  (keeping `'ubuntu-latest'` as the fallback on `lints.yml`'s `powerset`, and keeping `vg`'s `ubuntu-24.04-arm` matrix row on hosted ARM).
- Guard `.github/actions/nix/action.yml` so `DeterminateSystems/nix-installer-action` is skipped when `runner.environment == 'self-hosted'` (the `kx-async` NixOS guest already provides `nix`), and guard `prove.yml`'s `vg` `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` step (`prove.yml:389-391`) with `if: matrix.os == 'ubuntu-24.04' && runner.environment != 'self-hosted'`. Verify `vg`'s x86_64 row runs cleanly under Intel SDE inside `kx-async`'s container; if SDE requires a privilege the container denies, keep `vg`'s x86_64 row hosted and document why.
- Verify the branch/fork fallback before merging by dispatching `lints.yml` (and a scoped `prove.yml`) on the PR branch and confirming both run on hosted Ubuntu runners.
- After merging to `main`, dispatch `lints.yml` and `prove.yml` on `main` (and observe a push-to-`main` `prove.yml` run). Separate queue wait, wall runtime, peak memory (noting `ci-async.slice`'s `MemoryHigh=32G` aggregate across `kx-async`'s 6 runners), and timeout/lost-runner outcomes against the pre-switch hosted baseline (where hosted `prove` x86 jobs timed out ~290 times in 14 days).
- Verify `public` merge-queue latency during concurrent `prove` load, set `timeout-minutes` on switched jobs from the measured durations, and update `TESTING.md` / workflow comments as needed.

## Waiting

- kixel-ai/dotfiles: [kixel-ai/dotfiles#994](https://github.com/kixel-ai/dotfiles/pull/994) merges and deploys the `public-async` slots to `azure-ci` so `kx-async` runners are online in `public-async`; check that `gh pr view 994 -R kixel-ai/dotfiles --json state --jq .state` prints `MERGED` and `gh api orgs/kixel-ai/actions/runners --jq '[.runners[] | select(.name | startswith("azure-ci-kixel-ai-public-async")) | select(.status == "online")] | length'` is greater than `0`.

## Related

- [kixel-ai/rind#1863](https://github.com/kixel-ai/rind/issues/1863) - closed by [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md)
- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - restores `prove.yml`'s `lean` job on `public-async` once this canary lands
- [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md) - switches the remaining Nix-backed async x86_64 workflows
- [proof-speed](/quest/m0/proof-speed/README.md) - measures `prove.yml` jobs after Lean returns (on each job's `main` runner)
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - unifies scheduled suites; its `nightly.yml` will need a `ci-public-workflows.nix` entry if calling `public-async` jobs
