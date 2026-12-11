# [S] Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml

## Goal

`.github/workflows/queue-build.yml` inherits the self-hosted runner's remote `mbx` cache on x86_64 `Build` (switching `backend: local` to `backend: remote`), and enables `mbx` (queue guard, runner remote-cache inheritance, version-stamp private-state cleanup, and `mbx setup --yes` Cargo shim assertion) on `Build aarch64 Linux` (`public-linux-arm64`) once that runner guest is provisioned with `mbx`, bounded store/target GC, and remote-cache settings in `kixel-ai/dotfiles`.

Non-goals: changing merge-queue runner groups, changing `CHECK_QUEUE=1` test scope, or modifying hosted nightly/dispatched workflows.

## Plan

Settled 2026-12-10 (maintainer, [kixel-ai/rind#1750](https://github.com/kixel-ai/rind/pull/1750)): keep this quest sequenced after [queue-warm-measure](/quest/m1/queue-warm-measure.md)'s post-[kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746) local-mbx write window (`2026-12-12`), and provision `mbx` and its cache configuration on `public-linux-arm64` in `kixel-ai/dotfiles` before enabling the ARM workflow steps.

Verified state on `main`, in `jdx/mr-boxington-action` v1.7.4 (`b3ef673bd77c5426927fe8836c6185cdae04c2dd`), and in `kixel-ai/dotfiles`:

- `build` (`.github/workflows/queue-build.yml`) invokes `jdx/mr-boxington-action` with `backend: local` and no `version`, so it runs the `mbx` the slot puts on `PATH`; every live x86_64 `public` slot on `fedora`, `desktop` and `nixos` resolved `mbx 2.0.0` from its `Runner.Listener` `PATH` on 2026-12-11 ([kixel-ai/dotfiles#811](https://github.com/kixel-ai/dotfiles/pull/811)).
- In `jdx/mr-boxington-action` v1.7.4, `backend: local` explicitly exports `MBX_REMOTE_URL=''` (`src/index.ts:362`), blanking the remote cache settings exported by the x86_64 `public` runner slots (`kixel-ai/dotfiles`' `ci-slot/guest.nix:119-125`: `MBX_REMOTE_URL`, `MBX_REMOTE_NAMESPACE=public`, `MBX_REMOTE_TOKEN_FILE`, `MBX_REMOTE_TRUST_WRITES=true`). Setting `backend: remote` with `remote-url`, `server-url`, `namespace`, `token`, `token-file`, and `remote-mode` omitted inherits the runner's `MBX_REMOTE_*` environment untouched and verifies it via `mbx doctor --json` (`src/index.ts:285-305`, `action.yml:11-12,59-77`; omitting `backend` defaults to `github`, so `backend: remote` must be set explicitly, matching [moq-dev/moq#11255](https://github.com/moq-dev/moq/pull/11255) and [kixel-ai/rust2#1564](https://github.com/kixel-ai/rust2/pull/1564)).
- In `jdx/mr-boxington-action` v1.7.4, omitting `version` probes `PATH` first via `mbxOnPath()` and uses the runner's installed `mbx` while still setting `outputs.mbx-version` from `mbx --version`, downloading `latest` only if `mbx` is missing from `PATH` (`src/index.ts:232-237`, `action.yml:13-15`). `kixel-ai/dotfiles`' `ci-slot/guest.nix:118` puts dotfiles' pinned `mbx` on the `public` slot's `PATH` ([kixel-ai/dotfiles#805](https://github.com/kixel-ai/dotfiles/pull/805), matching [moq-dev/moq#11203](https://github.com/moq-dev/moq/pull/11203); rollout check tracked in [kixel-ai/dotfiles#811](https://github.com/kixel-ai/dotfiles/pull/811)).
- Trust boundary: the `public` runner group admits only allowlisted workflows (`kixel-ai/dotfiles`' `nixos/modules/ci-public-workflows.nix`, merge queues and protected branches), and sharing the `public` remote `mbx` cache for `rind` is already settled in [release-checks-speed](/quest/m1/release-checks-speed.md).
- `linux-aarch64` (`Build aarch64 Linux`, `.github/workflows/queue-build.yml:120-142`) runs on `public-linux-arm64` (the Mac mini's Tart Ubuntu guest, `kixel-ai/dotfiles`' `mini/public-linux-arm64-guest.sh:104-128`), which currently installs only Nix, Git, and the GitHub Actions runner: it has no `mbx` binary on `PATH`, no bounded `MBX_CACHE_DIR` / `MBX_TARGET_ROOT` / `MBX_GC_AUTO=false` / job-boundary `mbx gc`, and no `MBX_REMOTE_*` settings (which is why [kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746) left it without `mbx`). `flake.nix:620-635` already carries the `mbx-shim` hook to place the shim ahead of the dev shell's toolchain once `mbx` is installed and configured.

Implementation guidance (two-phase rollout):

- **Phase 1 (x86_64 `Build`, after [queue-warm-measure](/quest/m1/queue-warm-measure.md) completes):** switch `backend: local` to `backend: remote` (leaving `remote-url`, `server-url`, `namespace`, `token`, `token-file`, and `remote-mode` unset so the slot's `MBX_REMOTE_*` env is inherited). Keep the `Require main's merge queue` guard, the >= 1.31.0 floor note, the per-workspace version-stamp `mbx clean --under "$RUNNER_WORKSPACE"`, and the `mbx setup --yes` executable-shim assertion. Update `queue-build.yml`'s comments to reflect remote cache inheritance.
- **Phase 2 (`Build aarch64 Linux`, only after `public-linux-arm64` is provisioned in `kixel-ai/dotfiles`):** do not add `mbx` steps to `linux-aarch64` while `public-linux-arm64` lacks `mbx` and its cache config, because a mandatory `mbx setup --yes` shim check or missing remote config would fail every merge group. First provision `mbx` on `PATH`, bounded store/target config (`MBX_CACHE_DIR`, `MBX_TARGET_ROOT`, `MBX_GC_AUTO=false`, job-boundary `mbx gc`), and remote-cache settings (`MBX_REMOTE_URL`, `MBX_REMOTE_NAMESPACE`, `MBX_REMOTE_TOKEN_FILE`, `MBX_REMOTE_TRUST_WRITES=true`) in `kixel-ai/dotfiles`' `mini/public-linux-arm64-guest.sh`, and verify live on `mini-public-linux-arm64` (`mbx --version` and `mbx doctor --json`). Only after that runner rollout is live, add the matching `Require main's merge queue` guard, `jdx/mr-boxington-action` (`backend: remote`, no `version:` pin), version-stamp cleanup, and `mbx setup --yes` executable-shim assertion to `linux-aarch64`. If Phase 1 lands before `public-linux-arm64` is provisioned, rewrite this quest to Phase 2 with a `## Waiting` entry on `kixel-ai/dotfiles` rather than enabling unprovisioned ARM steps.
- After each phase lands on `main`, inspect merge-group logs for `Build` (and `Build aarch64 Linux` after Phase 2) to verify `mbx doctor` reports the remote cache ready, remote `mbx` cache hits occur, and wall time / disk writes improve.

## Required

- [Measure the merge queue's writes once it builds through mbx](/quest/m1/queue-warm-measure.md) - completes #1746's 2026-12-12 local-mbx write baseline before enabling remote cache on `Build`

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - settles shared `public` remote `mbx` cache for `rind`
- [Measure CI and the thinner merge gate after ci-speed's changes](/quest/m1/ci-speed.md) - measures PR wait times and merge-gate compute
