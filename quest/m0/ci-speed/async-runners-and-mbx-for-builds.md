# [M] Route allowlisted Linux builds/sanitizers/vg to async slots, wire mbx on build/miri/Windows/macOS, and cache con-leche

## Goal

Move already-allowlisted Linux jobs on `main` (`build (ubuntu-latest, stable)`, `sanitizers / asan (ubuntu-latest)`, `sanitizers / tsan`, `prove / vg (ubuntu-24.04-arm)`) onto `public-async` / `public-async-arm64`, wire `mbx` across `public-async` (`build`, `sanitizers`, `miri`) and read-only OIDC `setup-mbx` across hosted Windows/macOS `build.yml` legs (splitting `windows-latest` debug vs release once warm), delete unused `dev` and duplicate `release` prebuilds in `build.yml`, and package `con-leche` as a cached Nix derivation in `flake.nix`.

Non-goals: duplicating `ci-diet` matrix moves in [right-size-build-and-sanitizers](/quest/m0/ci-diet/right-size-build-and-sanitizers.md) or self-hosted Windows/Pi release legs in [release-checks-speed](/quest/m4/release-checks-speed.md); running untrusted PR/fork code on self-hosted runners.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ wire read-only OIDC `setup-mbx` on hosted Windows/macOS `build.yml` legs and split `windows-latest` debug/release once warm, rather than leaving hosted Windows/macOS cold until `public-windows` lands (rejected: leaving hosted Windows/macOS uncached).

Observed Dec 24 baseline (`51653317889`, `50664229248`, `ci-public-workflows.nix:44-70`):
- `build.yml`, `sanitizers.yml`, `miri.yml` are already allowlisted on `public-async`, and `prove.yml` is already allowlisted on `public-async-arm64`, yet `build (ubuntu-latest)` (`21.4m`), `sanitizers / asan (ubuntu-latest)` (`21.1m`), `tsan` (`4.9m`), and `vg (ubuntu-24.04-arm)` (`18m`) still run on 4-core GitHub-hosted runners with zero Cargo cache.
- Retained hosted Windows/macOS legs spend 65–72% of wall time compiling cold (`windows-latest` `31m10s` compile / `46m49s` total, `macos-latest` `21m49s` / `30m26s`, `i686-windows` `18m04s` compile), and every OS leg wastes `33s–119s` compiling an unused `dev` (`opt=0`) profile (`build.yml:59`) when all tests run `test-fast`.
- `nanoda.yml` compiles `con-leche` from source for `13.3m` (`2,081s..2,881s`) every week.

Implementation guidance:
1. **Route already-allowlisted `main` jobs to `public-async` / `public-async-arm64`**:
   - `.github/workflows/build.yml:45`: Route `ubuntu-latest` on `main` (respecting `inputs.runner`) to `["self-hosted","public-async"]`.
   - `.github/workflows/sanitizers.yml:31,78`: Add `inputs.runner` (matching `build.yml`/`check.yml`) and route `asan (ubuntu-latest)` and `tsan` on `main` to `["self-hosted","public-async"]`.
   - `.github/workflows/prove.yml:536`: Route `vg (ubuntu-24.04-arm)` on `main` to `["self-hosted","public-async-arm64"]` (already allowlisted in `dotfiles`).
2. **Wire `mbx` on `public-async` & read-only OIDC `setup-mbx` on hosted Windows/macOS**:
   - Use pinned `jdx/mr-boxington-action` (`backend: local`, `empty-volume-fallback: false`) + `mbx setup --yes` on `public-async` jobs in `build.yml` (`ubuntu-latest`, `wasm`, `portable`, `qemu`), `sanitizers.yml`, and `miri.yml` (check compatibility with `-Zsanitizer=` and Miri rustc wrappers; disable `mbx` wrapper only for any step where a nightly sanitizer/Miri target hits an `mbx` incompatibility, documenting why).
   - On hosted `windows-latest`, `windows-11-arm`, `i686-windows`, and `macos-latest` legs in `build.yml`, add job-level `permissions: contents: read, id-token: write` (hosted legs only) and wire pinned `kixel-ai/quest/.github/actions/setup-mbx` with `auth: oidc`, `mbx-write: false` (matching `check.yml:89-97`; zero GitHub Actions 10 GB quota impact).
   - Once warm `mbx` is verified on `windows-latest`, split `windows-latest` into parallel `test-fast`+`abi-check` and `release` jobs (and overlap `nextest` setup with toolchain install where helpful) to halve its nightly critical-path wall time.
3. **Delete redundant prebuilds in `.github/workflows/build.yml:59,71`**:
   - Remove `cargo build -p rind` (`dev` profile, line 59) and `cargo build -p rind --release` (line 71, immediately compiled by `nextest --release`), saving `~1–2m` even on cold runs across every OS.
4. **Package `con-leche` in `flake.nix:1349` and `quest.toml:15`**:
   - Build `packages.con-leche` (matching `proofs/lean-toolchain`, or vendor its binary build cleanly in Nix) and add `packages.con-leche` to `quest.toml:15` `[repo] cache`, updating `admin/prove:2575-2581` to use `packages.con-leche` when available instead of compiling from `con-leche-src` for `13.3m` every week.
5. **Verify**: Run `actionlint`, `zizmor --offline .github`, `sh/test_nightly.py`, `sh/release-check.sh --check`, `just ci`, and test `nix build .#con-leche` + dispatched `build.yml`/`sanitizers.yml` runs.

## Related

- [Right-size nightly build and sanitizers matrices and drop 32 GiB digest loops](/quest/m0/ci-diet/right-size-build-and-sanitizers.md) - complementary matrix tier split
- [rind's release checks run in about 20 minutes on our runners](/quest/m4/release-checks-speed.md) - long-term release-check runner placement
