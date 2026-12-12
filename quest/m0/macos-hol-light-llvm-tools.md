# [S] Fix hol-light shell llvm-tools discovery on macOS for admin/prove bytes

## Goal

Fix tool provisioning and discovery in the `hol-light` (and inherited `prove`) Nix dev shell so `nix develop .#hol-light --command admin/prove bytes` finds `llvm-ar`, `llvm-nm`, `llvm-readobj`, and `llvm-objdump` (plus any required GNU utilities) and passes cleanly on `aarch64-apple-darwin` as well as Linux.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ fix the `hol-light` shell on macOS (rejected: running `admin/prove bytes` on Linux hosts only).

- On `aarch64-apple-darwin`, `nix develop .#hol-light --command admin/prove bytes` passes `hol_axioms` and fails in `admin/apple-bytes check` with `FileNotFoundError` for `.../rust-minimal-1.98.1/lib/rustlib/aarch64-apple-darwin/bin/llvm-objdump`.
- `flake.nix` already sets `extensions = [ "llvm-tools" ]` on `rust-stable.minimal` in `hol-light`, and both `admin/prove` and `admin/apple-bytes`'s `tools_dir()` look in `$(rustc --print sysroot)/lib/rustlib/<host>/bin`. Also note `hol-light` lacks the `isDarwin` GNU-tools block (`bash`, `coreutils`, `gnused`, etc.) that `prove` adds via `inputsFrom = [ hol-light ]`, even though `admin/prove` documents running `admin/prove bytes` in `hol-light`.
- Diagnose why `rust-stable.minimal` with `llvm-tools` on `aarch64-apple-darwin` lacks `llvm-objdump` (and check `llvm-ar`, `llvm-nm`, `llvm-readobj`) at `tools_dir()`, fix the Nix shell or tool resolution without weakening `admin/apple-bytes`'s checks or proof claims, and verify `nix develop .#hol-light --command admin/prove bytes` in a fresh shell on both `aarch64-apple-darwin` and Linux.

## Hosts

- macos - reproduces on `aarch64-apple-darwin` and must be verified there alongside a Linux control

## Closes

- [#1671](https://github.com/kixel-ai/rind/issues/1671)
