# [S] The prove shell takes nixpkgs' Lean instead of elan

## Goal

`flake.nix`'s `prove` and `vg` shells take Lean from nixpkgs, at the version `proofs/lean-toolchain` names, instead of `elan` fetching it at run time, and `UPSTREAM.md`'s "nixpkgs' Lean cannot read Mathlib's cache" entry is deleted. Or, if Mathlib's cache still fails with it, that entry names the failure as reproduced.

## Plan

- nixpkgs' `lean4` 4.35.0 now ships `bin/leantar`, from leangz 0.1.19, where Lean's own toolchain bundles 0.1.20; the entry said the missing `leantar` was the blocker. Found in the 2026-11-29 recheck of [upstream-reports](/quest/m2/upstream-reports.md).
- First run `lake exe cache get` in `proofs/` with nixpkgs' Lean on Linux and macOS. If it unpacks Mathlib's cache and `admin/prove lean` builds, swap `pkgs.elan` for nixpkgs' `lean4` in both shells and check the version matches `proofs/lean-toolchain`, failing the shell loud when they differ.
- nixpkgs builds Lean with `USE_GITHASH=false`; if Lake then rejects Mathlib's cached outputs as built by another Lean, that is the reproduced failure the entry should name instead.
