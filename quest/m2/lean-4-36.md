# [L] rind's Lean proofs move to Lean 4.36.0 with its Mathlib and Aeneas

## Goal

`proofs/lean-toolchain` names Lean 4.36.0, `proofs/lakefile.toml`'s Aeneas and `flake.nix`'s `aeneas-release` (with `rust-charon` and all three tarball hashes) move together to an Aeneas nightly built on it, which brings Mathlib v4.36, and `admin/prove` on x86_64 Linux with AVX2 passes on it, as does `admin/prove lean` on aarch64 macOS up to its documented exit 1 for the x86_64-only intrinsic vectors, at `admin/import-vg`'s current pin.

## Plan

- Split from [vg-repin](/quest/m2/vg-repin.md): pyca/verified-garbage's models at `7768cb5e` fail on Lean 4.35.0 (`TCB/X86_64/Isa.lean` and `TCB/AArch64/Isa.lean` close a `Bool` goal with `rfl`, which 4.35 rejects), so that re-pin needs this first. Landing this alone keeps the re-pin's diff to VG's changes.
- Aeneas nightlies from `nightly-2026.11.25-fb44cb4` on build on Lean 4.36.0; `nightly-2026.11.29-b434e6e` ships the macOS and Linux library archives and the `aeneas`/`charon` tarballs. Take its Charon's `rust-toolchain` for `rust-charon`.
- Beneficial AI Foundation's elliptic-curve main is still on Lean 4.35.0 (2026-11-29). Lake builds the pinned revision against the root's Mathlib, so try it on v4.36 first; if it breaks, pin a later revision or patch the break and report it upstream.
- The vendored curve25519-dalek specs (`ForHumans`, `Proofs`) build in rind's Lake project under its toolchain, so they must build on 4.36 too. `admin/prove dalek`'s `aeneas-dalek-release` follows `curve25519-dalek/lean/AENEAS_VERSION.txt` and stays separate.
- A new Aeneas may translate rind's Rust differently. Rerun the whole translation, fix the proofs it breaks, and keep `Rind/<Arch>/Axioms.lean`'s pinned axiom sets unchanged.
- Check VG's models at the current pin still build on 4.36; they import only Lean core.
