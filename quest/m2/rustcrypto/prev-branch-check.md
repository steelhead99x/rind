# [XS] rustcrypto-prev passes just check cleanly

## Goal

`just check` passes cleanly on the `rustcrypto-prev` branch without modifying the branch's pinned RustCrypto trait major versions (`digest 0.10`, `aead 0.5`, `signature 2`).

## Plan

On `origin/rustcrypto-prev` (after [kixel-ai/rind#1383](https://github.com/kixel-ai/rind/pull/1383), `70366e40`), `just check` fails on base issues that predate the branch's release setup:
- `Cargo.lock` pins `libcrux-ecdsa` 0.0.9 (flagged by `cargo deny` for `RUSTSEC-2026-0625`; `main` fixed it in [kixel-ai/rind#1292](https://github.com/kixel-ai/rind/pull/1292) by bumping to 0.0.10).
- `Cargo.lock` also pins yanked `pin-project-lite` 0.2.17 (fixed on `main` by bumping to 0.2.19 and adding its `cargo vet` delta audit in [kixel-ai/rind#1471](https://github.com/kixel-ai/rind/pull/1471)).
- `cargo fmt --check` was reported to flag `rind-digest/src/hmac.rs` under the branch's pinned toolchain.

Route:
- Open one branch-native cleanup PR targeting `rustcrypto-prev` (never copying `main`'s `Cargo.lock` wholesale, since `rustcrypto-prev` retains older RustCrypto trait versions).
- Port the minimal `libcrux-ecdsa` 0.0.10 and `pin-project-lite` 0.2.19 lockfile + `supply-chain/` audit updates to `rustcrypto-prev`, and run `cargo fmt` with the branch's pinned Nix dev shell if `cargo fmt --check` reports any diff.
- Confirm `just check` and `just audit` pass from a clean checkout of `rustcrypto-prev`.

## Related

- [previous-majors](/quest/m2/rustcrypto/previous-majors.md) - releasing and gating `rustcrypto-prev` with a ruleset and merge queue

## Closes

- [#1385](https://github.com/kixel-ai/rind/issues/1385)
