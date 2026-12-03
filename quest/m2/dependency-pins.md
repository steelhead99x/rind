# [S] Keep every pin something updates or checks

## Goal

Each version pin outside `Cargo.toml`'s workspace is either moved by an updater or checked against what it must match, and each CI install names a version, so a pin cannot drift for months unseen as `just` did.

## Plan

Found by the 2026-11-21 dependency audit.

- Done by the audit's PR, as the maintainer picked (2026-12-03): Dependabot covers `bun` for `/site` and `/site/deploy` and `cargo` for `admin/build-cost-fixtures/*` and `patch/fixture`, and `sh/tool-pins.sh` (the `toolpins` module of `just ci`) fails when one tool is pinned to two versions or the `just` pin differs from nixpkgs' just at `flake.lock`. `sh/tool-pins.sh --latest` prints each hand-set pin beside its newest release; on 2026-12-03 `cargo-nextest` 0.9.149 trailed 0.9.152 and `MATURIN_VERSION` 1.15.0 trailed 1.16.0. Take those once `taiki-e/install-action`'s manifest and `maturin-action` know them.
- Installs that name no version: `cargo install cargo-fuzz` (`fuzz.yml`), `cargo binstall -y cargo-codspeed` (`bench.yml`), `pip install cryptography mypy` (`python.yml`, with `--only-binary`), and the `python:3.11-*` job containers by tag. Pin the first two with `--version` and `--locked`, the pip installs with `==`, and the containers by digest, and add each to `sh/tool-pins.sh` so `--latest` reports it.
- `rind-python/cryptography/pyproject.toml` builds with `flit_core>=3.12,<4` and flit_core 4.2.0 is out (2026-10-27): try 4 and widen the bound, or record what stops it.
- `site/package.json` pins `entities` 4.5.0, and 9.0.0 is out. `site/src/lib/markdown.ts` takes `decodeHTMLStrict` from it: check that 9 still exports it, and take it or note why not.

## Related

- [Take what rind's upstreams changed since their pins](/quest/m2/upstream-updates.md) - the crates and copied code
