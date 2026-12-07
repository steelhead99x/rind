# [XS] admin/prove lean fails fast on any rind Lean file missing a module header

## Goal

`admin/prove lean` fails fast before invoking Lake when any non-exempt `.lean` file in `proofs/Rind/` or `proofs/verified-garbage/RindIsa/` lacks a leading `module` header, preventing accidental regressions of incremental `.olean` builds after [kixel-ai/rind#1503](https://github.com/kixel-ai/rind/pull/1503).

Non-goals: modifying or linting third-party Lean files outside rind's proof directories.

## Plan

- After [kixel-ai/rind#1503](https://github.com/kixel-ai/rind/pull/1503) converted `proofs/Rind/` and `proofs/verified-garbage/RindIsa/` to Lean 4's `module` system, open proof PRs merging older branches can still add or restore non-module files in those roots that break or slow incremental builds without an immediate diagnostic. (Separate helper libraries outside those two roots, such as `proofs/verified-garbage/AvxIfma/Exchange.lean` and `proofs/verified-garbage/Cosim/Rind.lean`, remain out of scope here.)
- Add a fast pre-build check in `admin/prove` (run before `lake_build` in `admin/prove lean`, and also runnable from fast local checks such as `just ci` / `admin/prove` lints if cheap) that scans every `.lean` file under `proofs/Rind/` and `proofs/verified-garbage/RindIsa/`, skipping leading whitespace and line/block comments (`--` and `/- ... -/`), and fails with a clear file path and message if the first token is not `module` (allowing an explicit minimal exemption list if any non-module entrypoint file exists).
- Add a small regression test covering a valid `module` file (with leading doc/block comments), a missing `module` header, and an exempted file if any.

## Closes

- [#1581](https://github.com/kixel-ai/rind/issues/1581)

## Related

- [prove.yml's hosted lean job completes within its time and memory limits](/quest/m0/nightly-green/prove-lean-time-limit.md) - relies on incremental Lean module builds staying intact
