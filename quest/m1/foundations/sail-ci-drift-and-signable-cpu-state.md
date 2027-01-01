# [M] Check Sail's output in CI and keep its seven CPU-state definitions apart

## Goal

CI fails, and the merge queue drops the PR, when `proofs/sail-trial/Armv9/` differs from what the Sail that `proofs/sail-trial/sail.nix` pins prints for the pinned Arm model. The seven definitions of Arm's registers and memory that the aarch64 calling rules need sit in a module of their own, `ArmState`.

Non-goals: changing any mark, counting `Armv9/` as audited, or relaxing the rule on ISA models in general.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import` of [#2689](https://github.com/kixel-ai/rind/issues/2689)):

- ✅ Run `proofs/sail-trial/sail.nix` in CI, with a read-only token and no secrets, to catch drift automatically (rejected: regenerating only locally; closing #2689 once [#2779](https://github.com/kixel-ai/rind/pull/2779) lands, with no CI check).
- ✅ Keep the exception to the seven definitions ([decision](https://github.com/kixel-ai/rind/issues/2689#issuecomment-8042110151)). (Manual maintainer signing was retired on 2026-12-30 in favor of explicit footnotes on `rind.kixel.me`.)

[#2779](https://github.com/kixel-ai/rind/pull/2779) proves `ArmPilot` against Sail's own output and states all 97 published aarch64 theorems about machine code over it. It leaves these two steps to a later PR. Its `proofs/sail-trial/LANDING.md`, step 5, holds the design below in full, and `TRUST.md` beside it says why the check is needed: until it exists, a hand edit to `Armv9/`, with its proof adjusted, passes everything.

### The drift check

- Add a `tier = "pr"` task to `quest.toml`, through `sh/dispatch.sh`, that runs `proofs/sail-trial/trial sail`. That prints Arm's whole model again and compares. A nightly job such as `regenerate.yml` gates no merge, so it is not enough.
- Its `paths` are `LANDING.md`'s list (`Armv9/`, `scripts/`, `trial`, `sail.nix` and `admin/import-sail`) and what else the command reads: `flake.lock`, from which `sail.nix` takes nixpkgs, `admin/upstream`, and `ArmPilot/Generated/Decode.lean`, which `extract.py` takes. No other change pays for the run.
- It takes about 9 minutes and 8.3 GB, plus building Sail when Nix has no copy. Measure it on the queue's runner against the `Build` job's 60-minute limit, and cap its memory as `sh/memory-cap.sh` does.
- The queue's job has a `contents: read` token and no secrets, but also `id-token: write` for the task cache. Nix builds Sail in its sandbox. Have `trial` run the binary without `ACTIONS_ID_TOKEN_REQUEST_URL` and `ACTIONS_ID_TOKEN_REQUEST_TOKEN`, and in a PID namespace of its own, since it could otherwise read them from its parents' environment. Add no permission to any workflow.
- Review changes to `Armv9/`, `scripts/`, `trial` and `sail.nix` together. Verify that the comparison still catches edits to the model and that `scripts/prep.py` cannot hide them.
- Run `sail.nix` exactly as it is. Any edit, even to its stale first comment, needs a new answer from the maintainer.
- Moving to a Sail release stays with `UPSTREAM.md`'s Sail entry, whose "Goes when" line says when `sail.nix` can go. Sail is proof tooling, which [upstream-updates](/quest/m1/upstream-updates.md) leaves out. This check then shows whether the release prints the same text.

### The seven definitions

- Move `VL`, `VL.bits`, `Machine`, `readLE`, `SailM`, `Mem_read` and `Mem_set` from `ArmPilot/EL0.lean` to a new module `ArmState` in `proofs/verified-garbage`, which `EL0.lean` imports. Names and bodies stay; `LANDING.md` has the text.
- That tree is in `UNAUDITED_TREES`. Add the module to `source_file` in `admin/lean_dependencies.py`, and have `module_trust_tags` give the seven footnote ¹ until they are grounded.

### What it leaves accurate

- Document what `TRUST.md` lists, the seven definitions, and the rule that counts `Armv9/` as checked because this CI gate compares it.
- Rewrite the "Remains" section of [armpilot-discharge-vg](/quest/m1/foundations/armpilot-discharge-vg.md) if it still lists work #2779 finished.
- Say in `TRUST.md`, `LANDING.md` and `admin/regenerate`'s header that CI now runs the check.

### Verify

- Change one function in `Armv9/` and see the task fail naming it, then restore it and see it pass. Run `trial controls` once.
- `just prove lean --changed`, since the move rebuilds what imports `EL0.lean`, then `admin/ledger check`, `admin/ledger-test` and `just ci`. No mark in `benchmarks/verified.toml` changes.

## Hosts

- linux - Sail Nix build and Lean checks run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: https://github.com/kixel-ai/rind/pull/2779 lands on `main`, bringing `proofs/sail-trial/`. Check with `gh pr view 2779 --repo kixel-ai/rind --json state`.

## Closes

- [#2689](https://github.com/kixel-ai/rind/issues/2689)

## Related

- [Name the CPU extensions each aarch64 calling rule may use](/quest/m1/foundations/aarch64-calling-rule-extensions.md) - changes `Trial/Relation.lean`, so it should land before the maintainer signs that file
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - the refinement this guards
