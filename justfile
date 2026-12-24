#!/usr/bin/env just --justfile
# Using Just: https://github.com/casey/just?tab=readme-ov-file#installation
#
# Every recipe is a menu entry: one line that runs a tool, or a script under
# sh/. Logic belongs in the script.

# List the recipes.
default:
    just --list

# check covers only the crates the branch changed plus everything depending on
# them, and `--all` the whole workspace, narrowing rind's tests to the
# primitives it changed (admin/test-scope) and leaving out rind's dependents
# for such a change. ci runs quest.toml's tasks the diff reaches, reusing this
# host's passes for the same inputs. BASE defaults to the PR base, then a main
# upstream, then origin/main.

# Format, lint, and test what the branch changed since BASE, plus its dependents, and run the quick repository lints.
check $BASE="":
    sh/dispatch.sh check "$BASE"

# Run the pre-PR gate over the branch diff against BASE, or every task with `--all`.
ci $BASE="":
    sh/ci.sh "$BASE"

# Report the tasks ci runs, without running them.
ci-select $BASE="":
    sh/ci.sh "$BASE" --query

# Auto-fix lint and formatting for what the branch changed since BASE.
fix $BASE="":
    sh/dispatch.sh fix "$BASE"

# Build, lint, and test armv7 on each CPU tier, under qemu or natively on an aarch64 host that runs AArch32 code (Linux only).
armv7:
    sh/subshell.sh armv7 -- sh/armv7.sh

# Build, lint, and test SHELL's target, such as s390x or riscv64, under qemu
# unless the host runs it natively (Linux only).
qemu SHELL:
    sh/subshell.sh "{{SHELL}}" -- sh/qemu.sh

# Lint and test the portable backend, forced on this x86_64 Linux host.
portable:
    nix develop --command sh/portable.sh

# Lint each published crate under every combination of its Cargo features.
powerset:
    nix develop --command sh/powerset.sh

# Test the portable backend on wasm32-wasip2 under wasmtime, and the adapters on
# wasm32-unknown-unknown in Node (Linux or macOS).
wasm:
    sh/subshell.sh wasm -- sh/wasm.sh

# Test the portable backend under Miri for TARGET, such as s390x-unknown-linux-gnu or i686-unknown-linux-gnu (Linux only).
miri TARGET="x86_64-unknown-linux-gnu":
    sh/subshell.sh miri -- sh/miri.sh {{TARGET}}

# Check proofs, such as `just prove lean Rind.X86_64.AesGcm`, waiting for a Lean slot before the run's time budget starts (outside `quest gate`, which it runs itself).
[no-exit-message]
prove *ARGS:
    sh/prove.sh {{ARGS}}

# Dispatch every scheduled workflow on the release PR (default: the open one), wait, and record the result on its head.
release-check *ARGS:
    nix develop --command sh/release-check.sh {{ARGS}}

# Open or update the release PR, then publish a release PR landed since BEFORE.
release $BEFORE="":
    sh/release.sh "$BEFORE"
