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

# Run the tests of FAMILIES, such as `aes rsa` (admin/test-scope.toml), whatever the branch changed.
test +FAMILIES:
    nix develop --command sh/test.sh {{FAMILIES}}

# Run rind's unit tests through the ABI trampoline, for FAMILIES such as `aes rsa` (admin/test-scope.toml), or those the branch changed.
abi-check *FAMILIES:
    nix develop --command sh/abi-check.sh --families "{{FAMILIES}}"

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

# Regenerate the imported code and compare it with the committed code, for one upstream with `--only s2n-bignum`; `--list` names them.
regenerate *ARGS:
    sh/subshell.sh regenerate -- admin/regenerate {{ARGS}}

# Rewrite rind's copies of s2n-bignum's routines, or DRIVERS' alone, such as `p256 mlkem` (admin/parse-asm/driver.*.py).
parse-asm *DRIVERS:
    sh/subshell.sh regenerate -- admin/parse-asm/all.sh {{DRIVERS}}

# Check for secret-dependent branches and addresses under Valgrind, in all or part of a suite, such as `unit aes` (Linux only).
ctgrind *ARGS:
    sh/subshell.sh ctgrind -- admin/ctgrind {{ARGS}}

# Compare rind's imported routines with the code their proofs checked, or one with `--routine bignum_add` (outside `quest gate`, which it runs itself).
[no-exit-message]
prove-bytes *ARGS:
    sh/prove.sh bytes {{ARGS}}

# Check proofs, such as `just prove lean Rind.X86_64.AesGcm`, waiting for a Lean slot before the run's time budget starts (outside `quest gate`, which it runs itself).
[no-exit-message]
prove *ARGS:
    sh/prove.sh {{ARGS}}

# Dispatch every scheduled workflow on the release PR (default: the open one), wait, and record the result on its head.
release-check *ARGS:
    nix develop --command sh/release-check.sh {{ARGS}}

# Publish a release PR landed since BEFORE.
release $BEFORE="":
    sh/release.sh "$BEFORE"
