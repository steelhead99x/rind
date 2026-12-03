#!/usr/bin/env just --justfile
# Using Just: https://github.com/casey/just?tab=readme-ov-file#installation
#
# Every recipe is a menu entry: one line that runs a tool, or a script under
# sh/. Logic belongs in the script.

# List the recipes.
default:
    just --list

# check and ci cover only the crates the branch changed plus everything
# depending on them, and `--all` the whole workspace; check also narrows rind's
# tests to the primitives it changed (admin/test-scope), leaving out rind's
# dependents for such a change. BASE defaults to the PR base, then a main
# upstream, then origin/main.

# Format, lint, and test what the branch changed since BASE, plus its dependents, and run the quick repository lints.
check $BASE="":
    sh/dispatch.sh check "$BASE"

# Run the pre-PR gate over the branch diff against BASE; missing tools fail.
ci $BASE="":
    CI_STRICT=1 sh/dispatch.sh ci "$BASE"

# Run every CI module over every crate, as check.yml does nightly.
gate:
    just ci --all

# Report what CI selects before installing the dev shell or build caches.
ci-select $BASE="":
    sh/dispatch.sh ci "$BASE" --query

# Auto-fix lint and formatting for what the branch changed since BASE.
fix $BASE="":
    sh/dispatch.sh fix "$BASE"

# Build, lint, and test armv7 on each CPU tier, under qemu or natively on an aarch64 host that runs AArch32 code (Linux only).
armv7:
    nix develop .#armv7 --command sh/armv7.sh

# Build, lint, and test SHELL's target, such as s390x or i686, under qemu
# unless the host runs it natively (Linux only).
qemu SHELL:
    nix develop .#{{SHELL}} --command sh/qemu.sh

# Lint and test the portable backend, forced on this x86_64 Linux host.
portable:
    nix develop --command sh/portable.sh

# Lint each published crate under every combination of its Cargo features.
powerset:
    nix develop --command sh/powerset.sh

# Test the portable backend on wasm32-wasip2 under wasmtime, and the adapters on
# wasm32-unknown-unknown in Node (Linux or macOS).
wasm:
    nix develop .#wasm --command sh/wasm.sh

# Lint rind's library for bare-metal targets, built without std (Linux or macOS).
bare-metal:
    nix develop --command sh/bare-metal.sh

# Lint rind's library for the ESP32's Xtensa targets, with espup's `esp` toolchain.
xtensa:
    sh/bare-metal.sh xtensa

# Test the portable backend under Miri for TARGET, such as s390x-unknown-linux-gnu or i686-unknown-linux-gnu (Linux only).
miri TARGET="x86_64-unknown-linux-gnu":
    nix develop .#miri --command sh/miri.sh {{TARGET}}

# Run openmls's own test suite on rind-openmls, passing ARGS to cargo nextest run.
openmls *ARGS:
    nix develop --command sh/openmls.sh {{ARGS}}

# Check dependencies against deny.toml's advisories, licenses, and sources, and supply-chain/'s audits.
audit:
    cargo deny check
    cargo vet --locked

# Dispatch every scheduled workflow on the release PR (default: the open one), wait, and record the result on its head.
release-check *ARGS:
    nix develop --command sh/release-check.sh {{ARGS}}

# Open or update the release PR, then publish a release PR landed since BEFORE.
release $BEFORE="":
    sh/release.sh "$BEFORE"
