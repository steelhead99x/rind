#!/usr/bin/env bash
# Lint and test the portable backend, as `just portable` runs it in the dev
# shell. `--cfg rind_portable` forces it on this x86_64 Linux host, so it runs
# without emulation, and dalek's serial backend is the one the architectures
# that need the portable backend run, rather than the AVX2 one dalek picks
# here.
set -euo pipefail

if [[ "$(uname -sm)" != "Linux x86_64" ]]; then
    echo "error: 'just portable' forces the portable backend on x86_64 Linux" >&2
    exit 1
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The bench and fuzz crates compare against other libraries, not backends,
# so these are rind and its adapters (sh/crates.sh).
list=$(sh/crates.sh)
read -ra packages <<<"$list"

# The explicit target keeps these builds apart from the host's, whose flags
# differ.
target=x86_64-unknown-linux-gnu
CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS=$(grep -v '^#' sh/portable-rustflags)
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS
cargo clippy -p rind-tests "${packages[@]}" --locked --target "$target" --all-targets -- --deny warnings

# Optimised, as the armv7 run is, but keeping the checks a debug build has.
export CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
SLOW_TESTS=1 cargo nextest run -p rind-tests "${packages[@]}" --locked --release --target "$target"
# nextest runs no doc tests; this bounds theirs (.config/nextest.toml).
timeout 5m cargo test --doc "${packages[@]}" --locked --release --target "$target"

# 64-bit targets run Graviola's 64-bit-limb Poly1305; `rind_limb="32"` selects the 26-bit
# one the ESP32-S3 runs, so its AEADs meet Wycheproof's edge-case Poly1305
# vectors and aws-lc-rs here too.
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS --cfg rind_limb=\"32\""
cargo nextest run -p rind-tests --locked --release --target "$target" --test it --test crosschecks_symmetric -E 'test(/poly1305/)'
