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

# The bench and fuzz crates compare against other libraries, not backends.
packages=(-p rind -p rind-rustls -p rind-jsonwebtoken -p rind-object-store -p rind-rcgen -p rind-rand-core -p rind-ring -p rind-digest -p rind-aead -p rind-kem -p rind-signature -p rind-dimpl -p rind-openmls)

# The explicit target keeps these builds apart from the host's, whose flags
# differ.
target=x86_64-unknown-linux-gnu
# `rind_no_sse2` keeps AES on the integer words the architectures without SSE2
# ship; the x86_64 backend's tests and `just qemu i686` run its SSE2 words.
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS='--cfg rind_portable --cfg rind_no_sse2 --cfg curve25519_dalek_backend="serial"'
cargo clippy "${packages[@]}" --locked --target "$target" --all-targets -- --deny warnings

# Optimised, as the armv7 run is, but keeping the checks a debug build has.
export CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
SLOW_TESTS=1 cargo nextest run "${packages[@]}" --locked --release --target "$target"
# nextest runs no doc tests; this bounds theirs (.config/nextest.toml).
timeout 5m cargo test --doc "${packages[@]}" --locked --release --target "$target"
# The ECDSA verification that `no-cas-ecdsa-cache` caches on
# `thumbv6m-none-eabi` and `riscv32imc-unknown-none-elf`, which CI only lints:
# their cfg forced here, on the 32-bit limbs those targets run, so its verify
# path runs Wycheproof, the curves' tests, and the ECDSA cross-checks against
# aws-lc-rs and each curve's independent implementation. Its own target
# directory, as below. It keeps `rind_portable`, which also turns off P-384's
# vg routine: without it, every P-384 verification would take vg and leave the
# cached table unexercised.
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-target}/rind-no-cas-cache" \
    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS --cfg rind_no_cas_cache --cfg rind_limb=\"32\"" \
    sh -c 'cargo test -p rind --lib --locked --release --target "$1" -- p256 p384 p521 ecdsa verification_table &&
        cargo test -p rind --test wycheproof --locked --release --target "$1" -- ecdsa &&
        cargo test -p rind --test crosschecks_curves --locked --release --target "$1" -- ecdsa ec_oracle' sh "$target"
# wasm runs on 32-bit limbs and generates only RSA-2048 keys, so every size's
# key generation is wipe-checked here on those limbs, with the checks above.
# Its own target directory keeps this cfg from rebuilding the tree above, at
# the price of one cold build of the test's dependencies, about three minutes:
# CI keeps no cargo cache for this job, so every run pays it.
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-target}/rind-limb32" \
    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS --cfg rind_limb=\"32\"" \
    SLOW_TESTS=1 cargo nextest run -p rind --test heap_scratch --locked --release --target "$target" -E 'test(=rsa_generate)'

# 64-bit targets run Graviola's 64-bit-limb Poly1305; `rind_limb="32"` selects the 26-bit
# one the ESP32-S3 runs, so its AEADs meet Wycheproof's edge-case Poly1305
# vectors and aws-lc-rs here too.
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS --cfg rind_limb=\"32\""
cargo nextest run -p rind --locked --release --target "$target" --test it --test crosschecks_symmetric -E 'test(/poly1305/)'
