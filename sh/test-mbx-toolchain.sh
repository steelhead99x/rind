#!/usr/bin/env bash
# Check that a crate mbx cached in the default dev shell never loads beside a
# proc macro it cached in the ctgrind shell, whose toolchain has no rust-src
# and so gives the macro another crate hash. See UPSTREAM.md, "mbx shares proc
# macros between toolchains with and without rust-src".
#
# Run it in the default dev shell. It keeps its own mbx store, reads no
# remote cache, and builds a two-crate workspace with no dependencies.
set -euo pipefail

# The shim on `setup --status`'s first line is what sends Cargo through mbx.
shim=$(mbx setup --status 2>/dev/null | sed -n '1s/.*: //p' || true)
if [[ $(uname -s) != Linux || -z $shim || $(command -v cargo) != "$shim" ]]; then
    echo "test-mbx-toolchain: needs Linux, for the ctgrind shell, and mbx's Cargo shim; skipped" >&2
    exit 0
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/ws/macros/src" "$tmp/ws/user/src"
cat >"$tmp/ws/Cargo.toml" <<'EOF'
[workspace]
members = ["macros", "user"]
resolver = "3"
EOF
cat >"$tmp/ws/macros/Cargo.toml" <<'EOF'
[package]
name = "macros"
edition = "2024"
[lib]
proc-macro = true
EOF
cat >"$tmp/ws/user/Cargo.toml" <<'EOF'
[package]
name = "user"
edition = "2024"
[dependencies]
macros = { path = "../macros" }
EOF
# rustc hashes a message formatted through `unreachable!` differently when it
# can read the standard library's source for that macro.
cat >"$tmp/ws/macros/src/lib.rs" <<'EOF'
#[proc_macro]
pub fn answer(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    match input.to_string().as_str() {
        "" => "42".parse().unwrap(),
        other => unreachable!("takes no input: {other}"),
    }
}
EOF
echo 'pub use macros::answer; pub const ANSWER: u8 = macros::answer!();' >"$tmp/ws/user/src/lib.rs"
# Another crate has to load `user`, and through it the macro.
mkdir "$tmp/ws/user/tests"
echo '#[test] fn answer() { assert_eq!(user::ANSWER, user::answer!()); }' >"$tmp/ws/user/tests/it.rs"

# build SHELL STORE TARGET ARGS...: build the workspace through mbx.
build() {
    local shell=$1 store=$2 target=$3
    shift 3
    local enter=()
    [[ $shell == default ]] || enter=(sh/subshell.sh "$shell" --)
    env -u RUSTC_WRAPPER -u RUSTC_WORKSPACE_WRAPPER -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS \
        MBX_CACHE_DIR="$tmp/$store" MBX_REMOTE_MODE=write-only MBX_REMOTE_TRUST_WRITES=false MBX_LEARNED_INCREMENTAL=false \
        CARGO_TARGET_DIR="$tmp/$target" \
        "${enter[@]}" cargo build --offline --manifest-path "$tmp/ws/Cargo.toml" "$@"
}

# The macro's crate hash in TARGET, which only an unstable flag prints.
macro_hash() {
    RUSTC_BOOTSTRAP=1 rustc -Z ls=root "$tmp/$1"/debug/deps/libmacros-*.so | sed -n 's/^hash \([0-9a-f]*\).*/\1/p'
}

build default with-src with-src-target --tests & with=$!
build ctgrind without-src without-src-target -p macros & without=$!
wait "$with"
wait "$without"
with=$(macro_hash with-src-target)
without=$(macro_hash without-src-target)
if [[ -z $with || -z $without || $with == "$without" ]]; then
    echo "test-mbx-toolchain: the shells' macro hashes, '$with' and '$without', should differ" >&2
    exit 1
fi

# Rebuild the macro's entry from the ctgrind shell in the store holding the
# default shell's `user`, as after an eviction. Results are files named by key.
cp -rn "$tmp/without-src/actions/cas" "$tmp/with-src/actions/"
cp -rf "$tmp/without-src/actions/action-results" "$tmp/with-src/actions/"
# An edited test misses, so rustc runs and loads what mbx restored.
echo '// edited' >>"$tmp/ws/user/tests/it.rs"
if ! build ctgrind with-src restored --tests; then
    echo "test-mbx-toolchain: mbx restored a crate beside a proc macro it was not built against" >&2
    exit 1
fi
