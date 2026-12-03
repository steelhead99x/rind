#!/usr/bin/env bash
# Exercise the diff selector without touching the caller's checkout.
set -euo pipefail

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir "$fixture/sh" "$fixture/site"
cp sh/{dispatch,changed}.sh "$fixture/sh/"
cp site/inputs.txt "$fixture/site/"
cd "$fixture"
while IFS= read -r variable; do
    unset "$variable"
done < <(git rev-parse --local-env-vars)
git init -q --template=
git add sh site
git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
    commit -qm 'Selector fixture' --no-gpg-sign

check_selection() {
    local path=$1 rust=$2 modules=$3 queue selected actual
    mkdir -p "$(dirname "$path")"
    touch "$path"
    for queue in '' 1; do
        selected=$(CHECK_QUEUE=$queue CHECK_MODULES='' bash sh/dispatch.sh ci HEAD --query 2>&1) || {
            printf '%s\n' "$selected" >&2
            exit 1
        }
        actual=$(sed -n 's/^modules=//p' <<<"$selected" | tr ' ' '\n' | grep -xE 'rs|wasm' || true)
        if ! grep -qxF "rust=$rust" <<<"$selected" || [[ "$actual" != "$modules" ]]; then
            printf 'unexpected CI selection for %s with CHECK_QUEUE=%s:\n%s\n' "$path" "$queue" "$selected" >&2
            exit 1
        fi
    done
    rm "$path"
}

check_selection admin/spec-tests/src/main.rs true rs
check_selection admin/spec-tests/Cargo.toml true rs
check_selection admin/wasm-fixture/src/lib.rs true $'rs\nwasm'
check_selection admin/wasm-fixture/Cargo.toml true $'rs\nwasm'
check_selection CONTRIBUTING.md false ''
