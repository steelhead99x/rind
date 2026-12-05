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
    local path=$1 modules=$2 queue selected actual
    mkdir -p "$(dirname "$path")"
    touch "$path"
    for queue in '' 1; do
        selected=$(CHECK_QUEUE=$queue CHECK_MODULES='' bash sh/dispatch.sh ci HEAD --query 2>&1) || {
            printf '%s\n' "$selected" >&2
            exit 1
        }
        actual=$(sed -n 's/^modules=//p' <<<"$selected" | tr ' ' '\n' | grep -xE 'rs|wasm' || true)
        if [[ "$actual" != "$modules" ]]; then
            printf 'unexpected CI selection for %s with CHECK_QUEUE=%s:\n%s\n' "$path" "$queue" "$selected" >&2
            exit 1
        fi
    done
    rm "$path"
}

check_selection admin/spec-tests/src/main.rs rs
check_selection admin/spec-tests/Cargo.toml rs
check_selection admin/wasm-fixture/src/lib.rs $'rs\nwasm'
check_selection admin/wasm-fixture/Cargo.toml $'rs\nwasm'
check_selection CONTRIBUTING.md ''

# A stacked PR resolves its parent once for both module selection and semver.
git update-ref refs/remotes/origin/main HEAD
git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
    commit -qm 'Parent change' --allow-empty --no-gpg-sign
git update-ref refs/remotes/origin/parent HEAD
mkdir bin rind
touch rind/Cargo.toml
cat >bin/gh <<'EOF'
#!/usr/bin/env bash
printf 'parent\n'
EOF
cat >bin/timeout <<'EOF'
#!/usr/bin/env bash
shift
exec "$@"
EOF
cat >sh/semver.sh <<'EOF'
#!/usr/bin/env bash
[[ $# == 1 && $1 == "$EXPECTED_SEMVER_BASE" ]] || {
    printf 'expected semver base %s, got <%s>\n' "$EXPECTED_SEMVER_BASE" "${*}" >&2
    exit 1
}
EOF
cat >bin/unused-semver-tool <<'EOF'
#!/usr/bin/env bash
exit 1
EOF
for tool in cargo cargo-semver-checks jq; do
    ln -s unused-semver-tool "bin/$tool"
done
chmod +x bin/gh bin/timeout bin/unused-semver-tool sh/semver.sh
EXPECTED_SEMVER_BASE=$(git rev-parse origin/parent)
export EXPECTED_SEMVER_BASE
env -u GITHUB_ACTIONS -u GITHUB_STEP_SUMMARY \
    PATH="$PWD/bin:$PATH" ALLOW_HOST_TOOLCHAIN=1 \
    CHECK_MODULES=semver CI_STRICT=1 bash sh/dispatch.sh ci
