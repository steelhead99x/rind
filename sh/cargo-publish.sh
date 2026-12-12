#!/usr/bin/env bash
# Stage each successful publish for attestation in the same job. See UPSTREAM.md,
# "release-plz does not report the uploaded crate digest".
set -euo pipefail

if [[ "${1:-}" != publish ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
for arg in "$@"; do
    if [[ "$arg" == --dry-run ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
done

# release-plz selects one package and its manifest. Reject other publish
# targets before invoking Cargo, since their checksums are not on crates.io.
args=("$@")
shift
manifest=''
name=''
registry=(--registry crates-io)
features=()
while (($#)); do
    case "$1" in
        --manifest-path) manifest=${2:?missing manifest path}; shift ;;
        --package) name=${2:?missing package name}; shift ;;
        --features) features+=("$1" "${2:?missing feature list}"); shift ;;
        --all-features | --no-default-features | --features=*) features+=("$1") ;;
        --registry)
            [[ "${2:-}" == crates-io ]] || { echo 'error: expected crates.io' >&2; exit 2; }
            registry=()
            shift
            ;;
        --index | --index=* | --registry=* | --workspace | --all | --allow-dirty)
            echo "error: unsupported cargo publish argument $1" >&2
            exit 2
            ;;
    esac
    shift
done
: "${manifest:?expected release-plz to select a manifest}" "${name:?expected release-plz to select a package}"
version=$("$CARGO_PUBLISH_BIN" metadata --format-version 1 --no-deps --locked --manifest-path "$manifest" |
    jq -er --arg name "$name" '
        [.packages[] | select(.name == $name and (.publish == null or .publish == ["crates-io"]))] |
        if length == 1 then .[0].version else empty end')
commit=$(git rev-parse --verify HEAD)

package="$name-$version"
mkdir -p "$CRATE_SUBJECTS"
marker=$(mktemp "$CRATE_SUBJECTS/.missing.XXXXXX")
printf 'Pending crate attestation for %s@%s\n' "$name" "$version" >"$marker"
packing=$(mktemp -d "$CRATE_SUBJECTS/.package.XXXXXX")
trap 'rm -rf -- "$packing"' EXIT

# Use cargo package's public output directory. cargo publish uses the same
# packaging code for this single package but exposes no supported file path.
# Keep the diagnostics out of Cargo's output: release-plz checks it for
# errors even when the command succeeded. Without the digest the crate could
# never get build provenance, so stop before uploading it.
if ! CARGO_TARGET_DIR="$packing" "$CARGO_PUBLISH_BIN" package --no-verify \
    --registry crates-io --manifest-path "$manifest" --package "$name" "${features[@]}" \
    >>"$marker" 2>&1 ||
    ! sha=$(sha256sum <"$packing/package/$package.crate" 2>>"$marker"); then
    cat -- "$marker" >&2
    printf 'error: could not hash the package for %s@%s, so it was not published\n' "$name" "$version" >&2
    rm -f -- "$marker"
    exit 1
fi
digest=${sha%% *}

status=0
"$CARGO_PUBLISH_BIN" "${args[@]}" "${registry[@]}" || status=$?
if ((status != 0)); then
    rm -f -- "$marker" || true
    exit "$status"
fi
if "$(dirname "$0")/crate-subject.sh" "$name@$version" "$CRATE_SUBJECTS" "$commit" "$digest" \
    >>"$marker" 2>&1; then
    if ! rm -- "$marker" 2>/dev/null; then
        printf 'warning: could not clear the pending attestation for %s@%s\n' "$name" "$version" >&2
    fi
else
    printf 'warning: published %s@%s but could not prepare its attestation\n' "$name" "$version" >&2
    # The workflow reports the marker after attesting any other subjects.
    # Keeping Cargo's success lets release-plz finish this crate's tag.
fi
