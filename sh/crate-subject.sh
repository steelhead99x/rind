#!/usr/bin/env bash
# Stage the named archive only after checking the crates.io index checksum.
set -euo pipefail

usage='usage: sh/crate-subject.sh CRATE@VERSION DIRECTORY [SOURCE_COMMIT PUBLISHER_DIGEST]'
selection=${1:?$usage}
directory=${2:?$usage}
commit=${3:-}
publisher=${4:-}
name=${selection%%@*}
version=${selection#*@}
if [[ ( $# != 2 && $# != 4 ) || "$selection" != *@* ||
    ! "$name" =~ ^[a-zA-Z0-9][a-zA-Z0-9_-]*$ ||
    ! "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?(\+[0-9A-Za-z.-]+)?$ ||
    ( $# == 4 && ( ! "$commit" =~ ^[0-9a-f]{40}$ || ! "$publisher" =~ ^[0-9a-f]{64}$ ) ) ]]; then
    echo "$usage" >&2
    exit 2
fi

index=${name,,}
case ${#index} in
    1 | 2) index="${#index}/$index" ;;
    3) index="3/${index:0:1}/$index" ;;
    *) index="${index:0:2}/${index:2:2}/$index" ;;
esac
package="$name-$version"
mkdir -p "$directory"
pending=$(mktemp "$directory/.download.XXXXXX")
trap 'rm -f -- "$pending"' EXIT
# Cargo stops waiting for the index after publish.timeout yet still exits 0,
# so poll it for a bounded time before reporting a missing checksum. Every
# request is bounded, so a stalled registry fails this crate loudly rather
# than holding release-plz until the job times out.
attempts=${CRATE_INDEX_ATTEMPTS:-30}
delay=${CRATE_INDEX_DELAY:-10}
expected=''
for ((attempt = 1; attempt <= attempts; attempt++)); do
    if expected=$(curl --disable --proto '=https' --fail --silent --show-error --max-time 30 \
            --header 'Cache-Control: no-cache' "https://index.crates.io/$index" |
        jq -ers --arg name "$name" --arg version "$version" '
            map(select(.name == $name and .vers == $version)) |
            if length == 1 then .[0].cksum | select(test("^[0-9a-f]{64}$")) else empty end'); then
        break
    fi
    expected=''
    if ((attempt < attempts)); then sleep "$delay"; fi
done
if [[ -z "$expected" ]]; then
    echo "error: crates.io index has no usable checksum for $selection" >&2
    exit 1
fi
if [[ -n "$publisher" && "$expected" != "$publisher" ]]; then
    echo "error: crates.io checksum for $selection differs from the publisher's archive" >&2
    exit 1
fi

# The publisher's digest lives only in this runner, so ride out a transient
# CDN error rather than lose it, within minutes, since release-plz waits.
curl --disable --proto '=https' --fail --silent --show-error --max-time 60 \
    --retry 3 --retry-all-errors --output "$pending" "https://static.crates.io/crates/$name/$package.crate"
actual=$(sha256sum <"$pending")
if [[ "${actual%% *}" != "$expected" ]]; then
    echo "error: crates.io archive for $selection does not match its index checksum" >&2
    exit 1
fi
if ! tar -xzOf "$pending" "$package/.cargo_vcs_info.json" |
    jq -es --arg commit "$commit" '
        length == 1 and (.[0].git |
            (.sha1 | test("^[0-9a-f]{40}$")) and
            ($commit == "" or .sha1 == $commit) and
            ((has("dirty") | not) or .dirty == false))' >/dev/null; then
    echo "error: crates.io archive for $selection has missing, dirty, or mismatched VCS metadata" >&2
    exit 1
fi
mv -- "$pending" "$directory/$package.crate"
printf '%s\n' "$expected"
