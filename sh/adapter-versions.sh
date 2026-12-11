#!/usr/bin/env bash
# Verify each published rind-<consumer> adapter's version begins with the
# breaking part of the upstream version it adapts: major.minor below 1.0, major
# from 1.0 on. The upstream version is the adapter's requirement on the
# dependency named after it, or `package.metadata.rind.upstream` for an adapter
# that implements its upstream's API without depending on it, as rind-ring does.
# An unpublished adapter is checked too when it declares that upstream, as
# rind-openssl does for the OpenSSL 3 provider ABI its releases' libraries load
# into, since release-plz would otherwise bump it to 4.0.0 on a breaking change.
#
# Usage: sh/adapter-versions.sh [--list]
#
# --list prints the checked adapters' names instead, one per line.
set -euo pipefail

usage="usage: sh/adapter-versions.sh [--list]"
if [[ $# -gt 1 || ($# -eq 1 && "$1" != --list) ]]; then
    echo "$usage" >&2
    exit 2
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

adapters='.packages[]
| select((.name | startswith("rind-")) and (.publish == null or .metadata.rind.upstream != null))'
if [[ "${1:-}" == --list ]]; then
    cargo metadata --no-deps --format-version 1 | jq -r "$adapters | .name"
    exit
fi

# shellcheck disable=SC2016 # A jq program, not a shell expansion.
program='
# The semver-breaking part of a version or caret requirement, or null when it
# names no such part.
def breaking:
    (ltrimstr("^") | split(".")) as $v
    | if ($v | any(test("^[0-9]+$") | not)) then null
      elif $v[0] != "0" then $v[0]
      elif ($v | length) >= 2 then "\($v[0]).\($v[1])"
      else null end;
def norm: gsub("-"; "_");

'"$adapters"'
| (.name | ltrimstr("rind-") | norm) as $upstream
| ([.dependencies[] | select(.kind == null and ((.rename // .name) | norm) == $upstream) | .req]) as $reqs
| (.metadata.rind.upstream // null) as $declared
| (if $declared != null then $declared elif ($reqs | length) == 1 then $reqs[0] else null end) as $req
| if $req == null then
    "\(.name): needs one dependency named \($upstream), or package.metadata.rind.upstream"
  elif ($req | breaking) == null then
    "\(.name): upstream requirement \($req) is not a caret requirement naming major.minor, or major from 1.0 on"
  elif (.version | breaking) != ($req | breaking) then
    "\(.name) \(.version): version must begin with \($req | breaking), the breaking part of \($upstream) \($req)"
  else empty end
'

errors=$(cargo metadata --no-deps --format-version 1 | jq -r "$program")
if [[ -n "$errors" ]]; then
    echo "$errors" >&2
    exit 1
fi

# rind-rustls calls `Nonce::for_path` and the QUIC multipath `PacketKey`
# methods, which rustls 0.23.33 added. A lower caret compiles against an
# older rustls and fails. The requirement is the first number in the req.
rustls_req=$(cargo metadata --no-deps --format-version 1 | jq -r '
  .packages[]
  | select(.name == "rind-rustls")
  | .dependencies[]
  | select(.name == "rustls" and .kind == null)
  | .req
')
rustls_min=${rustls_req#^}
if [[ "$rustls_min" != 0.23.* ]]; then
    echo "rind-rustls: rustls requirement ${rustls_req} is not 0.23" >&2
    exit 1
fi
patch=${rustls_min#0.23.}
if [[ ! "$patch" =~ ^[0-9]+$ ]] || (( patch < 33 )); then
    echo "rind-rustls: rustls requirement ${rustls_req} is below 0.23.33 (Nonce::for_path)" >&2
    exit 1
fi
