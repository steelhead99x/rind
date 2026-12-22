#!/usr/bin/env bash
# The workspace crates whose `[package.metadata.rind] role` is one of ROLEs,
# by default `core` and `adapter`: rind and its adapters, the crates published
# to crates.io, which the backend-specific runs (sh/portable.sh, sh/armv7.sh,
# sh/qemu.sh, admin/coverage, build.yml) test. `--except NAME` leaves one out.
#
# Usage: sh/crates.sh [--names] [--except NAME]... [--with CAPABILITY]... [ROLE...] [-- COMMAND [ARG...]]
#
# With a COMMAND, it runs COMMAND ARG... followed by `-p NAME` for each crate.
# Without one, it prints those `-p NAME` arguments on one line, which a script
# keeps the failure of by assigning first:
#   list=$(sh/crates.sh); read -ra packages <<<"$list"
# `--names` prints the bare crate names instead, one per line.
#
# `--with CAPABILITY` keeps only the crates whose manifest sets that
# capability: `nostd = true`, `wasm = true`, or `prebuilt = true` under
# `[package.metadata.rind]`, or `adapter-api` for an adapter that declares
# `[package.metadata.rind.api]`. Several `--with` options keep the crates that
# have every one of them. Capabilities combine with roles, so
# `sh/crates.sh --with nostd adapter` is the adapters built without `std`.
#
# The roles are `core` (rind), `adapter` (a published crate that implements
# another crate's API on rind), and `internal` (unpublished tools, tests, and
# benchmarks). It fails if a member has an invalid role or if its role
# disagrees with whether its manifest publishes it, so a new crate cannot drop
# out of these lists. Each exclusion must name a workspace member. A
# capability set to anything but `true` fails too, so a typo cannot silently
# drop a crate from a capability's list.
set -euo pipefail

except=()
roles=()
caps=()
names=false
while [[ $# -gt 0 ]]; do
    case $1 in
        --except)
            [[ $# -ge 2 ]] || { printf 'crates.sh: --except needs a crate name\n' >&2; exit 1; }
            except+=("$2")
            shift 2
            ;;
        --with)
            [[ $# -ge 2 ]] || { printf 'crates.sh: --with needs a capability\n' >&2; exit 1; }
            case $2 in
                nostd|wasm|prebuilt|adapter-api) caps+=("$2") ;;
                *)
                    printf 'crates.sh: unknown capability: %s\n' "$2" >&2
                    exit 1
                    ;;
            esac
            shift 2
            ;;
        --names)
            names=true
            shift
            ;;
        --)
            shift
            break
            ;;
        core|adapter|internal)
            roles+=("$1")
            shift
            ;;
        *)
            printf 'crates.sh: unknown role: %s\n' "$1" >&2
            exit 1
            ;;
    esac
done
[[ ${#roles[@]} -gt 0 ]] || roles=(core adapter)

root=$(dirname "${BASH_SOURCE[0]}")/..
# Bash 3.2 with nounset needs the guarded expansion below when no --except was given.
list=$(cargo metadata --format-version 1 --no-deps --locked --manifest-path "$root/Cargo.toml" | jq -ber \
    --arg roles "${roles[*]}" --arg caps "${caps[*]-}" --arg names "$names" --args -- '
    .packages as $packages
    | ($packages | map(select(.metadata.rind.role == null) | .name)) as $missing
    | if $missing != [] then
        error("no [package.metadata.rind] role in: \($missing | join(", "))")
      else . end
    | ($packages
        | map(select(.metadata.rind.role as $role
            | if .publish == null or .publish == ["crates-io"] then $role != "core" and $role != "adapter"
            else $role != "internal" end)
          | .name)) as $odd
    | if $odd != [] then
        error("invalid role (published crates require core or adapter, unpublished crates require internal): \($odd | join(", "))")
      else . end
    | ($roles | split(" ")) as $roles
    | $ARGS.positional as $except
    | ($except - [$packages[].name]) as $unknown
    | if $unknown != [] then
        error("unknown crate in --except: \($unknown | join(", "))")
      else . end
    | ($caps | split(" ") | map(select(. != ""))) as $caps
    # Each boolean capability a manifest sets must be `true`.
    | ([$packages[] | . as $p | ["nostd", "wasm", "prebuilt"][]
        | select(($p.metadata.rind // {})[.] != null and $p.metadata.rind[.] != true)
        | "\($p.name) (\(.))"] | unique) as $badcaps
    | if $badcaps != [] then
        error("capability set to something other than true: \($badcaps | join(", "))")
      else . end
    | [$packages[]
        | select(.metadata.rind.role as $role | $roles | index($role) != null)
        | select(.name as $name | $except | index($name) == null)
        | select(. as $pkg | all($caps[]; . as $cap | ($pkg.metadata.rind // {}) as $m
            | if $cap == "adapter-api" then $m.api != null else $m[$cap] == true end))
        | .name]
    | if . == [] then
        error("no crate has role " + ($roles | join(" or ")) + (if $caps == [] then "" else " with " + ($caps | join(" and ")) end))
      else . end
    | sort | if $names == "true" then join("\n") else (map("-p " + .) | join(" ")) end' ${except[@]+"${except[@]}"})

if [[ $# -eq 0 ]]; then
    echo "$list"
elif [[ $names == true ]]; then
    packages=()
    while IFS= read -r name; do packages+=("$name"); done <<<"$list"
    exec "$@" "${packages[@]}"
else
    read -ra packages <<<"$list"
    exec "$@" "${packages[@]}"
fi
