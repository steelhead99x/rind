#!/usr/bin/env bash
# Check the tool versions CI installs by hand, which no updater moves:
# taiki-e/install-action's `tool: NAME@VERSION`, python.yml's MATURIN_VERSION,
# dart-libraries.yml's CARGO_ZIGBUILD_VERSION, each `pip install NAME==VERSION`,
# each `cargo install NAME --version VERSION`, build.yml's `cross` revision, and
# each `container: IMAGE:TAG@sha256:DIGEST`.
#
# Without an argument it fails when one tool is pinned to two versions, or when
# the `just` pin differs from the just in the nixpkgs flake.lock locks, which
# the dev shell uses. (Self-hosted runners take just from their own NixOS
# configuration, outside this repository.) It reads nixpkgs from the
# store when the dev shell has fetched it, and from GitHub otherwise.
#
# --latest also prints each pin beside its newest release on crates.io, PyPI,
# or GitHub, or an official Docker image tag's current digest as
# docker-library/repo-info records it, and fails when one is behind. Releases arrive any day, so the
# dependency audit runs it, not CI; take a release once it is 7 days old, the
# cooldown .github/dependabot.yml and sh/cooldown.sh keep.
#
# Usage: sh/tool-pins.sh [--latest]
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

latest=
case "${1:-}" in
    '') ;;
    --latest) latest=1 ;;
    *)
        echo "usage: sh/tool-pins.sh [--latest]" >&2
        exit 2
        ;;
esac

# Each pin as "registry name version where", one per line.
pins() {
    local file line text
    while IFS=: read -r file line text; do
        [[ "$text" =~ tool:[[:space:]]*[\"\']?([A-Za-z0-9_-]+)@([0-9][^[:space:]\"\']*) ]] &&
            echo "crates ${BASH_REMATCH[1]} ${BASH_REMATCH[2]} $file:$line"
        [[ "$text" =~ MATURIN_VERSION:[[:space:]]*[\"\']?([^[:space:]\"\']+) ]] &&
            echo "pypi maturin ${BASH_REMATCH[1]} $file:$line"
        [[ "$text" =~ CARGO_ZIGBUILD_VERSION:[[:space:]]*[\"\']?([^[:space:]\"\']+) ]] &&
            echo "pypi cargo-zigbuild ${BASH_REMATCH[1]} $file:$line"
        if [[ "$text" =~ pip\ install\  ]]; then
            local req words
            read -ra words <<<"$text"
            for req in "${words[@]}"; do
                [[ "$req" =~ ^([A-Za-z0-9_.-]+)==([0-9][^[:space:]\"\']*)$ ]] &&
                    echo "pypi ${BASH_REMATCH[1]} ${BASH_REMATCH[2]} $file:$line"
            done
        fi
        [[ "$text" =~ cargo\ install\ ([A-Za-z0-9][A-Za-z0-9_-]*)\ .*--version\ ([0-9][^[:space:]]*) ]] &&
            echo "crates ${BASH_REMATCH[1]} ${BASH_REMATCH[2]} $file:$line"
        # Official images only, the ones docker-library/repo-info records.
        [[ "$text" =~ container:[[:space:]]*([^[:space:]@/]+:[^[:space:]@]+)@(sha256:[0-9a-f]{64}) ]] &&
            echo "docker ${BASH_REMATCH[1]} ${BASH_REMATCH[2]} $file:$line"
        [[ "$text" =~ cargo\ install\ cross\ .*--git\ https://github\.com/([^[:space:]]+)\ --rev\ ([0-9a-f]{40}) ]] &&
            echo "github ${BASH_REMATCH[1]} ${BASH_REMATCH[2]} $file:$line"
    done < <(grep -rnE 'tool:|MATURIN_VERSION:|CARGO_ZIGBUILD_VERSION:|pip install |cargo install |container:' \
        .github/workflows .github/actions)
    return 0
}

all=$(pins | sort -u)
if [[ -z "$all" ]]; then
    echo "sh/tool-pins.sh: found no tool pins under .github" >&2
    exit 2
fi

status=0

# One version per tool.
while read -r registry name; do
    versions=$(awk -v r="$registry" -v n="$name" '$1 == r && $2 == n { print $3 }' <<<"$all" | sort -u)
    if (($(wc -l <<<"$versions") > 1)); then
        echo "error: $name is pinned to more than one version:" >&2
        awk -v r="$registry" -v n="$name" '$1 == r && $2 == n { print "  " $3 " at " $4 }' <<<"$all" >&2
        status=1
    fi
done < <(awk '{ print $1, $2 }' <<<"$all" | sort -u)

# just against nixpkgs': follow the root's `nixpkgs` input through `follows`
# to the node flake.lock locks it to.
just_pin=$(awk '$1 == "crates" && $2 == "just" { print $3; exit }' <<<"$all")
if [[ -z "$just_pin" ]]; then
    echo "error: no just pin found; .github/actions/just/action.yml installs it with \`tool: just@VERSION\`" >&2
    status=1
else
    locked=$(jq -c '.nodes as $nodes
        | def node($path): reduce $path[] as $input ("root";
              $nodes[.].inputs[$input] | if type == "array" then node(.) else . end);
          $nodes[node(["nixpkgs"])].locked' flake.lock)
    # The version is the same on every system; a fixed one keeps the evaluation pure.
    nixpkgs_just=$(nix eval --raw --expr "
        (import (builtins.fetchTree (builtins.fromJSON ''$locked'')) {
          system = \"x86_64-linux\";
          config = { };
          overlays = [ ];
        }).just.version")
    if [[ "$just_pin" != "$nixpkgs_just" ]]; then
        echo "error: .github/actions/just/action.yml pins just@$just_pin, but flake.lock's nixpkgs has just $nixpkgs_just; set the pin to $nixpkgs_just" >&2
        status=1
    fi
fi

if [[ -n "$latest" ]]; then
    while read -r registry name version where; do
        case "$registry" in
            crates)
                # The sparse index's layout: https://doc.rust-lang.org/cargo/reference/registry-index.html#index-files
                lower=${name,,}
                case ${#lower} in
                    1 | 2) path=${#lower}/$lower ;;
                    3) path=3/${lower:0:1}/$lower ;;
                    *) path=${lower:0:2}/${lower:2:2}/$lower ;;
                esac
                newest=$(curl -fsS "https://index.crates.io/$path" | jq -nr '
                    [inputs | select((.yanked | not) and (.vers | test("-") | not))]
                    | max_by(.vers | split(".") | map(tonumber))
                    | "\(.vers) \(.pubtime // "unknown")"')
                ;;
            pypi)
                newest=$(curl -fsS "https://pypi.org/pypi/$name/json" | jq -r '
                    .info.version as $v | "\($v) \(.releases[$v][0].upload_time // "unknown")"')
                ;;
            github)
                newest="$(git ls-remote "https://github.com/$name" HEAD | cut -f1) unreleased"
                ;;
            docker)
                # The first digest under the tag's heading is its multi-platform index.
                image=${name%%:*}
                info=$(curl -fsS "https://raw.githubusercontent.com/docker-library/repo-info/master/repos/$image/remote/${name#*:}.md")
                digest=$(grep -m1 -oE "$image@sha256:[0-9a-f]{64}" <<<"$info")
                newest="${digest#*@} undated"
                ;;
        esac
        read -r newest_version published <<<"$newest"
        if [[ "$version" == "$newest_version" ]]; then
            echo "$name $version is current ($where)"
        else
            if [[ "$published" == unreleased ]]; then
                echo "$name $version is behind the default branch's $newest_version, which no release names ($where)"
            elif [[ "$published" == undated ]]; then
                echo "$name $version is behind the tag's current $newest_version ($where)"
            else
                echo "$name $version is behind $newest_version, published $published ($where)"
            fi
            status=1
        fi
    done < <(awk '!seen[$1 " " $2 " " $3]++' <<<"$all")
fi

if ((status == 0)); then
    echo "tool pins agree"
fi
exit "$status"
