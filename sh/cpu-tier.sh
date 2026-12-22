#!/usr/bin/env bash
# Print CPU feature denial tiers from sh/cpu-tier-table, the one file that
# defines them.
#
# Usage: sh/cpu-tier.sh list LIST
#        sh/cpu-tier.sh get LIST NAME
#
# `list` prints each tier of LIST in order, one per line, its assignments
# separated by spaces. A tier that denies nothing prints as `-`.
# `get` prints the assignments of LIST's tier NAME, or nothing when that tier
# denies nothing. Both fail on an unknown list or name.
set -euo pipefail

usage="usage: sh/cpu-tier.sh list LIST | get LIST NAME"
table=$(dirname "${BASH_SOURCE[0]}")/cpu-tier-table

rows() {
    awk -v list="$1" '$0 !~ /^#/ && NF && $1 == list { $1 = ""; $2 = ""; sub(/^  */, ""); print }' "$table"
}

case ${1:-} in
    list)
        [[ $# -eq 2 ]] || { echo "$usage" >&2; exit 2; }
        out=$(rows "$2")
        [[ -n $out ]] || { echo "cpu-tier.sh: no tier list $2" >&2; exit 1; }
        printf '%s\n' "$out"
        ;;
    get)
        [[ $# -eq 3 ]] || { echo "$usage" >&2; exit 2; }
        found=$(awk -v list="$2" -v name="$3" '
            $0 !~ /^#/ && NF && $1 == list && $2 == name {
                seen = 1
                $1 = ""; $2 = ""; sub(/^  */, "")
                print
            }
            END { if (!seen) exit 1 }' "$table") || {
            echo "cpu-tier.sh: no tier $3 in $2" >&2
            exit 1
        }
        [[ $found == - ]] || printf '%s\n' "$found"
        ;;
    *)
        echo "$usage" >&2
        exit 2
        ;;
esac
