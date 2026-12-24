#!/usr/bin/env bash
set -euo pipefail

# Each hand model quotes the Rust it models. Fail if that Rust has changed, so
# the model is reviewed with every change to it: print the first item each line
# starts, from that line to the closing one at its indentation, or to the `;`
# that ends an item whose first line ends with `=` or `;`, or that line alone if
# it ends with `{}`, then a blank line.
items() {
    local file=$1 start
    shift
    for start in "$@"; do
        awk -v s="$start" '
            !p && index($0, s) == 1 { p = 1; ind = substr($0, 1, match($0, /[^ ]/) - 1); eq = /=$/; one = /(;|{})$/ }
            p { print }
            p && (one || index($0, ind "}") == 1 || (ind == "" && /^[^ }].*;$/) || (eq && /;$/)) { print ""; exit }
            END { if (!p) { print FILENAME ": missing Rust item: " s >"/dev/stderr"; exit 1 } }' "$file" || return 1
    done
}

# shellcheck disable=SC2154 # admin/prove and admin/check-quote-test set modules and out.
check_quote() {
    [[ ${#modules[@]} -eq 0 || -n ${quote_scoped:-} ]] || return 0
    local path=$1 model=${1#*/}
    mkdir -p "$(dirname "$out/$model.rs")"
    shift
    "$@" | admin/proof-quotes rust "proofs/Rind/$path.lean" "$out/$model.rs"
}
