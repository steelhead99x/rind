#!/usr/bin/env bash
# shellcheck disable=SC2154 # admin/prove and admin/translation-cache-test set translations, store, store_token, and store_curl.
# The translation cache `admin/prove` keeps in `translations` and shares
# through the artifact cache `store` names; `admin/translation-cache-test`
# checks it with a stand-in translator.

# Runs the command after `$1`, a key, and `$2`, the directory it writes,
# which this empties first, or takes what an earlier run under that key wrote
# there from the cache. Each step's status is checked by hand, since a
# caller's `||` turns off `set -e` in here.
#
# Each lookup holds `$translations/<key>.lock`, so of the runs on this host
# that miss one key at once, one translates and the rest wait, then unpack
# its entry; other keys run alongside. The command runs without the lock's
# descriptor, so a translator that outlives a killed run cannot hold it.
# Opening the lock truncates it, which renews its mtime against the 14-day
# sweep; a sweep that unlinks one as a run opens it costs only a duplicate
# translation, since publication is a rename.
cached() {
    local lock status=0
    exec {lock}>"$translations/$1.lock" || return
    if ! flock "$lock"; then
        exec {lock}>&-
        return 1
    fi
    cached_locked "$@" || status=$?
    exec {lock}>&-
    return "$status"
}

# `cached` once it holds the key's lock.
cached_locked() {
    local key=$1 dest=$2 entry object tmp archive code
    shift 2
    entry=$translations/$key.tar.gz
    object=$store/rind/translations/$key.tar.gz
    tmp=$entry.$$
    rm -rf "$dest" && mkdir -p "$dest" || return
    archive=
    if [[ -f $entry ]]; then
        archive=$entry
    elif [[ -n $store ]]; then
        # The store refuses objects over 1 GiB, so a longer body is not one.
        code=$(curl "${store_curl[@]}" -sS --max-filesize 1G -o "$tmp" -w '%{http_code}' "$object") || code=
        case $code in
        200) archive=$tmp ;;
        404) rm -f "$tmp" || return ;;
        *)
            rm -f "$tmp"
            echo "admin/prove: cannot read $object${code:+, HTTP $code}" >&2
            return 1
            ;;
        esac
    fi
    if [[ -n $archive ]]; then
        if tar -xzf "$archive" -C "$dest"; then
            if [[ $archive == "$tmp" ]]; then
                mv "$tmp" "$entry" || { rm -f "$tmp"; return 1; }
            else
                touch "$entry"
            fi
            return
        fi
        echo "admin/prove: rebuilding translation $key after a failed unpack" >&2
        rm -f "$archive" && rm -rf "$dest" && mkdir -p "$dest" || return
    fi
    "$@" {lock}>&- || return
    if ! tar -czf "$tmp" -C "$dest" . || ! mv "$tmp" "$entry"; then
        rm -f "$tmp"
        return 1
    fi
    if [[ -n $store_token ]]; then
        # A file, not a pipe, since the store wants a Content-Length; the
        # header through a file descriptor keeps the token out of `ps`.
        # A 3xx passes `curl -f` without storing anything, so only a 2xx does.
        code=$(curl "${store_curl[@]}" -sS -o /dev/null -w '%{http_code}' -T "$entry" \
            -H @<(printf 'Authorization: Bearer %s\n' "$store_token") "$object") || code=
        if [[ $code != 2?? ]]; then
            echo "admin/prove: cannot write $object${code:+, HTTP $code}" >&2
            return 1
        fi
    fi
}

