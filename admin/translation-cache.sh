#!/usr/bin/env bash
# shellcheck disable=SC2154 # admin/prove and admin/translation-cache-test set out, translations, store, store_token, and store_curl.
# The translation cache `admin/prove` keeps in `translations` and shares
# through the artifact cache `store` names; `admin/translation-cache-test`
# checks it with a stand-in translator.

# Reads the artifact cache's URL and token into `store` and `store_token`, on
# every run, so a host's change takes effect without a restart. A run whose
# environment names the store reads it without a token, and keeps what it reads
# apart from this host's own translations, so a run that names none, such as
# the weekly full check on the same runner, still translates from source.
# A `--changed` run may call this twice.
artifact_cache() {
    local dir=${XDG_CONFIG_HOME:-$HOME/.config}/artifact-cache from=ARTIFACT_CACHE_URL
    if [[ -n ${ARTIFACT_CACHE_URL:-} ]]; then
        store=$ARTIFACT_CACHE_URL
        translations=${translations%-read-only}-read-only
        mkdir -p "$translations"
        find "$translations" -type f -mtime +14 -delete
    elif [[ -e $dir/url ]]; then
        from=$dir/url
        store=$(<"$from")
    else
        from=
    fi
    if [[ -z $from ]]; then
        echo "admin/prove: no ARTIFACT_CACHE_URL or $dir/url, so translations stay on this host" >&2
        return
    fi
    store=${store%/}
    # Plain HTTP only to this host, as through a forwarder, since an upload
    # carries the token and a download is unauthenticated.
    if [[ $store != https://* && ! $store =~ ^http://(localhost|127(\.[0-9]+){3}|\[::1\])(:[0-9]+)?(/|$) ]]; then
        echo "admin/prove: $from holds neither an https URL nor an http one on this host" >&2
        exit 1
    fi
    # Nor through a proxy, which would carry it off this host.
    [[ $store == https://* ]] || store_curl=(--noproxy '*')
    if [[ $from != ARTIFACT_CACHE_URL && -z ${RIND_WINDOWS_SHELL:-} && -s $dir/token ]]; then
        store_token=$(<"$dir/token")
    fi
    [[ -n $store_token ]] || echo "admin/prove: reading translations from $store without writing to it" >&2
}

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

# `cached` once it holds the key's lock. curl retries what it holds transient,
# such as a 503, after a wait that doubles from one second, or the store's
# `Retry-After` if longer. An outage that outlasts the retries still fails the
# run.
cached_locked() {
    local key=$1 dest=$2 entry object tmp archive code
    local -a request=(curl "${store_curl[@]}" -sS --retry 5 --retry-max-time 60 -w '%{http_code}')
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
        code=$("${request[@]}" --max-filesize 1G -o "$tmp" "$object") || code=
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
        # The reply goes to a file because curl truncates its output before a
        # retry, which fails on /dev/null once a refusal has had a body.
        code=$("${request[@]}" -o "$tmp" -T "$entry" \
            -H @<(printf 'Authorization: Bearer %s\n' "$store_token") "$object") || code=
        rm -f "$tmp" || return
        if [[ $code != 2?? ]]; then
            echo "admin/prove: cannot write $object${code:+, HTTP $code}" >&2
            return 1
        fi
    fi
}

# `$out/aeneas-wrote` lists the directories this run's translations wrote. A
# stand-in for Rust that Aeneas leaves out needs no signature where a template
# in one of them declares its type (`declare_templates` in
# admin/lean_dependencies.py), so `.github/CODEOWNERS` gives this file an owner.
start_translations() {
    : >"$out/aeneas-wrote"
}

# Runs Aeneas, `$1`, on the `.llbc` file `$2` with the options after them,
# into `$3`, through the cache. The key is the `.llbc`, hashed as
# `rooted_hash` hashes it, since Charon writes the destination's path into
# it; Aeneas's version; and the options. Charon lists one of its maps in
# another order on macOS than on Linux, so the two share no entries. Charon
# itself runs every time: it
# costs little once its target directory is warm, and the key would otherwise
# have to name every file the crate's build reads.
#
# Each translation runs in one domain. Aeneas's default pool of OCaml domains
# writes the same Lean for some 15 times the CPU, so four at once contend: on
# a 64-core host all of them took 637 seconds, and 259 in one domain each.
# Alone, the pool is faster on a third of them, by at most 12 seconds.
# `dalek_translate`, which runs alone, keeps it.
aeneas_cached() {
    local aeneas=$1 llbc=$2 dest=$3 key
    shift 3
    set -- -sequential "$@"
    key=$({
        "$aeneas" -version
        printf '%q\n' "$@"
        rooted_hash "$llbc" | cut -d' ' -f1
    } | sha256sum | cut -d' ' -f1) || return
    cached "$key" "$dest" "$aeneas" "$@" -dest "$dest" "$llbc" || return
    printf '%s\n' "$dest" >>"$out/aeneas-wrote"
}

# Let mbx restore an evicted target before Charon overrides CARGO_TARGET_DIR.
# Only direct, toolchain-keyed build directories belong to this cache.
prepare_charon_target() {
    local key=$1 dir
    if [[ -L target && ! -e target ]]; then
        env -u CARGO_TARGET_DIR mbx check -q -p rind --lib
    fi
    mkdir -p target
    for dir in target/prove-*; do
        [[ -d $dir && ! -L $dir && $dir =~ ^target/prove-([0-9a-f]{16})(-portable|-mcu)?$ ]] || continue
        [[ ${BASH_REMATCH[1]} == "$key" ]] || rm -rf "$dir"
    done
}
