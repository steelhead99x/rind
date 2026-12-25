#!/usr/bin/env bash
# run.sh [--only aes|mlkem] REPO BASE CPU OUT: see README.md.
# Nothing here deletes a file: at the end git removes the worktree this script made, and the rest stays in OUT.
set -euo pipefail
die() { echo "$*" >&2; exit 2; }
usage="usage: run.sh [--only aes|mlkem] REPO BASE CPU OUT
optional environment: RUNS CARGO_HOME_DIR LOCK BUILD_WRAP MAX_BUSY MAX_SIBLING, see README.md"
part=all
if [ "${1:-}" = --only ]; then
    part=${2:-}; [ "$part" = aes ] || [ "$part" = mlkem ] || die "$usage"
    shift 2
fi
[ $# = 4 ] || die "$usage"
[ "$(uname -sm)" = "Linux x86_64" ] || die "needs x86_64 Linux"
command -v nix >/dev/null || die "needs nix on PATH"
kit=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$1" && git rev-parse --show-toplevel)
base=$(git -C "$repo" rev-parse --verify "$2^{commit}")
cpu=$3
[[ $cpu =~ ^[0-9]+$ ]] && [ -d "/sys/devices/system/cpu/cpu$cpu" ] || die "no CPU $cpu"
[ "$(cat "/sys/devices/system/cpu/cpu$cpu/online" 2>/dev/null || echo 1)" = 1 ] || die "CPU $cpu is offline"
taskset -c "$cpu" true || die "this process may not run on CPU $cpu"

# KIT_CPUINFO is for testing the kit: a file to read CPU features from.
flags=" $(grep -m1 '^flags' "${KIT_CPUINFO:-/proc/cpuinfo}" | cut -d: -f2) "
why="asked for with --only"
[ "$part" != all ] || why="both halves"
if [ "$part" != mlkem ]; then
    for f in aes ssse3 avx avx2 vaes pclmulqdq; do
        [[ $flags == *" $f "* ]] && continue
        [ "$part" = all ] || die "this CPU lacks $f, so rind never runs VG's VAES CTR on it: there is no AES half to run"
        part=mlkem
        why="this CPU lacks $f, so rind never runs VG's VAES CTR on it"
        echo "SKIPPING THE AES HALF: $why. Running only the ML-KEM half."
        break
    done
fi

# In a list of CPUs such as 0-7,16?
in_list() {
    local r IFS=,
    for r in $1; do [ "$cpu" -ge "${r%-*}" ] && [ "$cpu" -le "${r#*-}" ] && return 0; done
    return 1
}
core="the only type (not a hybrid CPU)"
if [ -r /sys/devices/cpu_core/cpus ]; then
    p=$(cat /sys/devices/cpu_core/cpus); e=$(cat /sys/devices/cpu_atom/cpus 2>/dev/null || true)
    if in_list "$p"; then core="P-core"; elif [ -n "$e" ] && in_list "$e"; then core="E-core"; else core="unknown"; fi
    core="$core (hybrid CPU: P-cores $p, E-cores ${e:-none})"
fi

case $(realpath -m "$4")/ in "$repo"/*) die "OUT must be outside the repository" ;; esac
[ ! -e "$4" ] && [ ! -L "$4" ] || die "$4 already exists: name a new directory"
mkdir -p "$(dirname "$4")"
mkdir "$4"
out=$(cd "$4" && pwd)

cleanup() { cd "$out"; git -C "$repo" worktree remove --force "$out/src" || echo "could not remove the worktree $out/src" >&2; }
trap 'exit 130' INT TERM
git -C "$repo" worktree add -q --detach "$out/src" "$base"
trap cleanup EXIT

mkdir -p "$out/build/tmp"
export KIT=$kit OUT=$out CPU=$cpu BASE=$base PART=$part WHY=$why CORE=$core
export RUNS=${RUNS:-4} LOCK=${LOCK:-} BUILD_WRAP=${BUILD_WRAP:-} MAX_BUSY=${MAX_BUSY:-30} MAX_SIBLING=${MAX_SIBLING:-25}
export PYTHONDONTWRITEBYTECODE=1 CARGO_HOME=${CARGO_HOME_DIR:-$out/build/cargo-home}
export CARGO_TARGET_DIR=$out/build/target XDG_CACHE_HOME=$out/build/cache TMPDIR=$out/build/tmp
echo "CPU $cpu: $core. Part: $part."
cd "$out/src"
nix --extra-experimental-features "nix-command flakes" develop --no-write-lock-file .#bench --command bash "$kit/inside.sh"
echo "Results: $out/results.md"
