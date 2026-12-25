#!/usr/bin/env bash
# Run by run.sh inside the repository's bench shell, in the kit's worktree.
set -euo pipefail
export TMPDIR=$OUT/build/tmp
locked() { if [ -n "$LOCK" ]; then flock "$LOCK" "$@"; else "$@"; fi; }
mkdir -p "$OUT"/{bin,logs,raw}
# Lets the optimised builds honour RIND_CPU_DISABLE_*, which rows.py sets for the narrower ML-KEM rows.
export RUSTFLAGS="--cfg rind_cpu_disable"
# The shell's own Cargo: a host's caching shim would write outside OUT.
cargo=$(type -aP cargo | grep -m1 '^/nix/store/')
sys=/sys/devices/system/cpu/cpu$CPU
{
    date -Is; uname -srm; grep -m1 "^model name" /proc/cpuinfo; grep -m1 "^cpu family" /proc/cpuinfo; grep -m1 "^model\s*:" /proc/cpuinfo
    echo "part: $PART ($WHY)"
    echo "base $BASE"
    echo "CPU $CPU, core type: $CORE, SMT siblings $(cat "$sys/topology/thread_siblings_list")"
    echo "governor $(cat "$sys/cpufreq/scaling_governor" 2>/dev/null || echo unknown), max kHz $(cat "$sys/cpufreq/cpuinfo_max_freq" 2>/dev/null || echo unknown)"
    rustc --version; grep -m1 "^flags" /proc/cpuinfo
} > "$OUT/machine.txt"
sides=$(python3 -c 'import sys; sys.path.insert(0,sys.argv[1]); from rows import SIDES; print(*SIDES)' "$KIT")
git apply "$KIT/patches/bench.patch"
echo "fetching crates into $CARGO_HOME"
"$cargo" fetch --locked --target x86_64-unknown-linux-gnu > "$OUT/logs/fetch.log" 2>&1 || { tail -30 "$OUT/logs/fetch.log" >&2; exit 1; }
# shellcheck disable=SC2153 # run.sh exports them all
for side in $sides; do
    [ "$side" = base ] || git apply "$KIT/patches/$side.patch"
    echo "building $side"
    # shellcheck disable=SC2086 # BUILD_WRAP is a command and its arguments
    locked $BUILD_WRAP "$cargo" bench --locked --no-run -p rind-bench --bench ctr_threshold --message-format=json \
        > "$OUT/logs/$side.json" 2> "$OUT/logs/$side.log" || { tail -30 "$OUT/logs/$side.log" >&2; exit 1; }
    exe=$(python3 -c 'import json,sys
d=[json.loads(l) for l in open(sys.argv[1]) if l.startswith("{")]
print([x["executable"] for x in d if x.get("reason")=="compiler-artifact" and x.get("executable") and x["target"]["name"]=="ctr_threshold"][-1])' "$OUT/logs/$side.json")
    cp "$exe" "$OUT/bin/$side"
    [ "$side" = base ] || git apply -R "$KIT/patches/$side.patch"
done
cp "$OUT/bin/base" "$OUT/bin/base-copy"
if command -v gdb >/dev/null; then
    echo "checking which routine each build runs"
    locked python3 "$KIT/check_paths.py" "$OUT"
else
    echo "PATHS NOT CHECKED: no gdb on PATH" | tee "$OUT/paths.txt"
fi
for i in $(seq "$RUNS"); do
    locked python3 "$KIT/time_rows.py" "$OUT" "$OUT/raw/run$i.json" "$CPU"
done
python3 "$KIT/analyze.py" "$OUT"
