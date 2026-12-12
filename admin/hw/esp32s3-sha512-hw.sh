#!/usr/bin/env bash
# shellcheck disable=SC1091,SC2154 # admin/esp32s3-toolchain.sh sets the tool paths this script reads.
# steelhead99x/rind#442: digest::SHA512 on the ESP32-S3's SHA peripheral
# (`esp32s3-sha512-hardware`), checked and timed on the board.
#
#   1. Builds admin/hw/esp32s3-sha512-hw, an ESP-IDF v5.5.1 image at 240 MHz,
#      against this checkout's rind twice: `hw` (rind's
#      `esp32s3-sha512-hardware` on) and `sw` (off).
#   2. Checks each ELF links the backend it asks for: the hw image has
#      `rind::low::esp32s3_sha512`'s symbols, the sw image does not. Prints each
#      image's IRAM text (.iram0.text) beside it.
#   3. With RIND_S3_PORT set, flashes hw, then sw, with espflash and reads
#      the console until the firmware prints DONE. Each image runs:
#      - FIPS 180-4's SHA-512 known answers (empty, "abc", the 896-bit
#        two-block message, a million `a`s in 1,000-byte updates) and the
#        timed inputs' digests from DRAM and flash;
#      - the comparison with RustCrypto's `sha2`: every length to 1,024 bytes
#        and the DMA-chunk and batch edges, from aligned DRAM and at byte
#        offsets 1 to 3, from flash, the stack, and PSRAM; two updates split
#        at the padding, compression, DMA, and batch edges; many updates of
#        one chunk size; cloned and interleaved contexts; and three seconds
#        of rind beside an mbedTLS task on the peripheral's shared lock;
#      - RIND_FW_ROUNDS rounds (3) of RIND_FW_WINDOW_MS windows (5,000) of
#        rind and mbedTLS SHA-512 at 16, 243, 1,500 and 16,384 bytes from
#        DRAM, and rind at 16,384 bytes from flash;
#      - after one software restart, the DMA retry: every GDMA TX channel
#        held, three timed 16 KiB digests (the first should pay the SDK's
#        allocation wait, about a second, and the rest not), then one more
#        after releasing them.
#      Without RIND_S3_PORT it stops after step 2 and names the images.
#
# Host: Linux x86_64 with the espup toolchain (ESP_TOOLCHAIN, default `esp`),
#   ldproxy, python3, network for ESP-IDF v5.5.1's first download into
#   ~/.espressif and the firmware's crates, the xtensa-esp-elf binutils
#   (admin/esp32s3-toolchain.sh, or RIND_XTENSA_BIN), and for step 3
#   espflash and the board on RIND_S3_PORT, best given as its
#   /dev/serial/by-id/ path, which survives the board re-enumerating after
#   a reset.
# Takes: a few minutes to build (about 20 the first time, for ESP-IDF); step
#   3 about 4 minutes per image at the default rounds and window.
# Writes: .tmp/hw/esp32s3-sha512-hw-<time>/ with summary.md (the PR's
#   validation section), backend.txt, build-<image>.log, cap-<image>.log,
#   images/<image>.elf, run.log.
# Exits: 0 when both images built and link the right backend and, with
#   RIND_S3_PORT, every known answer and comparison passed in both images
#   and the hw image's DMA retry behaved (first call slow and correct, the
#   later ones fast and correct), every timed row was captured in every
#   round, and the hw image's 16 KiB digests from DRAM ran at least 1.3
#   times as fast as from flash (else they took the block path, not DMA);
#   1 otherwise, after writing summary.md. The throughput itself is
#   reported, not judged.
#
# Usage: [RIND_S3_PORT=/dev/ttyACM0] admin/hw/esp32s3-sha512-hw.sh [--preflight]
set -euo pipefail
# shellcheck source=admin/hw/lib.sh
source "$(dirname "$0")/lib.sh"
hw_args "$@"

[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] ||
    hw_refuse "the espup toolchain here is Linux x86_64, not $(uname -s) $(uname -m)"
hw_need_tools git python3 ldproxy rustup
toolchain=${ESP_TOOLCHAIN:-esp}
rustup run "$toolchain" rustc --version >/dev/null 2>&1 ||
    hw_refuse "the espup toolchain \`$toolchain\` is not installed (espup install, or set ESP_TOOLCHAIN)"
# shellcheck source=admin/esp32s3-toolchain.sh
. "$HW_ROOT/admin/esp32s3-toolchain.sh"
for tool in "$nm" "$readelf"; do
    [[ -x $tool ]] || hw_refuse "$tool is missing; install the xtensa-esp-elf binutils or set RIND_XTENSA_BIN (admin/esp32s3-toolchain.sh)"
done
port=${RIND_S3_PORT:-}
if [[ -n $port ]]; then
    hw_need_tools espflash stty
    [[ -c $port ]] || hw_refuse "RIND_S3_PORT=$port is not a serial device"
fi
rounds=${RIND_FW_ROUNDS:-3}
window=${RIND_FW_WINDOW_MS:-5000}
[[ $rounds =~ ^[1-9][0-9]*$ && $window =~ ^[1-9][0-9]*$ ]] ||
    hw_die "RIND_FW_ROUNDS and RIND_FW_WINDOW_MS are positive integers"
hw_preflight_done

hw_setup
head=$(git -C "$HW_ROOT" rev-parse HEAD)
dirty=
[[ -z $(git -C "$HW_ROOT" status --porcelain -- rind admin/hw/esp32s3-sha512-hw) ]] || dirty=1
hw_say "rind at $head${dirty:+ (with uncommitted changes)}"
fw=$HW_ROOT/admin/hw/esp32s3-sha512-hw
mkdir -p "$HW_RUN/images"
failed=0

# Step 1. One target dir per image, kept between runs.
built=()
for image in hw sw; do
    features=()
    [[ $image == sw ]] || features=(--features hw)
    target=$HW_TARGET_ROOT/esp32s3-sha512-hw-$image
    # rind's dependencies at the versions the workspace lock (and cargo vet)
    # pins; cargo adds only the firmware's own.
    cp "$HW_ROOT/Cargo.lock" "$fw/Cargo.lock"
    hw_say "building $image"
    if (cd "$fw" && RIND_FW_LABEL="$image@${head:0:12}${dirty:+-dirty}" RIND_FW_ROUNDS=$rounds \
        RIND_FW_WINDOW_MS=$window ESP_IDF_SDKCONFIG_DEFAULTS="$fw/sdkconfig.defaults" \
        CARGO_TARGET_DIR=$target hw_gate cargo "+$toolchain" build --release "${features[@]}") \
        >"$HW_RUN/build-$image.log" 2>&1; then
        cp "$target/xtensa-esp32s3-espidf/release/rind-esp32s3-sha512-hw" "$HW_RUN/images/$image.elf"
        built+=("$image")
    else
        hw_say "$image did not build (build-$image.log)"
        failed=1
    fi
done

# Step 2. The backend each ELF linked, and its IRAM text.
: >"$HW_RUN/backend.txt"
for image in "${built[@]}"; do
    elf=$HW_RUN/images/$image.elf
    iram=$("$readelf" -SW "$elf" | sed 's/^ *\[ *[0-9]*\] *//' | awk '$1 == ".iram0.text" { print $5 }')
    [[ -z $iram ]] || iram=$((16#$iram))
    # Any symbol of the driver module: its DMA_DISABLED static survives
    # inlining even if compress does not.
    # grep reads all of nm's output: with -q it would stop at the first
    # match, nm would die of SIGPIPE, and pipefail would fail a good build.
    if "$nm" -C "$elf" | grep 'rind::low::esp32s3_sha512::' >/dev/null; then has=1; else has=0; fi
    want=$([[ $image == hw ]] && echo 1 || echo 0)
    verdict=ok
    [[ $has == "$want" ]] || { verdict=WRONG; failed=1; }
    echo "$image: rind::low::esp32s3_sha512 linked=$has, .iram0.text ${iram:-?} bytes, $verdict" >>"$HW_RUN/backend.txt"
done
cat "$HW_RUN/backend.txt"

# Step 3. The USB Serial/JTAG console drops what it prints while no reader
# has the port open, so one reader stays on it for the whole capture. A
# software restart re-enumerates the port, which ends that reader; another
# opens it at once, within the 3 s the firmware waits after boot.
if [[ -n $port ]]; then
    deadline=$((120 + rounds * 9 * (window / 1000 + 1) + 60))
    for image in "${built[@]}"; do
        cap=$HW_RUN/cap-$image.log
        hw_say "flashing $image, then reading up to $deadline s"
        espflash flash --chip esp32s3 --port "$port" "$HW_RUN/images/$image.elf" >"$cap.flash" 2>&1 ||
            { hw_say "flashing $image failed ($cap.flash)"; failed=1; continue; }
        : >"$cap"
        end=$((SECONDS + deadline))
        reader=
        # Ctrl-C or any exit mid-capture must not leave a reader on the
        # port; hw_setup's cleanup still runs after it.
        trap '[[ -n $reader ]] && kill "$reader" 2>/dev/null; hw_cleanup' EXIT
        while ((SECONDS < end)) && ! grep -aq '^DONE' "$cap"; do
            if [[ -z $reader ]] || ! kill -0 "$reader" 2>/dev/null; then
                reader=
                if [[ -c $port ]] && stty -F "$port" 115200 raw -echo -hupcl 2>/dev/null; then
                    cat "$port" >>"$cap" 2>/dev/null &
                    reader=$!
                fi
            fi
            sleep 0.1
        done
        if [[ -n $reader ]]; then
            kill "$reader" 2>/dev/null || true
            wait "$reader" 2>/dev/null || true
        fi
        reader=
    done
    trap hw_cleanup EXIT
fi

python3 - "$HW_RUN" "$head" "$dirty" "$port" "$(hostname)" "$(date -u +%Y-%m-%dT%H:%MZ)" "$failed" \
    >"$HW_RUN/summary.md" <<'PY' || failed=1
import os, re, statistics, sys
run, head, dirty, port, host, when, failed = sys.argv[1:]
bad = failed != "0"
backend = open(os.path.join(run, "backend.txt")).read().strip()
out = [f"### On the ESP32-S3 at `{head[:12]}`{' (uncommitted changes)' if dirty else ''}", "",
       f"{host}, {when}. admin/hw/esp32s3-sha512-hw.sh: ESP-IDF v5.5.1, 240 MHz, "
       "opt-level 3, `hw` with `esp32s3-sha512-hardware` and `sw` without.", "",
       "```", backend or "no image built", "```", ""]
if not port:
    out += ["Board run: not done (RIND_S3_PORT unset)."]
    print("\n".join(out))
    sys.exit(1 if bad else 0)

caps = {}
for image in ("hw", "sw"):
    path = os.path.join(run, f"cap-{image}.log")
    if not os.path.exists(path):
        out += [f"**{image}:** no capture.", ""]
        bad = True
        continue
    c = {"head": {}, "kat": [], "diff": [], "bench": {}, "dma": {}, "checks_end": None, "done": False,
         "phases": []}
    for line in open(path, errors="replace"):
        line = line.strip()
        if m := re.match(r"^SHA512-HW v1 (.*)$", line):
            fields = dict(kv.split("=", 1) for kv in m.group(1).split() if "=" in kv)
            c["phases"].append(fields)
            if fields.get("phase") == "1":
                # A rerun of phase 1 (a panic or a reset) starts the record over.
                c.update(head=fields, kat=[], diff=[], bench={}, checks_end=None)
        elif m := re.match(r"^KAT (\S+) (PASS|FAIL)$", line):
            c["kat"].append((m.group(1), m.group(2)))
        elif m := re.match(r"^DIFF (\S+) (PASS|FAIL|SKIP)(.*)$", line):
            c["diff"].append((m.group(1), m.group(2), m.group(3).strip()))
        elif m := re.match(r"^CHECKS-END pass=(\d+) fail=(\d+)$", line):
            c["checks_end"] = (int(m.group(1)), int(m.group(2)))
        elif m := re.match(r"^BENCH round=(\d+) provider=(\S+) bytes=(\d+) digests=(\d+) us=(\d+) rate=([0-9.]+)$", line):
            c["bench"].setdefault((m.group(2), int(m.group(3))), []).append(float(m.group(6)))
        elif m := re.match(r"^DMA call=(\S+) us=(\d+) (PASS|FAIL)$", line):
            c["dma"][m.group(1)] = (int(m.group(2)), m.group(3))
        elif m := re.match(r"^DMA held-tx=(\d+)$", line):
            c["dma"]["held"] = int(m.group(1))
        elif line == "DONE":
            c["done"] = True
    caps[image] = c

    h = c["head"]
    want_hw = "1" if image == "hw" else "0"
    problems = []
    if h.get("hw") != want_hw:
        problems.append(f"booted hw={h.get('hw')}, want {want_hw}")
    if h.get("mhz") != "240":
        problems.append(f"ran at {h.get('mhz')} MHz")
    if not c["done"]:
        problems.append("never printed DONE")
    if c["checks_end"] is None:
        problems.append("checks did not finish")
    else:
        # The firmware's own tally must match the lines captured, so a line
        # lost while the console reopened cannot pass.
        seen_pass = sum(v == "PASS" for _, v in c["kat"]) + sum(v == "PASS" for _, v, _ in c["diff"])
        seen_fail = sum(v != "PASS" for _, v in c["kat"]) + sum(v == "FAIL" for _, v, _ in c["diff"])
        if c["checks_end"] != (seen_pass, seen_fail):
            problems.append(f"CHECKS-END pass={c['checks_end'][0]} fail={c['checks_end'][1]}, "
                            f"captured {seen_pass} passing and {seen_fail} failing lines")
    fails = [f"KAT {k}" for k, v in c["kat"] if v != "PASS"] + \
            [f"{k}: {rest}" for k, v, rest in c["diff"] if v == "FAIL"]
    problems += fails
    if len(c["kat"]) != 12:
        problems.append(f"{len(c['kat'])} known answers, want 12")
    dma = c["dma"]
    if any(dma.get(k, (0, "FAIL"))[1] != "PASS" for k in ("first", "second", "third", "released")):
        problems.append(f"DMA retry digests: {dma}")
    elif image == "hw":
        # The SDK retries the allocation for 1,000 ms in 100 ms steps.
        if dma.get("held", 0) < 1:
            problems.append("held no GDMA TX channel, so the retry was not exercised")
        elif dma["first"][0] < 900_000:
            problems.append(f"first call with GDMA held took {dma['first'][0]} us, want the ~1 s allocation wait")
        if max(dma["second"][0], dma["third"][0], dma["released"][0]) > 100_000:
            problems.append("a later call paid the allocation wait again")
    # Every timed row in every round, so no comparison below runs on a gap.
    want_rows = [(p, n) for n in (16, 243, 1500, 16384) for p in ("rind", "mbedtls")] + [("rind-flash", 16384)]
    short = [f"{p} {n} B" for p, n in want_rows if len(c["bench"].get((p, n), [])) != int(h.get("rounds", 0))]
    if short:
        problems.append(f"timings missing for {', '.join(short)} (want {h.get('rounds')} rounds each)")
    if image == "hw" and not short:
        # DMA from DRAM beats the block path from flash at 16 KiB; if one
        # failed DMA attempt had disabled it, the two would match.
        d, f = c["bench"].get(("rind", 16384)), c["bench"].get(("rind-flash", 16384))
        if d and f and statistics.median(d) < 1.3 * statistics.median(f):
            problems.append("16 KiB from DRAM is not faster than from flash: the timed rows took the block path, not DMA")
    if problems:
        bad = True
    out += [f"**{image}** (`{h.get('label', '?')}`, PSRAM {int(h.get('psram', 0)) // 1048576} MiB): "
            + ("all checks passed." if not problems else "PROBLEMS: " + "; ".join(problems)), ""]
    out += ["| check | result | cases |", "|---|---|---:|"]
    kat_pass = sum(v == "PASS" for _, v in c["kat"])
    out.append(f"| FIPS 180-4 and timed-input known answers | {kat_pass}/{len(c['kat'])} PASS | {len(c['kat'])} |")
    for k, v, rest in c["diff"]:
        cases = re.search(r"cases=(\d+)", rest)
        extra = " ".join(x for x in rest.split() if x.startswith(("at=", "mbedtls=", "len=")))
        out.append(f"| {k}{' (' + extra + ')' if extra else ''} | {v} | {cases.group(1) if cases else ''} |")
    if dma:
        out.append(f"| DMA retry, {dma.get('held', '?')} GDMA TX held: first / second / third call, "
                   "then released | " + " / ".join(
                       f"{dma[k][0] / 1000:.1f} ms {dma[k][1]}" for k in ("first", "second", "third", "released") if k in dma)
                   + " | 4 |")
    out.append("")

def rate(image, provider, size):
    r = caps.get(image, {}).get("bench", {}).get((provider, size))
    return statistics.median(r) if r else None

def fmt(x):
    return f"{x:,.0f}" if x is not None else "n/a"

if "hw" in caps and "sw" in caps:
    rounds = max((len(v) for v in caps["hw"]["bench"].values()), default=0)
    win = caps["hw"]["head"].get("window_ms", "?")
    out += [f"Throughput at 240 MHz, digests/s (MEASURED; median of {rounds} {win} ms windows per "
            "row, input in internal DRAM unless noted):", "",
            "| Bytes | rind hardware | rind software | hw / sw | mbedTLS (hw image) | rind hw / mbedTLS |",
            "| ---: | ---: | ---: | ---: | ---: | ---: |"]
    for size in (16, 243, 1500, 16384):
        h, s, m = rate("hw", "rind", size), rate("sw", "rind", size), rate("hw", "mbedtls", size)
        out.append(f"| {size:,} | {fmt(h)} | {fmt(s)} | {h / s:.2f}x | {fmt(m)} | {h / m:.2f}x |"
                   if h and s and m else f"| {size:,} | {fmt(h)} | {fmt(s)} | | {fmt(m)} | |")
    hf, sf = rate("hw", "rind-flash", 16384), rate("sw", "rind-flash", 16384)
    ms = rate("sw", "mbedtls", 16384)
    out += ["", f"16,384 bytes from flash (no DMA): rind hardware {fmt(hf)}, rind software {fmt(sf)} "
            f"digests/s. mbedTLS in the sw image at 16,384 bytes: {fmt(ms)} digests/s."]
print("\n".join(out))
sys.exit(1 if bad else 0)
PY
cat "$HW_RUN/summary.md"
if ((failed)); then
    echo "esp32s3-sha512-hw: an image did not build or link its backend, or a board check failed; summary.md says which" >&2
    exit 1
fi
