# Hardware runs

Measurements that need a CPU or device the shared hosts and CI lack, one
script each, for the owner to run when the machine is free. Each script's
header names the host it needs, how long it takes, and what it writes, and
refuses any other host; `--preflight` runs only those checks.

| Script | For | Host |
|---|---|---|
| `admin/hw/avx-ifma.sh` | [steelhead99x/rind#178](https://github.com/steelhead99x/rind/pull/178), X25519 and Ed25519 verify | idle Linux, AVX-IFMA without AVX-512 (Arrow Lake P-core) |
| `admin/hw/avx-ifma-windows.sh` | #178, the Windows run | Windows (Git Bash), AVX-IFMA without AVX-512 |
| `admin/hw/ristretto255-avx2.sh` | [steelhead99x/rind#256](https://github.com/steelhead99x/rind/pull/256), the `oprf` bench | idle Linux, AVX2 without ADX (Haswell) |
| `rindbench/tools/ipad-dit-matrix.sh` in [steelhead99x/moq-bench-game](https://github.com/steelhead99x/moq-bench-game), with `RIND_DIR` set to this checkout | [steelhead99x/rind#277](https://github.com/steelhead99x/rind/pull/277), the A/B/C/D (and S) DIT matrix on the iPads. RindBench, the script, and its capture reader (`rindbench/tools/devbench-matrix`, formerly `admin/hw/ab devbench`) live there; it uses this checkout's `lib.sh` | a Mac with Xcode, and the iPads |
| `admin/hw/mldsa-sign-vg.sh` | [steelhead99x/rind#315](https://github.com/steelhead99x/rind/pull/315), ML-DSA without AVX2 against verified-garbage | idle dedicated Linux x86_64 with AVX2 |
| `admin/hw/dit-barrier-aarch64.sh` | [steelhead99x/rind#325](https://github.com/steelhead99x/rind/pull/325), the DIT barrier after every Linux DIT set | Linux aarch64: the Pi 5, and a Linux VM on an Apple-silicon Mac |
| `admin/hw/esp32s3-sha512-split.sh` | [steelhead99x/rind#326](https://github.com/steelhead99x/rind/pull/326), SHA-512 with no carry branch: layout check, branch count, then the board A/B by hand | Linux x86_64 with the espup toolchain; the S3 board for the A/B |
| `admin/hw/esp32s3-sha512-idf.sh` | #326, the IRAM-unrolled SHA-512 row on ESP-IDF at 80 and 240 MHz | Linux x86_64 with the espup toolchain, ldproxy, and espflash; the S3 board on `RIND_S3_PORT` |
| `admin/hw/esp32s3-sha512-hw.sh` | [steelhead99x/rind#442](https://github.com/steelhead99x/rind/pull/442), `digest::SHA512` on the SHA peripheral (`esp32s3-sha512-hardware`): known answers and RustCrypto comparisons on the board, hardware against software and mbedTLS throughput, and the DMA retry | Linux x86_64 with the espup toolchain, ldproxy, and espflash; the S3 board on `RIND_S3_PORT` |
| `admin/hw/lean-replay.sh` | [steelhead99x/rind#323](https://github.com/steelhead99x/rind/pull/323) (`HW_PR=322` for [#322](https://github.com/steelhead99x/rind/pull/322)), `admin/prove lean` on the PR head | Linux x86_64 with AVX2 and Nix, 16 GB RAM, 40 GB free |

The x86_64 scripts follow the A/B rules: each revision is built in its own
checkout and target dir, binaries of different commits must not hash equal,
every variant runs pinned to one CPU (`RIND_PINNED_CPUS`, as in
`admin/bench-report`) once per round in an order rotated each round, and a
round counts only when the host stayed idle by `admin/bench-report`'s limit
and the control (aws-lc-rs in the same process, or a second run of the base
binary) moved at most 1.02. They run until 5 rounds count for every row, or
stop after 12 and say the result is incomplete. `admin/hw/ab` runs the rounds
and writes `ab.md`, the comment for the PR, beside the raw times. A revision
from before rind-bench moved to swole (kixel-ai/rind#1141), as the scripts
above pin, is timed through its criterion bench binaries. A later one is a
swole revision: `admin/hw/ab rounds --swole SWOLE --base REV` runs each
variant's round as `swole bench REV` in that variant's clean checkout, on the
benchmarks the filter matches, and with `--control-base` also requires REV's
row, timed beside each variant, to stay within 1.02. Use the swole
`flake.nix` pins (`<path>/bin/swole` from `nix build .#swole --no-link
--print-out-paths`, which leaves no `result` link in a timed checkout, or
`cargo install --locked --git https://github.com/kixel-ai/swole --rev <pin>
cargo-swole`) and give each variant its own `CARGO_TARGET_DIR` with `--env`.
Rows that need every logical CPU are refused, since the rounds pin one, and
Graviola's are left out where the CPU lacks what Graviola requires. Results go under
`.tmp/hw/`, and the last lines printed are the next step.
