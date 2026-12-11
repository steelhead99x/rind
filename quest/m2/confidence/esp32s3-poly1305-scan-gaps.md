# [M] The ESP32-S3 Poly1305 scan covers the shipping target and the code paths it misses

## Goal

`admin/esp32s3-poly1305` fails on a secret-dependent branch or a multiply, division, or soft-float helper call in the 26-bit Poly1305's `blocks`, `finish`, and `tag`. This holds for the `xtensa-esp32s3-espidf` build that ships and was timed, as well as `xtensa-esp32s3-none-elf`, and for each pattern below. Each pattern has a planted fixture the check must reject. A PR that changes `rind/src/low/generic/poly1305_32.rs` runs the scan, rather than leaving it to the weekly run.

## Plan

Found by the round-1 `quest review` of [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572), whose reviewers recorded these as notes, not findings:

- Build and scan `xtensa-esp32s3-espidf` too (it adds `rind_std` and `rind_sha256_iram` and has its own target spec), not only `xtensa-esp32s3-none-elf` (`TARGET` in the script).
- Taint: follow stores through registers derived from `a1` (`addi a8, a1, 16; s32i a9, a8, 0`), as `admin/ct-vartime`'s `frame` does. Give `loop`, `loopnez`, and `loopgtz` their implicit back edge, so taint carries into the next iteration.
- Calls: resolve `l32r` + `callx8` targets through the `.literal.*` relocations, or refuse every call in `finish` except `blocks`, `tag`, and memcpy.
- Pick the rind rlib from cargo's `compiler-artifact` JSON rather than requiring one `librind-*.rlib` in a reused target directory.
- Run the real scan on PRs that touch `poly1305_32.rs` or the script. Today `check:vartime` runs only `--self-test` there (`sh/dispatch.sh`), and the full scan runs weekly in `esp32s3-sha256-layout.yml`.
