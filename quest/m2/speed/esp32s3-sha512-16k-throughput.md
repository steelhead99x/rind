# [M] ESP32-S3 rind SHA-512 is faster than hardware mbedTLS at 16 KiB

## Goal

Make rind's opt-in ESP-IDF SHA-512 backend beat hardware-backed mbedTLS on
aligned 16 KiB one-shot digests on the same 240 MHz ESP32-S3. Keep the
streaming API and the SDK's shared peripheral lock.

## Plan

- Maintainer decision, 2026-12-06: ✅ pursue the measured 16 KiB gap as a
  follow-up to the initial hardware backend. Limit this quest to SHA-512 on
  the ESP32-S3.
- The baseline from [#442](https://github.com/steelhead99x/rind/pull/442) is
  4,171 digests/s for hardware rind and 5,066 digests/s for ESP-IDF 5.5.1
  hardware mbedTLS at 16 KiB. Rind needs about 22% more throughput to pass
  that control. At 1,500 bytes, the same firmware measured 21,299 and
  18,260 digests/s, respectively.
- Profile time spent acquiring the SDK lock, setting mode, saving and
  restoring chaining state, and submitting DMA. The initial backend
  releases the engine after every 4 KiB. Compare that baseline with longer
  bounded acquisitions and DMA batches that account for the SDK's 3,968-byte
  descriptor limit. Measure final padding separately. Keep reads of
  chaining state fixed-length and preserve error recovery after DMA failure.
- Interleave the baseline, candidate, and mbedTLS on the same firmware
  harness at 240 MHz with identical aligned input. Use at least five valid
  windows per size and compare each run's mbedTLS control with its candidate.
  The median candidate must beat mbedTLS at 16 KiB. Record 16, 243, and 1,500
  bytes, 17-byte streaming updates, and throughput under concurrent mbedTLS.
  Check for small-message regressions and measure longest lock hold so the
  16 KiB gain does not conceal contention costs.
- Record FNB58 watts, idle watts, energy per digest, and firmware size for
  the same workloads. Repeat the differential checks for aligned, unaligned,
  and flash input, padding boundaries, cloned and interleaved contexts,
  and concurrent mbedTLS. If the candidate cannot beat mbedTLS within the
  shared-lock constraints, record the bottleneck and measurements.

## Required

- [ESP32-S3 SHA-512 hardware backend](/quest/m2/speed/esp32s3-sha512-hardware.md) - supplies the public API integration and baseline.
