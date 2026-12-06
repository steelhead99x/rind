# [M] ESP32-S3 rind SHA-512 uses less energy per 16 KiB digest than hardware mbedTLS

## Goal

Use fewer metered USB microjoules per aligned 16 KiB one-shot SHA-512
digest than hardware-backed mbedTLS on the same 240 MHz ESP32-S3.
Also beat mbedTLS throughput at that size and preserve the streaming API
and the SDK's shared peripheral lock.

## Plan

- Maintainer decision, 2026-12-06: ✅ make µJ per digest the primary acceptance
  metric for the 16 KiB follow-up to the initial hardware backend. Limit this quest to SHA-512 on
  the ESP32-S3.
- The baseline from [#442](https://github.com/steelhead99x/rind/pull/442) is
  75.5 µJ per 16 KiB digest for hardware rind and 62.3 µJ for ESP-IDF
  5.5.1 hardware mbedTLS. Both drew about 0.315 W on the metered USB path.
  Rind completed 4,171 digests/s and mbedTLS completed 5,066 digests/s,
  so rind needs about 18% less energy per digest and 22% more throughput
  to reach those baselines. At 1,500 bytes, rind already measured
  14.75 µJ per digest and mbedTLS measured 16.86 µJ per digest.
- Profile time spent acquiring the SDK lock, setting mode, saving and
  restoring chaining state, and submitting DMA. The initial backend
  releases the engine after every 4 KiB. Compare that baseline with longer
  bounded acquisitions and DMA batches that account for the SDK's 3,968-byte
  descriptor limit. Measure final padding separately. Keep reads of
  chaining state fixed-length and preserve error recovery after DMA failure.
- Interleave the baseline, candidate, and mbedTLS on the same firmware
  harness at 240 MHz with identical aligned input. Use at least five valid
  windows per size and compare each run's mbedTLS control with its candidate.
  The candidate's median energy per digest must be below the matched
  mbedTLS control, and its median throughput must be higher at 16 KiB.
  Record 16, 243, and 1,500
  bytes, 17-byte streaming updates, and throughput under concurrent mbedTLS.
  Check for small-message regressions and measure longest lock hold so the
  16 KiB gain does not conceal contention costs.
- Compute gross metered USB energy per digest from mean FNB58 watts divided
  by completed digests per second. Report idle watts separately and use the
  same meter wiring for all candidates and controls. Record firmware size
  and repeat the differential checks for aligned, unaligned,
  and flash input, padding boundaries, cloned and interleaved contexts,
  and concurrent mbedTLS. If the candidate fails either target within the
  shared-lock constraints, record the bottleneck and measurements.
- Candidate, 2026-12-06: raising the acquisition bound from 32 to 128 blocks
  (4 KiB to 16 KiB) on #442's reviewed head `121eb8491` is saved on the fork
  branch `esp32s3-sha512-16k-candidate` (`4c5c6115c`). Across six paired
  16 KiB windows it measured 5,208.9 digests/s and 60.22 µJ per digest
  against 5,065.5 digests/s and 61.86 µJ for mbedTLS. The 16, 243, and
  1,500 byte and streaming rows stayed within 0.07% of the 32-block image.
  A higher-priority task's 16-byte mbedTLS digest, including its own 26 µs,
  took at most 290 µs during 16 KiB rind digests, against 120 µs with
  32-block batches. This is waiter latency; rind's own lock hold was not
  timed directly. Claim this quest from that commit once #442 lands, and
  repeat the plan's measurements on the claimed head.

## Required

- [ESP32-S3 SHA-512 hardware backend](/quest/m2/speed/esp32s3-sha512-hardware.md) - supplies the public API integration and baseline.
