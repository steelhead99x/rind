# [M] ESP32-S3 SHA-512 can use the ESP-IDF SHA engine

## Goal

Offer opt-in SHA-512 acceleration through the ESP-IDF SHA driver on
`xtensa-esp32s3-espidf`, behind rind's existing digest API, with matching
one-shot and streaming digests and a measured throughput and energy benefit
on the board. This quest covers one chip, one target, and one hash.

## Plan

- Maintainer decision: ✅ prototype against ESP-IDF's SHA driver so rind
  shares the SDK's peripheral arbitration and DMA handling with mbedTLS
  (rejected for this quest: owning a separate Rust peripheral driver).
  Keep the existing software path as the default. Confine the SDK
  dependency to the opt-in ESP-IDF build and keep the existing digest API.
- The 240 MHz ESP32-S3 pilot ran two complete rounds per payload size using
  an FNB58 at the board's USB input. At 1,500 bytes, hardware-backed
  ESP-IDF 5.5.1 mbedTLS ran at 18,258 SHA-512 digests/s and 24.8 µJ/digest.
  Rind's IRAM-unrolled software path ran at 947 digests/s and
  500 µJ/digest. Use those results to motivate the experiment. Measure the
  integrated rind path independently. The software carry work in
  [steelhead99x/rind#326](https://github.com/steelhead99x/rind/pull/326)
  provides a separate software comparison.
- Exercise the existing one-shot and incremental entry points against the
  software path and independent known answers. Include empty input,
  SHA-512 padding boundaries at 111 and 112 bytes, compression boundaries
  at 127 and 128 bytes, split updates around those boundaries, and
  interleaved contexts. Verify that the SDK lock covers accelerator state
  and that operations never hold the shared engine between calls.
- Compare rind with acceleration enabled and disabled against hardware
  mbedTLS at 16, 243, 1,500, and 16,384 bytes. Record throughput, board
  input watts, energy per digest, idle power, and code-size change.
  Include byte-identical workloads with one-shot calls, small streaming
  updates, concurrent digest contexts, and concurrent mbedTLS users.
  Record the measured trade-offs before deciding whether to ship.
- Audit which callers would reach the new backend, including keyed
  constructions that reuse SHA-512. Preserve the existing constant-time
  and state-handling requirements for those callers. Keep the FIPS
  module's backend selection outside the scope of the pilot.
