# [M] Specialize repeated PBKDF2-HMAC-SHA256 rounds on x86_64

## Goal

Reduce PBKDF2-HMAC-SHA256 derive and verify latency for the same password, salt, iteration count, and output length on x86_64 CPUs with SHA extensions, or record why the current loop wins.

## Plan

In `high/pbkdf2.rs`, `Rind::block` computes the first HMAC over the salt and block counter. Every subsequent HMAC takes exactly the previous 32-byte digest. The keyed inner and outer SHA-256 chaining states already exist. Each needs just one compression with the same padding and encoded length on every repeated round. The current loop calls the general `hmac::Key::tag` for each round. The existing 1,000-iteration row exercises that path 999 times per output block.

- Profile the x86_64 SHA-extension path against main. Try selecting a SHA-256-specific loop once and feeding the fixed-format blocks to the existing SHA-256 code, accumulating the XOR across rounds. Compare against aws-lc-rs and the pinned verified-garbage SHA-NI implementation under equivalent key setup. Its whole-operation entry is a control for whether specializing rind's loop earns its cost. [Verified-garbage's x86_64 implementation](https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/crates/verified-garbage-asm-x86_64/src/pbkdf2_sha256.rs)
- Time the existing `pbkdf2-sha256` row on Intel and AMD with SHA extensions. Cover one and two iterations, a single output block, and a partial second block. Include repeated use of one `Secret` and full-length verification. Measure the one-iteration path separately because it has no repeated round.
- The November 28 x86_64 tier measured rind at 0.99× the fastest comparison library's time. Keep the specialized loop if paired public-API timings show a repeatable gain over main beyond measurement noise. Otherwise record the result and close the quest. [CPU tier benchmarks](/BENCHMARKS.md#cpu-tiers)
- Validate against the existing Wycheproof and differential tests, including long passwords and salts crossing a padding boundary. Preserve full-length constant-time comparison and the existing output and error behavior. Keep ctgrind coverage for the fallback. Valgrind hides SHA-NI, so add an `admin/ct-sde` test that asserts the specialized loop is selected, runs at least two iterations, and compares instruction and memory-address traces for two different passwords of the same length. Compose the loop with the existing RFC 8018 proof in `proofs/Rind/X86_64/Pbkdf2.lean`.
