# [S] Recheck VG 7768cb5e dispatch choices for SVE2 ChaCha20(-Poly1305), aarch64 ChaCha20, and RSA-3072 IFMA

## Goal

Every dispatch threshold left on old-pin VG data by [kixel-ai/rind#1253](https://github.com/kixel-ai/rind/pull/1253) (SVE2 ChaCha20-Poly1305, aarch64 ChaCha20 NEON/SVE2 cutoffs, and the x86_64 RSA-3072 IFMA `fp16()` gate) is re-measured at VG `7768cb5e` and either updated (with Lean dispatch proofs and `ALGORITHMS.md` synced) or documented with current numbers.

Non-goals: x86_64 IFMA ChaCha20-Poly1305 dispatch (tracked in [ifma-chacha20-poly1305-dispatch](/quest/m2/speed/ifma-chacha20-poly1305-dispatch.md)).

## Plan

Follow-up to [kixel-ai/rind#1253](https://github.com/kixel-ai/rind/pull/1253), paired with [repin-hygiene](/quest/m2/verified-garbage/repin-hygiene.md) to close [kixel-ai/rind#1527](https://github.com/kixel-ai/rind/issues/1527).

- **SVE2 ChaCha20-Poly1305 (`rind/src/low/aarch64/chacha20poly1305.rs:47-48,68-69`, `ALGORITHMS.md:1395-1396`):** Measure `seal_sve2`/`open_sve2` vs rind's NEON copy across short sizes (0-1024 B) on an SVE2 host at `7768cb5e` (NEON's short-seal gap grew to 1.38x at `7768cb5e`, so verify SVE2 still wins at every size).
- **aarch64 ChaCha20 thresholds (`rind/src/low/aarch64/chacha20.rs:94-97`, `ALGORITHMS.md:1341`):** Re-measure `VG_SVE2_MIN_LEN = 128` and `VG_NEON_MIN_LEN = 448` (+ `192..=256`) at `7768cb5e` on Neoverse N2 (SVE2) and Apple Silicon (NEON).
- **RSA-3072 IFMA gate (`rind/src/low/x86_64/rsa_ifma.rs:12-15,238`, `ALGORITHMS.md:529-533`):** Re-measure 3072-bit CRT (`w == 24`) on Zen 5 (`fedora`) and Xeon IFMA runners to check whether `token.fp16()` is still the right gate at `7768cb5e`.
- Update dispatch, `ALGORITHMS.md` citations, and any affected Lean dispatch proof (`proofs/Rind/Aarch64/ChaCha20*.lean`, `proofs/Rind/X86_64/Rsa*.lean`) for any cutoff that moves; record the `7768cb5e` measurements in `ALGORITHMS.md` for cutoffs that stay.

## Required

- [Tighten VG verification checks left from the 7768cb5e re-pin](/quest/m2/verified-garbage/repin-hygiene.md) - finishes the script and `ct_qemu` half of [#1527](https://github.com/kixel-ai/rind/issues/1527)

## Closes

- [#1527](https://github.com/kixel-ai/rind/issues/1527)

## Related

- [x86_64 IFMA ChaCha20-Poly1305 dispatches short messages to AVX2 where it beats VG](/quest/m2/speed/ifma-chacha20-poly1305-dispatch.md) - x86_64 IFMA ChaCha20-Poly1305 dispatch split out on its own
