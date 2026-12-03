# [S] AES-GCM on Zen 5 runs BoringSSL's 512-bit kernel from 512 bytes

## Goal

On Zen 5, AES-GCM seals and opens from 512 bytes to 2 KB run BoringSSL's 512-bit kernel (`aes_gcm_{enc,dec}_update_vaes_avx512`) instead of rind's AVX-512 by-16 path, wherever the kernel is faster, without moving the 2 KB threshold Intel's cores were tuned at.

## Plan

Found by [kixel-ai/rind#1139](https://github.com/kixel-ai/rind/pull/1139), which timed both under rind's glue on `fedora` (Ryzen 9 9950X), min of 20000 interleaved rounds, a 13-byte AAD to 512 bytes and 32 above:

- With `AVX512_KERNEL_MINIMUM_CIPHER_LEN` at 256 instead of 2048, seals at 1350 B took 0.81 (AES-128), 0.78 (AES-192), and 0.67 (AES-256) of the by-16 path's time, and opens 0.88 to 0.90; from 512 B to 1536 B, seals 0.70 to 0.90 and opens 0.75 to 1.00. At 256 B, AES-128 took 1.04 both ways, and AES-192 and AES-256 0.85 to 0.96. This is the `fedora` gap `benchmarks/gaps.toml` records at 1350 B, where pyca/verified-garbage's API sealed AES-256 in 0.89 of rind's time: the kernel beats VG's code there too.
- `GhashTableAvx512::kernel_from` is set once at key setup. It is 512 bytes on family 1Ah and 2048 bytes otherwise. The by-16 theorem in `proofs/Rind/X86_64/AesGcmAvx512.lean` covers inputs below the table's threshold. The [VAES quest](/quest/m4/verified/aes-gcm-x86-vaes.md) owns the 512-bit kernel proof starting at 512 bytes on Zen 5.
- What remains is the measurement below, which needs a Zen 5 host; delete this quest once it confirms the cutoff, or move `kernel_from` to what it shows.

## Waiting

- Maintainer (PC): on `fedora` (Ryzen 9 9950X, Zen 5), time the shipped 512-byte cutoff against the base and aws-lc-rs, seal and open for AES-128, AES-192, and AES-256, from 256 to 2048 bytes (at least 384, 511, 512, 1024, 1350, and 1536), as #1139's interleaved timing did, or with those sizes in `rind-bench`'s `aes_gcm` target. Below 512 bytes head and base both run by-16, so also time the experimental 256-byte cutoff at 256, 384, and 511 bytes: the numbers above favor the kernel there for AES-192 and AES-256. Done when no size from 512 bytes is slower than the by-16 path by more than noise, and the cutoff moves per key size if the sub-512 timings show a consistent win. The cutoff covers all of AMD family 1Ah, but only the desktop 9950X was measured: if a mobile Zen 5 (Strix Point, Krackan, whose 512-bit datapath is double-pumped), Zen 5c, or a later family-1Ah core is available, time it too and narrow the gate if it loses.

## Related

- [VAES AES-GCM](/quest/m4/verified/aes-gcm-x86-vaes.md) - proves the kernels this chooses between
