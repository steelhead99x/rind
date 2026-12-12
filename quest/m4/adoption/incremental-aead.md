# [M] Incremental AEAD sealing

## Goal

`aead::Sealer` seals one AES-GCM or ChaCha20-Poly1305 message in pieces of any length as its plaintext arrives, for messages too large to buffer (such as one MLS message to a very large group, streamed from the network). The pieces in order, then the tag, are byte-identical to a one-shot seal of the joined plaintext, for every split.

Non-goal: incremental opening, which hands out plaintext before the tag is verified (one branch on it is a timing or oracle leak), and which no consumer needs. Also out of scope: segmented streaming formats (libsodium secretstream, Tink, age STREAM), and incremental use of `RandomizedNonceKey` or the WebCrypto AES-GCM key.

## Plan

Decided with the maintainer on 2026-12-08 (`/quest-plan`), from user feedback: ✅ incremental sealing over one message, as a normal API with no `danger` module, since sealing releases nothing unauthenticated (rejected: an `aead::danger::UnverifiedOpener` beside it, first chosen and then dropped the same day because opening is the unsafe half and the requester needs only sealing; a segmented streaming format; dropping it).

Shape:

- `Sealer::new(&key, nonce, aad)` takes an `aead::Key` (AES-128-GCM, AES-192-GCM, AES-256-GCM, or ChaCha20-Poly1305) with its whole AAD up front, and the nonce moves in, as one-shot sealing takes it. `update(&mut self, in_out: &mut [u8]) -> Result<(), Error>` encrypts in place, and `finish(self) -> Tag`.
- `update` takes any length, including 0, 1, and lengths that are not multiples of 16 or 64. The state keeps the partial GHASH or Poly1305 block and the unused keystream between calls, and pads only the final partial block in `finish`. Once the running total would pass the one-shot limit (2^36 - 32 bytes for AES-GCM, 2^38 - 64 for ChaCha20-Poly1305), `update` fails with `Error::WrongLength` and leaves that piece unchanged.
- The state holds keyed values (GHASH's key and accumulator, the expanded AES key's counter state, and Poly1305's one-time key), so it wipes on drop through `low::zeroise`.
- `aead.rs` already has a private `Sealer<C: Cipher>` behind `Inner`; rename it (for example to `Expanded<C>`) so the public name is free.

Kernels: rind's fastest AEAD kernels (Vale's and verified-garbage's AES-GCM, VG's IFMA ChaCha20-Poly1305, and the interleaved aws-lc copies in `rind/src/low/x86_64/`) take a whole message and finalize the tag in one call, and the proven ones cannot be split without voiding their proofs. Build the sealer from the resumable pieces instead: each backend's `Ghash` and AES-CTR (as x86_64's `composed` path in `rind/src/low/x86_64/aes_gcm.rs` already pairs them), and separate ChaCha20 and Poly1305 passes. Leave the one-shot paths untouched, and benchmark the sealer against one-shot sealing at piece sizes from 16 bytes to 64 KiB, reporting the gap.

Tests: differential against aws-lc-rs's one-shot seal at random lengths and splits, with empty pieces, splits at block boundaries plus or minus 1, and an empty message, so the output matches byte for byte and opens with the one-shot open; Wycheproof's AES-GCM and ChaCha20-Poly1305 vectors sealed in random splits; a fuzz target with fuzzer-chosen split points, as `fuzz/fuzzer/sha2.rs`'s chunked updates do; and ctgrind for the sealer. `MIGRATING.md` notes that aws-lc-rs has no equivalent.
