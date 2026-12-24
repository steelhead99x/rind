# [S] Link only the key's cipher into aead::Sealer

## Goal

A program that seals in pieces with `aead::Sealer` links only the sealing code of the algorithms it names, as one that calls `aead::Key`'s one-shot `seal` and `open` already does. Found in [kixel-ai/rind#1847](https://github.com/kixel-ai/rind/pull/1847): `Sealer::new` matches on the key's `Inner` and calls `GcmSealer::new` and `ChaCha20Poly1305Sealer::new` directly, and `update` and `finish` match on the sealer's variant, so a ChaCha20-Poly1305-only program that uses `Sealer` also links AES-CTR and GHASH (every x86_64 kernel tier), and an AES-GCM-only one links ChaCha20 and Poly1305.

Non-goals: changing `Sealer`'s public API, or `Key`'s one-shot paths.

## Plan

- Reach each cipher's sealer through the fn-pointer table `Algorithm::expand` already picks: add a `sealer` entry to `aead::Ops<C>` that starts the cipher's sealer, and have that sealer carry its own `&'static` table of `update` and `finish` (each matching only its own variant, with an unreachable arm for the other), so no function that both ciphers share names either cipher's code.
- `Ops` and `Expanded::expand` are quoted in `proofs/Rind/X86_64/AeadDispatch.lean` (and its aarch64, armv7, and MCU copies), so update the quotes and the dispatch model in the same PR, and check with `admin/prove lean --changed`.
- Measure: sum `rind::` symbol sizes (`nm --defined-only -S -C`) in a release build of a fixture that seals ChaCha20-Poly1305 in pieces, before and after, with `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`; keep the change only if the AES code drops out, and check `aead_sealer`'s rows lose no time to the indirect calls.
