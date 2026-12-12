# [S] Restore the AArch64 AES-192-GCM loop proofs for signed LDP offsets

## Goal

`admin/prove lean Rind.Aarch64.AesGcm8x192MainLoop` builds both loop proofs on main with the signed `ldpQ` model, keeping the functional and constant-time statements and their axiom checks.

## Plan

- [The Apple section PR](https://github.com/kixel-ai/rind/pull/1800) built these proofs before merging [the ML-KEM compression proofs](https://github.com/kixel-ai/rind/pull/1802) from main. The latter changed `ldpQ`'s offset from `Nat` to `Int` in `proofs/verified-garbage/RindIsa/AArch64.lean`. Neither the failing file nor its imports differ from main in the Apple PR.
- Reproduce with `nix develop .#prove --command admin/prove lean Rind.Aarch64.AesGcm8x192Loop`. At `proofs/Rind/Aarch64/AesGcm8x192Loop.lean:170`, symbolic execution stops at the first `ldpQ`. The goal still contains `0 % 16 = 0 ∧ -1024 ≤ 0` and `BitVec.ofInt 64 (0 + 16)`. The decryption loop fails the same way.
- Normalize literal signed offsets and the range and alignment checks in the symbolic execution proof. Preserve negative offsets for ML-KEM. Coordinate with [the full AES-192-GCM proof](https://github.com/kixel-ai/rind/pull/1811), which also edits the loop module.
