# [S] Drop armv7's unsound AES-GCM Vec seal specialization

## Goal

Armv7's Lean AES-GCM API proofs do not claim `Ok` for `Vec` sealing past 32-bit `Vec::extend`'s `isize::MAX` capacity-overflow limit: `aes_gcm_seal_append_tag_vec` is dropped from armv7's copy of `AesGcmApi.lean`, relying on the generic `aes_gcm_seal_append_tag` theorem, with `proofs/README.md` updated to match.

Non-goal: changing AES-GCM's runtime message length limit.

## Plan

Found by the re-review of [kixel-ai/rind#1127](https://github.com/kixel-ai/rind/pull/1127) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `proofs/Rind/Core.lean:293-301` models `Vec::extend` as succeeding whenever `v.length + l.length <= Usize.max`, without tracking existing capacity or Rust's `isize::MAX` amortized-growth panic. `admin/prove:2788-2805` copies `AeadVec.lean` and `AesGcmApi.lean` (`aes_gcm_seal_append_tag_vec`) to `proofs/Rind/Armv7/`, where `Usize.max = 2^32 - 1` exceeds `isize::MAX = 2^31 - 1` and `check_gcm_lengths` (2^36 - 32) does not prevent a 32-bit capacity overflow panic.

Decided 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1390](https://github.com/kixel-ai/rind/issues/1390)): ✅ drop the `Vec` specialization (`aes_gcm_seal_append_tag_vec`) from armv7's copy, rely on generic `aes_gcm_seal_append_tag`, and update `proofs/README.md` (rejected: extending `Rind/Core.lean`'s `Vec` model with capacity and `isize::MAX` growth bounds across Lean proofs).

- Stop copying or exposing `aes_gcm_seal_append_tag_vec` (and any `AeadVec` theorem that relies on the 64-bit `Usize.max` `Vec::extend` bound on 32-bit) in `proofs/Rind/Armv7/` and `proofs/Rind/Armv7/Axioms.lean` (`admin/prove:2788-2805`).
- Keep the generic `aes_gcm_seal_append_tag` theorem on armv7 and document the omitted 32-bit `Vec` specialization in `proofs/README.md` (and check whether any other copied `Vec` API theorem on armv7 has the same 32-bit `isize::MAX` gap).
- Run `admin/prove lean` (and kernel replay) to verify the updated armv7 Lean proofs and axiom checks pass cleanly.

## Closes

- [#1390](https://github.com/kixel-ai/rind/issues/1390)
