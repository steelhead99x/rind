# Cut cold-tier, MCU, Windows-proof, AES-192-GCM, and external-kernel bloat

## Goal

Shrink rind's trusted computing base, Lean proof tree, CI surface, and upstream fork count by deleting non-core platforms, bespoke cold-tier assembly, and premature verification machinery while keeping hot-tier `x86_64` and `aarch64` formal verification intact:

- Done in [kixel-ai/rind#3126](https://github.com/kixel-ai/rind/pull/3126): route `armv7` to the `portable` backend, rehome shared Lean proof sources out of `proofs/Rind/Armv7/`, delete `rind/src/low/arm/`, armv7-only proofs, `proofs/hol-light/armv7/`, and `thirdparty/s2n-bignum/aarch32/`, and make 32-bit ARM (`armv7`, `armv7-linux-androideabi`, `arm-linux-androideabi`) build-only in CI (removing the Raspberry Pi runner dependency while keeping 32-bit ARM `armv6` `ctgrind` and 64-bit `aarch64-linux-android` runtime testing).
- Drop ESP32-S3 / Xtensa custom crypto routines and Xtensa-only proofs while refusing `target_arch = "xtensa"` at compile time (preventing esp-LLVM's secret-dependent `u64` carry branch) and preserving general 32-bit portable proofs.
- Drop native Windows Charon/Aeneas proof forks (`kixel-ai/charon`, `kixel-ai/aeneas`) and `admin/windows-shell`.
- Keep AES-192 APIs for `rind-aws-lc-rs` parity while extracting shared AES/GHASH lemmas and deleting the hand-maintained aarch64 8-way AES-192-GCM assembly and 192-only Lean proof modules, then delete the ten AArch64 `Rind.AArch64.Instr` forms left unused by `RindIsa`.
- Retire `con-leche`, the `kixel-ai/nanoda` external-kernel fork, and all their CI/site dependents.
- Consolidate the 116k-LOC `admin/` tooling tree after the VG cuts land ([prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), un-vendor the 3.03M-LOC `thirdparty/s2n-bignum/` mirror into `admin/upstream` + a minimal patch overlay ([unvendor-s2n-bignum](/quest/m0/scope-diet/unvendor-s2n-bignum.md)), and prune post-`armv7` dead leftovers (prune-post-armv7-leftovers).

Non-goals: weakening hot-tier `x86_64` or `aarch64` Lean proofs, dropping `verified-garbage` high-win hot-tier routines (handled by [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md)), removing Argon2id or SLH-DSA (already done in [kixel-ai/rind#3019](https://github.com/kixel-ai/rind/pull/3019) and [kixel-ai/rind#3020](https://github.com/kixel-ai/rind/pull/3020)), or dropping any of the eight published adapters.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit):

- ✅ Keep rind's full hot-tier formal-verification strategy (`x86_64` and `aarch64`), while pruning cold tiers, non-core algorithms, and premature tooling, fixing `README.md` immediately, and gating post-foundation proof expansion on maintainer foundation signing first (rejected: pivoting away from formal verification to a 1.0 release without proofs; deleting `verified-garbage` hot-tier wins wholesale; leaving the quest tree unchanged).
- ✅ Cut `armv7` assembly + custom AArch32 HOL Light model (route `armv7` to `portable`, make 32-bit ARM build-only in CI while keeping 64-bit `aarch64-linux-android` runtime tests and `armv6` `ctgrind`, drop `armv7-bench-pi` and the Raspberry Pi runner dependency), drop ESP32-S3/Xtensa-only custom code and proofs (refusing `target_arch = "xtensa"` at compile time while keeping shared 32-bit portable routines and proofs), drop Windows Charon/Aeneas forks, and delete `m3` cold-tier proof quests (rejected: keeping `armv7` assembly or Xtensa split-sum Poly1305; keeping the Raspberry Pi runner for portable armv7 runtime tests).
- ✅ Rely on [kixel-ai/rind#3019](https://github.com/kixel-ai/rind/pull/3019) (Argon2id) and [kixel-ai/rind#3020](https://github.com/kixel-ai/rind/pull/3020) (SLH-DSA, landed), keep AES-192 APIs for `rind-aws-lc-rs` parity while cutting aarch64's hand-maintained 8-way AES-192-GCM assembly and proofs, retire `con-leche` and the `kixel-ai/nanoda` fork until foundations are signed, and keep all eight adapters (rejected: removing AES-192 from `rind` and diverging from `aws-lc-rs`; pruning adapters beyond `rustls`/`ring`/`aws-lc-rs`).

The children are independent and can land in parallel.
