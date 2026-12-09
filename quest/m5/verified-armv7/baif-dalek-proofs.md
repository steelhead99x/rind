# [L] BAIF's curve25519-dalek Lean proofs are vendored and checked

## Goal

`rind` no longer trusts Beneficial AI Foundation's (BAIF's) CI for the `curve25519-dalek` serial-backend proofs used on `armv7` (and planned for `portable`): the transitive Lean proof closure for the twelve functions `proofs/Rind/Armv7/Dalek.lean` relies on is reproduced into `proofs/curve25519-dalek/` by `admin/import-dalek`, built and replayed by `admin/prove` through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`, and audited by `admin/ledger` (zero `sorry` or `native_decide`, with BAIF's own `alloc`/`subtle`/`zeroize` axioms explicitly pinned and listed in the TCB ledger). `admin/prove dalek` compares the crates.io `curve25519-dalek` release against the exact translated definitions and toolchain consumed by those vendored proofs, and `Rind/Armv7/Dalek.lean` (plus future portable X25519/Ed25519 proofs) derives its contracts directly from the checked vendored theorems.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ treat BAIF the same way as VG (copy its proofs as open-source reference code and check them ourselves, placed in `quest/m5/verified-armv7/` since BAIF is used only on cold tiers `armv7` and `portable`, not on the hot tiers `m4/verified` covers) (rejected: keeping BAIF as a generated-axiom upstream trusting BAIF's CI). This quest is the sole owner of replacing BAIF's twelve hand-restated axioms in `Rind/Armv7/Dalek.lean` (removed from `axiom-generation/lean-sources.md` to avoid duplicate migration).

- **Single importer ownership (`admin/import-dalek`):** `admin/import-dalek` checks its entire destination tree (`proofs/curve25519-dalek/`), including non-Lean files, and deletes anything unreached. Extend `admin/import-dalek` (no manual copying) to reproduce both the spec and proof closures for the twelve functions in `Rind/Armv7/Dalek.lean` (`MontgomeryPoint::{mul_clamped, mul_base_clamped}`, `CompressedEdwardsY::decompress`, `EdwardsPoint::{compress, neg, mul_base, vartime_double_scalar_mul_basepoint}`, and `Scalar::{from_bytes_mod_order, from_bytes_mod_order_wide, from_canonical_bytes, mul, add}`), plus any hashed, reviewed local patch list and `RIND.md`, so `admin/import-dalek --check` and `admin/regenerate` verify the entire tree deterministically.
- **Exact definition equivalence between proofs and crates.io release:** BAIF's fork pins an older Aeneas/Lean release (`AENEAS_VERSION.txt`) than `proofs/lean-toolchain` (`v4.36.0`). Whichever toolchain route is chosen, the definitions compiled by the vendored proofs and the definitions compared against crates.io `curve25519-dalek` by `admin/prove dalek` (`admin/dalek-closure`) must be identical:
  - **Preferred route (port onto `proofs/`'s Lean 4.36 + Aeneas toolchain, matching `proofs/elliptic-curve/`):** re-target `admin/prove dalek` and `admin/dalek-closure` to translate the crates.io `curve25519-dalek` release with `proofs/`'s own Aeneas pin and compare every reached definition directly against the vendored `proofs/curve25519-dalek/` copy (never against upstream's old `AENEAS_VERSION.txt` translation), recording any local adaptations in `admin/import-dalek`'s reviewed patch list. `Rind/Armv7/Dalek.lean` then imports or bridges the checked theorems directly in `proofs/`'s Lake workspace, replayed by `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`.
  - **Fallback route (if Aeneas output divergence makes direct porting disproportionately large):** keep BAIF's unchanged vendored translation and pinned toolchain for *both* the vendored proof check (in a dedicated cached `prove.yml` job using `result_key` over all check inputs, replayed through external kernels) and `admin/dalek-closure`, generating the `Rind/Armv7/Generated/` bridge axioms from that checked environment, and document the trade-off in `proofs/README.md`.
- **Audit BAIF's own axioms:** BAIF's proofs rest on axioms for `alloc`, `subtle`, and `zeroize` helpers that `curve25519-dalek` calls. Pin every one of those axioms via `#guard_msgs` and list them explicitly in `admin/ledger` and `proofs/README.md`'s TCB & Axiom Ledger (replacing any that Aeneas's stdlib now translates with concrete definitions where straightforward).
- **Docs:** Update `proofs/README.md`, `ALGORITHMS.md`, `AUDIT.md`, and `benchmarks/verified.toml`'s `armv7` X25519 and Ed25519 entries to state that rind vendors and checks the dalek proof closure itself.

## Required

- [Independent external Lean kernels re-check every proof](/quest/m2/confidence/external-lean-kernels.md) - replays the vendored dalek proofs through `nanoda_bin` and `con-ron`
- [Axioms restating Lean theorems are generated from them](/quest/m4/verified/axiom-generation/lean-sources.md) - establishes the shared `Rind/<Arch>/Generated/` layout if the fallback bridge route is used

## Related

- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m4/verified/vg-proofs/README.md) - sibling epic applying the same copy-and-check bar to VG on hot tiers
- [X25519 on the portable backend](/quest/m5/verified/x25519-portable.md) - consumes these checked dalek proofs on 64-bit and 32-bit portable targets
- [Ed25519 on the portable backend](/quest/m5/verified/ed25519-portable.md) - consumes these checked dalek proofs on 64-bit and 32-bit portable targets
