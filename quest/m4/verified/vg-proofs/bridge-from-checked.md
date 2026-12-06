# [L] Bridge VG claims directly from checked vendored theorems

## Goal

Every leakage claim in `proofs/Rind/<Arch>/Vg*Ct.lean` is an ordinary Lean theorem proved directly from the vendored, checked VG `Verified` / `VerifiedScrubbed` artifacts in `proofs/verified-garbage/` (zero axioms for VG constant-time contracts), and every functional claim in `proofs/Rind/<Arch>/Vg*.lean` (including any additional VG restatements that land before this quest) is derived from a mechanically generated FFI-wrapper bridge axiom emitted directly from VG's checked `Verified` artifact terms in the same Lean environment, with `vg-print` and `admin/vg-bytes` binding every bridged artifact's exact `Prog` to rind's compiled ELF bytes. `admin/ledger` rejects any hand-written axiom in `Vg*.lean` outside `proofs/Rind/<Arch>/Generated/`, backed by negative tests.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ bridge VG claims directly from our checked vendored VG theorems rather than leaving VG's axioms (currently 46 functional and 12 constant-time across `Vg*.lean`) hand-restated under `admin/vg-binding`'s citation checks alone (rejected: keeping VG's axioms hand-written).

- **Zero axioms for `Vg*Ct.lean`:** Because `Rind/X86_64/VgMlKem768Ct.lean`, `Rind/Aarch64/VgChaCha20Poly1305Ct.lean`, and any future VG leakage modules (from `/quest/m2/verified-garbage/leakage-contracts.md`, `/quest/m2/verified-garbage/leakage-contracts-remaining.md`, and `/quest/m4/verified/vg-aes-gcm-aarch64.md`) state `VG.ConstantTime` purely over VG's own `Prog` and `Contract` types with no Aeneas FFI seam, replace each `axiom` with a `theorem` proved directly from the vendored VG artifact's `Verified` proof term. Bind each theorem's `Prog` directly to the artifact's `Prog` that `vg-print` / `admin/vg-bytes` checks against rind's compiled ELF bytes (closing the non-injective printer gap noted in `VgMlKem768Ct.lean:40-43`).
- **Generated FFI bridge and byte-checked `Prog` binding for functional `Vg*.lean` contracts:** Follow [axiom-generation/lean-sources.md](/quest/m4/verified/axiom-generation/lean-sources.md)'s pattern for rind's own Lean assembly proofs:
  - A Lean metaprogram reads each checked VG `Verified` artifact theorem in the same environment and emits the raw FFI-bridge axiom into `proofs/Rind/<Arch>/Generated/Vg*.lean` connecting the opaque Aeneas Rust wrapper to that artifact's exact `Contract` (verifying argument registers/pointers from the Rust wrapper's `extern` call).
  - Extend `vg-print` (`proofs/verified-garbage/Cosim/PrintMain.lean`) to emit the exact artifact `Prog` used by **every** functional VG bridge (not only leakage proofs), and fail `admin/vg-bytes` if any bridged routine's `Prog` is missing from `vg-print` or differs from rind's compiled ELF bytes.
  - Each existing `@[step]` lemma in `proofs/Rind/<Arch>/Vg*.lean` becomes a Lean `theorem` proved from the generated bridge axiom, so downstream proofs need no rewrite. This includes converting any hand-restated VG axioms that landed before this quest (for example from `/quest/m4/verified/aes-gcm-x86-vaes.md` or `/quest/m4/verified/vg-aes-gcm-aarch64.md`).
  - Because `Rind/Vg*.lean` proves VG's crypto specs equal to `Rind/Spec.lean` / SymCrypt / s2n-bignum specs (with `vg-aes-gcm-aarch64.md` supplying the remaining aarch64 AES-GCM spec bridge and `LazyVgKey::get` model; `Rind/X86_64/VgAesModes.lean` states x86_64 AES-CTR's and AES-CBC decryption's contracts in FIPS 197's terms and trusts VG's AES to be that cipher, a bridge this quest proves too), the end-to-end theorem rests only on the checked VG proof, the audited FFI bridge generator, VG's cosimulated ISA model, and rind's own specs.
- **Ledger and negative tests:** Move `Vg*.lean` in `admin/ledger` from the hand-restated VG group to the generated-bridge group under `Rind/<Arch>/Generated/` (and delete the `Vg*Ct.lean` axiom entries), update `Rind/<Arch>/Axioms.lean` `#guard_msgs` pins, and add negative tests confirming that hand-editing a generated VG bridge axiom, omitting or swapping an artifact's `Prog` in `vg-print`, or introducing a new hand-written `Vg*.lean` axiom fails `admin/prove`.
- **Retire superseded parts of `admin/vg-binding`:** Simplify `admin/vg-binding` once Lean itself checks every theorem-to-contract and theorem-to-`Prog` link, keeping only the check that every vendored `rind/src/low/<arch>/vg/vg_*.rs` root is covered by a bridged artifact or listed in `UNCOVERED`.

## Required

- [Vendor and check VG proofs](/quest/m4/verified/vg-proofs/vendor-and-check.md) - provides the checked VG `Verified` artifacts in `proofs/`'s Lake workspace
- [Axioms restating Lean theorems are generated from them](/quest/m4/verified/axiom-generation/lean-sources.md) - establishes the `Rind/<Arch>/Generated/` layout and Lean-to-wrapper bridge metaprogram
- [pyca/verified-garbage's aarch64 AES-GCM: constant time and the spec bridge](/quest/m4/verified/vg-aes-gcm-aarch64.md) - proves VG-to-rind AES-GCM spec equivalence and models `LazyVgKey::get` before converting `Rind/Aarch64/VgAesGcm.lean`'s three axioms

## Related

- [rind imports pyca/verified-garbage's leakage contracts](/quest/m2/verified-garbage/leakage-contracts.md) - additional VG leakage contracts that land as direct theorems once this lands
- [Remaining pyca/verified-garbage routines gain Lean leakage contracts](/quest/m2/verified-garbage/leakage-contracts-remaining.md) - remaining VG leakage contracts that land as direct theorems once this lands
- [AES-GCM on x86_64 with VAES is proven](/quest/m4/verified/aes-gcm-x86-vaes.md) - Zen 5 VG AES-GCM bindings converted or authored through this bridge
- [Imported theorems' axioms are generated, not hand-restated](/quest/m4/verified/axiom-generation/README.md) - sibling epic for non-VG sources
