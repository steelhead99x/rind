# pyca/verified-garbage's proofs are vendored and checked by rind

## Goal

`rind` no longer treats `pyca/verified-garbage` (VG) as a trusted upstream: every VG assembly routine rind runs has its transitive Lean proof closure copied into `proofs/verified-garbage/` as reference code we own and check, built inside `proofs/`'s Lake workspace, audited by `admin/ledger` (zero `sorry`, `native_decide`, or unpinned axioms), and replayed through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`. Every VG claim in `proofs/Rind/<Arch>/Vg*.lean` is derived directly from those checked VG theorems rather than hand-restated axioms, so the correctness blog post rests only on established trusted upstreams (AWS `s2n-bignum`, `HACL*`/Vale, `mlkem-native`, `aws-lc-verification`, `fiat-crypto`) and proofs checked by rind's own kernel pipeline.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`):
- ✅ Stop treating VG as a trusted upstream; treat VG as an open-source reference to copy from, keeping VG's fast assembly and cosimulated ISA models while vendoring and checking VG's Lean proofs ourselves (rejected: keeping VG as a trusted upstream; migrating rind's own aarch64 Lean assembly proofs onto AWS `LNSym`; dropping VG routines or their checkmarks). Supersedes the 2026-11-12 ruling in [verified-garbage/README.md](/quest/m5/verified-garbage/README.md) against building VG's proofs and the 2026-11-18 ruling in [m4/verified/README.md](/quest/m2/verified/README.md) that grouped VG with trusted upstreams.
- ✅ Vendor VG's transitive Lean proof source closure directly into `proofs/verified-garbage/` in git and build it inside `proofs/`'s Lake workspace (rejected: checking VG's Lean proofs from a pinned checkout in a separate cached `prove.yml` job and committing only generated axioms).
- ✅ Keep this epic under `quest/m4/verified/` so it gates [correctness-announcement.md](/quest/m2/correctness-announcement.md) (superseded 2026-12-11, `/quest-plan`: promoted to `quest/m1/vg-proofs/` ahead of other proofs while remaining in `correctness-announcement.md`'s `## Required`).

The epic's own work, once both children land:
- Update `proofs/README.md`'s TCB & Axiom Ledger, `AUDIT.md`, `ALGORITHMS.md`, and `benchmarks/verified.toml` so they no longer describe VG as an external trusted upstream, and instead state that rind vendors and checks VG's Lean proofs directly through Lean's kernel, `nanoda_bin`, and `con-ron`, alongside hardware/SDE/QEMU cosimulation of its ISA models and spec bridges to rind/SymCrypt/s2n-bignum specs.
- Confirm `admin/ledger` rejects any hand-written `Vg*.lean` axiom outside the mechanically bridged FFI seam, and that `Vg*Ct.lean` introduces zero axioms.

## Related

- [rind runs pyca/verified-garbage's proven code wherever it is fastest](/quest/m5/verified-garbage/README.md) - owns the runtime VG code imports and cosimulation
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - owns the non-VG axiom generators
- [BAIF's curve25519-dalek Lean proofs are vendored and checked](/quest/m3/verified-armv7/baif-dalek-proofs.md) - applies the same copy-and-check bar to BAIF on cold tiers
