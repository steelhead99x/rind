# [S] Collapse AArch64 per-family ABI axioms to one audited Sail axiom

## Goal

Collapse all per-family AArch64 ABI axioms (`aapcs64_call.*` in `proofs/Rind/Aarch64/Abi/<Family>.lean`, currently 19 after [#3176](https://github.com/kixel-ai/rind/pull/3176) dropped `vgp256` and `vgpbkdf2`) into **one** audited Sail axiom (`aapcs64_call`), shrinking the maintainer's AArch64 ABI axiom signing surface to a single axiom independently of x86_64 ABI unification.

Non-goals: collapsing x86_64 `sysv_x86_64_call.*` axioms (owned by [collapse-x86-64-abi-axioms](/quest/m1/foundations/collapse-x86-64-abi-axioms.md)), or weakening `#check_spec_boundary` satisfiability checks.

## Plan

Split from `retire-ct-compare-and-collapse-abi` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) because every AArch64 `*Binding.lean` file is already retired onto `Aapcs64` `CallDesc` over release words and no AArch64 `*_ffi` axiom remains—so AArch64 ABI collapse does not need to wait on x86_64's remaining bindings or 24 x86_64 `*_ffi` axioms.

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit):
- ✅ Collapse all audited ABI family axioms into one axiom per architecture once their families sit on `CallDesc` and audited ISA semantics (`Sail` on AArch64, `Kraken` on x86_64) (rejected: keeping ~42 separate per-family ABI axioms to sign).

- Once [PR #2779](https://github.com/kixel-ai/rind/pull/2779) (Sail's own Lean output) lands so every AArch64 family sits on `Aapcs64` `CallDesc` over audited Sail + release words, merge every `aapcs64_call.*` axiom in `proofs/Rind/Aarch64/Abi/<Family>.lean` into one single `aapcs64_call` axiom (keeping `#check_spec_boundary` satisfiability witnesses from `Aapcs64Possible.lean` / `VgWitness.lean` and keeping `admin/lean_dependencies.py` checking each call's concrete release words / Sail foundation).
- Delete the retired per-family names from `proofs/allowed-axioms.jsonl` and refresh `admin/ledger`.
- Validate with `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: https://github.com/kixel-ai/rind/pull/2779 lands on `main`, stating AArch64 calling rules over Sail's own output (`Trial.OnSail`). Check with `gh pr view 2779 --repo kixel-ai/rind --json state`.

## Related

- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - sibling x86_64 ABI collapse
- Shrinks the AArch64 ABI axiom surface shown on `/foundations` from 21 per-family axioms to a single collapsed axiom.
