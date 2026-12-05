# [S] admin/vg-binding and vg-print verify Prog terms, citations, and direct VG roots

## Goal

Rind's verified-garbage binding checks reject (1) any `Vg*Ct.lean` leakage axiom whose statement's `Prog` constant disagrees with `PrintMain.lean`'s byte-checked registration for its routine, (2) any citation pointing to a declaration other than that routine's own upstream registration, and (3) any `admin/import-vg` root directly called by rind that lacks its own binding (even if another bound routine calls it transitively), each backed by a negative test.

## Plan

Found by the re-reviews of [kixel-ai/rind#931](https://github.com/kixel-ai/rind/pull/931) and [kixel-ai/rind#1041](https://github.com/kixel-ai/rind/pull/1041) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). Verified on `main`:
- `admin/vg-binding:176-193` extracts only `(name, file, docstring)` by regex and never checks the `Cosim.Progs.*` / `Cosim.ProgsX86_64.*` `Prog` constant in `Vg*Ct.lean`'s axiom type against `proofs/verified-garbage/Cosim/PrintMain.lean`'s hand-written `(symbol, Prog)` lists (`aarch64Routines` and `x86_64Routines`, which includes `x86_64MlKemRoutines` and `vg_ecdh_p256_ifma`), so swapping seal and open `Prog` terms passes every check.
- `admin/vg-binding:211-219, 267-284` checks only that `#L<n>` lands near any declaration in the linked file and checks `short in t` against the entire file text (skipping variant tags for single-routine axioms), so citing P-384's `verifyHashContract` in `VgP384.lean` for `vg_p256_verify_spec` would pass.
- `admin/vg-binding:288-309` computes transitive reachability `reach(covered)` over VG's call graph without checking `admin/import-vg`'s `ROOTS` directly, so deleting `VgSha512.lean`'s binding for directly called `vg_sha512_compress_sha512` still passes via `VgPbkdf2.lean`.

Route:
- Have `vg-print` (or a Lean metaprogram invoked by `admin/vg-binding` / `admin/prove`) inspect each `Vg*Ct.lean` leakage axiom from the compiled Lean environment, extract the `Prog` constant from its statement, and check the `(symbol, Prog)` pair against `PrintMain.lean`'s byte-checked `aarch64Routines`/`x86_64Routines` (each target's full list, which `main` prints) (or generate those lists from an independent mapping rather than deriving both sides from the docstring).
- Tighten `admin/vg-binding`'s citation check to match each cited declaration against that specific routine's upstream registration rather than any declaration in the file.
- Require a direct binding for every `admin/import-vg` root that rind calls directly, applying transitive coverage only to internal dependencies.
- Add distinct negative tests verifying that swapped `Prog` terms, an unrelated citation in a valid file, and transitive-only coverage of a direct root all fail the check, then run `admin/vg-binding` and `just ci`.

## Closes

- [#1391](https://github.com/kixel-ai/rind/issues/1391)
