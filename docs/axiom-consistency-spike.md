# Should live ✓ axioms be bundled into one Lean structure?

**No-go: keep individual axioms, `#check_spec_boundary` satisfiability
witnesses, and signed foundations.** The December 2026 spike replaced the
six generated HOL Light axioms under today's live `✓` entries with fields
of one Lean `structure`, parameterized all 13 top-level theorems over it,
constructed a concrete Lean inhabitant proving the six specifications are
mutually consistent, and confirmed that the unfixed `copyrow` bound from
[kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) fails
instantiation under 64-bit `Usize` and an explicit AVX2 pin. Elaboration
and incremental replay costs barely moved. The approach still fails on
four grounds: abstracting `opaque` FFI symbols adds no mutual-consistency
power beyond checking each axiom's postcondition alone; dual-target import
collisions prevent one structure from covering future axioms that name
target-specific translated types; refactoring touches 431 pinned theorems
and breaks `proofs/copies.toml` sharing across targets; and moving axioms
out of `axiom` declarations breaks `admin/kernel-replay.lean`,
`admin/lean_dependencies.py`, `#check_witness`, and Rust-binding staleness
checks.

## What the spike built

Five benchmark entries carried a live `✓` at the time of the spike (`x25519-aarch64`,
`sha3-aarch64`, `sha3-x86-64`, `md5-any-architecture`, and
`sha3-portable`). The last two are pure Rust with zero custom axioms; the
first three reached six generated HOL Light axioms (then tracked in the
former foundation-sources table):

- `aarch64`: `curve25519_x25519_spec_generated`,
  `curve25519_x25519base_spec_generated`, `bignum_eq_spec_generated`,
  `sha3_keccak_f1600_spec_generated`, and
  `sha3_keccak_f1600_alt_spec_generated`
- `x86_64`: `sha3_keccak_f1600_spec_generated`

Two Lean constraints shaped the scratch prototype (kept throwaway under
`.tmp/`):

1. **Dual-target import collision.** Importing `Rind.Aarch64.Types` and
   `Rind.X86_64.Types` in one Lean module fails immediately:
   `environment already contains 'instDiscriminantErrorIsize' from Rind.X86_64.Types`.
   A single cross-target `structure LiveAxioms` compiled only because these
   six axioms happen to mention target-independent `Aeneas.Std` types
   (`Array`, `Slice`, `U64`, `Bool`), letting the structure abstract all
   six FFI function signatures as parameters. Any future `✓` axiom naming a
   target-specific translated type (such as `HaveAvx2`, `HaveSha3`, or a
   translated key struct) cannot be stated in one cross-target structure
   without abstracting those types too.
2. **Opaque FFI symbols cannot be inhabited directly.** Aeneas declares
   external assembly functions as `opaque` constants whose hidden body is
   `Result.fail Error.panic`, and `WP.spec` enforces total correctness
   (`WP.spec_fail ↔ False`). Because Lean cannot unfold an `opaque`
   constant, a `structure` referencing the concrete FFI symbols is
   uninhabitable without an axiom. `LiveAxioms` therefore abstracts the six
   functions as parameters, `LiveAxiomModel` packages six pure-Lean
   implementations (`natToU64x4 (rfcx25519 ...)`, `decide (wordsNat x = wordsNat y)`,
   and `keccak 24`) with a proof of `LiveAxioms`, and each target's proofs
   instantiate `LiveAxioms` at that target's concrete `opaque` symbols
   while filling the other target's slots with the pure model.

Lean and `admin/kernel-replay.lean` checked the concrete inhabitant
`liveAxiomModel` using only `[propext, Classical.choice, Quot.sound]`, and
checked a negative sanity control showing that an impossible 4-limb output
postcondition (`wordsNat r.val = 2^256`) yields `→ False`. All 13 top-level
theorems across `aarch64` X25519 (5 theorems), `aarch64` SHA-3 (4), and
`x86_64` SHA-3 (4) elaborated and replayed against `allowed-axioms.jsonl`
with all six live axioms removed, printing only
`[propext, Classical.choice, Quot.sound]`.

Because each of the six axioms constrains a distinct, abstracted function
symbol with no shared state or environment predicate, inhabiting
`LiveAxiomModel` proves nothing stronger than checking each axiom's
postcondition satisfiability on its own.

## Negative control: unfixed `copyrow` (`#2552`)

Before commit `0adcc20115b9c83fa655ef30fa08965b548fb23a` (#2562),
`CopyRowLinked` (`8c19bf6dbbb5cf151e3c1d85edc70ab7fd047448`, `0adcc2011~1`)
bounded each slice only by `8 * z.length < 2^64` and
`8 * table.length < 2^64`, while `copyRow.call`'s `entry` required the
16-byte stack frame to stay disjoint from `dest`. Reconstructing that
pre-fix axiom in the consistency-structure pattern produced three
kernel-replayed theorems (each using only
`[propext, Classical.choice, Quot.sound]`):

1. **Refutation under 64-bit `Usize` and an AVX2 pin.** Given
   `h64 : System.Platform.numBits = 64` and a structure field
   `avxPresent : ∃ token, avxCheck = .ok (some token)`, Lean proves
   `UnfixedCopyRowModel → False`. Choosing `z` of length `2^61 - 1` makes
   `dest` span `2^64 - 8` bytes, so either `sp` or `sp + 8` lands inside
   `dest`; `entry` is therefore empty and `Sound c` derives `False`.
   Without `h64`, Lean still cannot build an unconditional inhabitant
   because `System.Platform.getNumBits` is opaque and consistent with 64,
   but it cannot prove `¬ UnfixedCopyRowModel` unconditionally either
   because 32-bit `Usize` is also consistent with
   `System.Platform.numBits_eq`.
2. **Vacuity pitfall on feature-gated axioms.** Dropping `avxPresent`
   while abstracting `avxCheck` lets `avxCheck := .ok none` make
   `UnfixedCopyRowLinked` empty, **trivially inhabiting the broken `#2552`
   axiom** (`unfixed_copyrow_vacuous_inhabitant`). Preventing vacuous
   inhabitation for feature-gated ABI rules requires pinning every
   reachable CPU-feature combination—either forcing an exponential set of
   models or missing feature interactions.
3. **Positive control on fixed `copyrow`.** Switching to `main`'s `< 2^63`
   bounds (`Rind.X86_64.Generated.CopyRowLinked`), using `sysv.possible`
   and deterministic `VG.Exec` for call-free (`noIcall`) programs, yields a
   concrete inhabitant `fixed_copyrow_inhabitant` for any `HaveAvx2` token.

Rind's existing `#check_spec_boundary ... using possible` check
([`proofs/Rind/CallBoundary.lean`](../proofs/Rind/CallBoundary.lean))
already requires a `rind.abi.Possible` theorem for every `*Linked` calling
rule (`copyrow` included), and no rule is exempt. That blocks `#2552`-class
bugs without `avxPresent` vacuity traps, `numBits` hypotheses, or theorem
parameterization.

## Measurements

All timings ran on `azure-arm` (Linux 6.18.68 `aarch64`), base commit
`aedec7de6434f4828e8302435570dc25928735b8`, `s2n-bignum` base
`aa59eba476b9f08fd1f09b6db5ede656f2f48eb0`, and Lean `v4.36.0`. Each cell
below is one fresh process measured with GNU `time` (wall seconds / peak
RSS in KiB). Incremental `kernel-replay` runs used `--skip-replay` on
unchanged `Rind.*` imports while still auditing the full local import
closure; `replayed / total` lists the local modules checked in each run.

| Module(s) | Lines | `lean -o` s / KiB | Incremental replay s / KiB (replayed/total) |
| --- | ---: | ---: | ---: |
| `LiveAxioms` (structure + inhabitant) | 182 | 4.14 / 2802544 | 5.15 / 4775316 (1/9) |
| `CopyRowNegative` (`#2552` controls) | 339 | 5.00 / 4035156 | 7.06 / 6188568 (1/84) |
| `BaselineAarch64X25519` | 262 | 1.99 / 3280900 | 10.36 / 5272204 (1/71) |
| `Aarch64X25519` (parameterized) | 383 | 2.10 / 2873428 | 7.32 / 4844640 (2/53) |
| `BaselineAarch64Sha3` | 1339 | 11.00 / 3514772 | 28.27 / 7642512 (2/275, w/ X25519) |
| `Aarch64Sha3` (parameterized) | 1377 | 10.86 / 3531124 | 27.97 / 7225152 (3/253, w/ X25519) |
| `BaselineX86_64Sha3` | 1339 | 11.93 / 4860708 | 13.53 / 6941116 (1/393) |
| `X86_64Sha3` (parameterized) | 1369 | 11.67 / 4755608 | 12.72 / 6476100 (2/222) |

A full unskipped replay of `LiveAxioms` and its 8 local imports took
55.42 s / 5,546,620 KiB, dominated by `Rind.Keccak`'s `decide +kernel`.
Compile and incremental replay times are not the problem: the
parameterized modules stayed within noise of their baselines and slightly
reduced replay RSS where `Generated.S2n*` imports dropped out.

### Ergonomics and repository churn

- **Explicit parameter vs typeclass.** Passing `(ax : Aarch64LiveAxioms)`
  or `(ax : X86_64LiveAxioms)` explicitly works with Aeneas's `step*` for
  `@[step]` lemmas, but every intermediate theorem signature and explicit
  `step with ...` call must thread `ax`: 14 binders and 9 proof-body sites
  in `Aarch64X25519`, 14 binders and 33 sites in `Aarch64Sha3` (+85/−47
  lines), and 14 binders and 32 sites in `X86_64Sha3` (+77/−47 lines).
  Using a typeclass `[Aarch64LiveAxiomsTC]` also works with `step*`, but
  because the class carries no free type parameters, Lean 4.36 emits
  `linter.concreteInstances` (`The instance assumption [...] does not contain free variables`)
  on every declaration unless suppressed.
- **Repository-wide blast radius.** The spike found **431 pinned theorems**
  that depended on these six axioms in the former
  [AArch64](https://github.com/kixel-ai/rind/blob/0d5610b7f3305c4d2c1ddcb3ca79a0a083e7ffaf/proofs/Rind/Aarch64/Axioms.lean)
  and [x86_64](https://github.com/kixel-ai/rind/blob/0d5610b7f3305c4d2c1ddcb3ca79a0a083e7ffaf/proofs/Rind/X86_64/Axioms.lean)
  inventories. The `#print axioms` and `#bv_axioms` counts included
  299 on `aarch64` (`bignum_eq` 160, `sha3_keccak_f1600` 131,
  `sha3_keccak_f1600_alt` 131, `curve25519_x25519base` 20,
  `curve25519_x25519` 16) and 132 on `x86_64` (`sha3_keccak_f1600` 132).
  Because `bignum_eq` and `sha3_keccak_f1600` sit beneath ML-KEM, ML-DSA,
  X-Wing, NIST curves, Ed25519, RSA, and panic-freedom proofs, refactoring
  live `✓` axioms forces churn across non-`✓` families too. For scale,
  [the allowlist at the time](https://github.com/kixel-ai/rind/blob/0d5610b7f3305c4d2c1ddcb3ca79a0a083e7ffaf/proofs/allowed-axioms.jsonl)
  held 445 axioms across all five targets (194 `x86_64`, 132 `aarch64`, 86
  `armv7`, 22 `portable`, 11 `mcu`).
- **Collision with `proofs/copies.toml`.** `Sha3.lean`, `X25519.lean`, and
  `X25519Agreement.lean` are written once under `Rind/X86_64/` and
  projected to `Aarch64`, `Armv7`, and axiom-free `Portable` via
  [`proofs/copies.toml`](../proofs/copies.toml). Threading a `LiveAxioms`
  parameter either forks those proof modules per target or piles fragile
  regex edits into `copies.toml` to strip it on `Portable` and retarget it
  on `Armv7`.

## Compatibility with `kernel-replay` and the `✓` audit pipeline

Running [`admin/kernel-replay.lean`](../admin/kernel-replay.lean)
(`--dependencies`, `--roots`, `--describe`) and
[`admin/lean_dependencies.py`](../admin/lean_dependencies.py) on the
spike's compiled modules, together with `#check_witness`
([`proofs/Rind/HypothesisWitness.lean`](../proofs/Rind/HypothesisWitness.lean)),
exposed four pipeline incompatibilities:

1. **Open-assumption rejection of every live `✓` entry.** `statementOf` in
   `admin/kernel-replay.lean` records the `LiveAxioms` parameter as an
   unproven assumption (`{"assumption": "spike.LiveAxioms", "by": []}`).
   `open_assumptions` in `admin/lean_dependencies.py` rejects all three
   axiom-using `aarch64` X25519 theorems, all three `aarch64` SHA-3
   theorems, and all three `x86_64` SHA-3 theorems—and cascades to reject
   `x25519_public_key` (`open_assumptions: ["x25519Key"]`) because its key
   constructors (`x25519_generate`, `x25519_from_scalar`) are no longer
   closed. All three matched baselines produced `open_assumptions: {}`.
2. **Loss of axiom pins and Rust-binding staleness checks.** Moving axioms
   into `structure` fields turns them from `kind == "axiom"` into
   `kind == "definition"` (`inductInfo`). Top-level theorems print only
   `[propext, Classical.choice, Quot.sound]`, bypassing
   `proofs/allowed-axioms.jsonl` and `kernel-replay --check-unused`. In
   `Graph.record()`, `axiom` flips to `false` and the `"rust"` digest
   disappears, so `admin/lean_dependencies.py`'s `edited()` check no longer
   flags edits to the underlying Rust `asm!` wrappers. None of the records
   qualify for `CATEGORIES["generated-hol-axiom"]` (`axiom=True`,
   `lines ≤ 200` in [`admin/lean_foundations.py`](../admin/lean_foundations.py)),
   and even with only six axioms the target aliases already exceed 200
   lines (`Aarch64LiveAxioms`: 215 lines; `X86_64LiveAxioms`: 241 lines).
3. **Cross-algorithm and cross-target foundation contamination.** Because
   one structure bundles all six live axioms, `x86_64`'s
   `sha3_family_digest` jumps from 64 to 82 signed foundation declarations,
   pulling in `LiveAxioms`, `LiveAxiomModel`, `liveAxiomModel`,
   `keccakModel`, `natToU64x4`, and 13 X25519 / Montgomery-ladder
   definitions (`Rind.HolX25519`, `Rind.Spec.X25519`, `Rind.Spec.Bytes`).
   Likewise, `aarch64`'s `sha3_family_digest` grows from 54 to 71
   foundations (adding X25519 FFI bindings and specs) and `aarch64`'s
   `x25519_agree` grows from 51 to 59 foundations (adding Keccak FFI
   bindings and specs). Adding any new `✓` axiom to the shared structure
   would invalidate signed foundation hashes on unrelated algorithms.
4. **`#check_witness` refuses the bundled hypothesis.** `hypotheses_of%`
   quantifies existentially over `(ax : Aarch64LiveAxioms)`. A witness
   theorem cannot inhabit `Aarch64LiveAxioms` over concrete `opaque` FFI
   symbols without an axiom, and taking `ax` as a witness premise is
   rejected by `outsideFact`:
   `expected an outside return fact at spike.LiveAxioms ...`.

## What would change the decision

Keep individual axioms, `#check_spec_boundary ... using possible`,
`admin/hol-axioms`, `proofs/allowed-axioms.jsonl`, and hash-pinned
foundations. If non-ABI generated or quoted axioms ever need a mechanical
sanity check that their postconditions are satisfiable (ruling out
impossible output bounds without changing any theorem signature), emit a
standalone offline theorem beside each axiom proving `∃ f, AxiomSpec f`
with zero custom axioms—leaving the `axiom` declaration and the audit
pipeline untouched.

Revisit bundling axioms into a parameterized structure only if a future
set of live `✓` axioms shares cross-axiom state or coupled environment
constraints (where per-axiom satisfiability no longer implies joint
consistency) and the audit pipeline (`admin/kernel-replay.lean`,
`admin/lean_dependencies.py`, `#check_witness`, and `admin/hol-axioms`) is
first redesigned to track structure fields as rust-bound assumptions.
