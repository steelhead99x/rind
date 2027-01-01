# Should aarch64 Keccak-f[1600] move from HOL Light to ArmPilot Sail?

> The rules this compares under are December 2026's. Since [#3224](https://github.com/kixel-ai/rind/pull/3224) a proof
> over `ArmPilot` keeps its `✓` with footnotes ¹ and ³ rather than falling to `?`, and upstream's CI, not
> rind, replays the HOL Light proofs. The cost and maintenance findings still hold.

**No-go for replacing HOL Light now: keep locally replayed `s2n-bignum`
HOL Light axioms for `sha3-aarch64`, and revisit only after the three
Sail conditions hold if retiring HOL Light from `aarch64` becomes
worthwhile.** The December 2026 throwaway spike proved both AArch64
single-lane Keccak-f[1600] routines (`sha3_keccak_f1600` and
`sha3_keccak_f1600_alt`) directly in Lean over `ArmPilot`, connected the
scalar proof to the exact Rust wrapper specification through
`aapcs64.CallDesc` with zero HOL Light axioms and zero `bv_decide`
certificates, and replayed the entire 4,505-line prototype through
[`admin/kernel-replay.lean`](../admin/kernel-replay.lean). Technically the
proof works well—a degree-2 symbolic algebra eliminates `bv_decide` and
`cake_lpr` completely, compiles in 54.0 s across four modules, and
replays incrementally in 72.4 s. Replacing HOL Light still fails the TCB
and maintenance bar today on five grounds: it would demote a live `✓`
(`sha3-aarch64`, 0 blockers) to `?` (12 blockers, like `sha1-aarch64`);
it trades two locally replayed `generated-hol-axiom`s for a
`minimal-abi-axiom` and Sail's trusted ABI/runtime surface rather than
eliminating axioms; `ArmPilot` lacks one instruction (`ld1r`) required by
`sha3_keccak_f1600_alt` and `admin/aarch64-words` only extracts Linux
objects while `sha3_keccak_f1600_alt` is Apple-only; upstream
`s2n-bignum` already proves both functional correctness and constant-time
safety (`_SUBROUTINE_SAFE`) in 841 lines vs 4,505+ lines of Rind-owned
Lean; and 106 other `aarch64` HOL Light axioms (including multi-lane
`keccak2`/`keccak4`) plus `sha3-x86-64` remain on HOL Light anyway.

## What the spike built

On `aarch64`, `rind/src/low/aarch64/sha3_keccak_f1600_mux.rs` dispatches
single-lane Keccak-f[1600] on `HaveSha3::check_fast()` between two
`s2n-bignum` routines: scalar `sha3_keccak_f1600` (288 instruction words,
287 inline plus trailing `ret`) and ARMv8.4-A SHA3 `sha3_keccak_f1600_alt`
(107 words, 106 inline plus trailing `ret`). Because Aeneas abstracts
`HaveSha3::check_fast()`, `proofs/Rind/Aarch64/S2nSha3.lean` must prove
both paths to remove HOL Light from `sha3-aarch64`.

The throwaway prototype (kept under gitignored `.tmp/`, never landed into
`proofs/`) comprised six Lean modules:

1. **`KeccakQuad` (250 lines).** Defines a canonical degree-2 algebraic
   normal form over the 25 input lanes plus the round constant: `Lin`
   (sorted deduplicated XOR lists of `(laneIdx, rot)` atoms) and `Quad`
   (`c ^^^ (~~~a &&& b)`). Proves soundness (`evalQuad_xor`,
   `evalQuad_bic`, `evalQuad_rot`, and `eval_specRoundQuad`) against
   `rind.spec.keccakRound`. Because every Keccak round is linear in θ/ρ/π
   and degree-2 (`c ^^^ (~~~a &&& b)`) in χ/ι, symbolic execution normalizes
   arbitrary XOR reassociations, `bic`/`bcax` operand orders, and deferred
   rotations directly to `specRoundQuad` without invoking a SAT solver.
2. **`KeccakScalar` (2,349 lines).** Proves `sha3_keccak_f1600` directly
   over unmodified `ArmPilot` for all 287 inline words and all 288
   subroutine words (matching `thirdparty/s2n-bignum/arm/proofs/sha3_keccak_f1600.ml`
   word for word). Three `decide +kernel` symbolic checks cover `initWords`
   (107 words), `loopWords` (112 words), and `finalRotWords` (23 words), with
   prologue/epilogue and loop induction composing them into
   `contract_inline`, `contract_subroutine`, `constant_time_inline`, and
   `constant_time_subroutine`. `contract_inline` (used by the Rust bridge)
   proves `rind.spec.keccak 24`, while `contract_subroutine` additionally
   states equivalence to SymCrypt's `Spec.SHA3.KECCAK_f`; both preserve
   `sp`, `x18`–`x30`, `z`, `vl`, `dit`, and all memory outside `[x0, 200)`
   and `[sp - 128, 128)`, and establish fixed public fetch and data
   address traces.
3. **`KeccakAlt` (1,634 lines).** Proves `sha3_keccak_f1600_alt` (all 106
   inline words matching `thirdparty/s2n-bignum/arm/proofs/sha3_keccak_f1600_alt.ml`'s
   first 106 of 107 words, word 106 being `ret`) over `ArmPilot` extended
   with its single missing instruction (`ld1r`, below). Proves
   `contract_alt_inline` (against both `rind.spec.keccak 24` and
   `Spec.SHA3.KECCAK_f`, plus `sp`, `x18`–`x30`, `d8`–`d15`, `vl`, `dit`,
   and memory outside `[x0, 200)` and `[sp - 64, 64)`) and `constant_time_alt_inline`, again with zero
   `bv_decide` certificates.
4. **`KeccakBridge` (272 lines).** Builds `aapcs64.CallDesc (Std.Array U64 25#usize)`
   (`sha3CallDesc`, `sha3InlineCall`) for `low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600`,
   proves entry/return satisfiability (`sha3InlineCall_possible : Possible (sha3InlineCall a rc)`
   via `CallDesc.possible`), declares a scratch `minimal-abi-axiom`
   `aapcs64_call.sha3_spike` over `Sha3Linked`, and proves
   `sha3_keccak_f1600_spec_sail` with the exact signature of
   `rind.aarch64.sha3_keccak_f1600_spec`.
   - `#print axioms` on `sha3_keccak_f1600_spec_sail` reports only
     `[propext, Classical.choice, Quot.sound, spike.keccakBridge.aapcs64_call.sha3_spike]`—zero
     HOL Light axioms.
   - `#print axioms` on `contract_subroutine`, `constant_time_inline`,
     `contract_alt_inline`, `constant_time_alt_inline`, and
     `sha3InlineCall_possible` reports only `[propext, Classical.choice, Quot.sound]`.
   - **Negative controls.** Three `decide +kernel` theorems flip bit 10
     (`^ 0x400`) of a verified rotation instruction in each routine and
     prove that the mutated block still decodes and symbolically executes
     to completion (`some st`) while failing the `specRoundQuad` equality
     check: scalar word 36 (`initWords[13]`, `0xcac0ff5b` → `0xcac0fb5b`,
     `eor` ROR `#63` → `#62`, `neg_control_scalar_init_mutated`), scalar
     word 130 (`loopWords[0]`, `0xcacbd1e0` → `0xcacbd5e0`, `eor` ROR
     `#52` → `#53`, `neg_control_scalar_loop_mutated`), and alt word 35
     (`loopPre40[16]`, `0xce9d0840` → `0xce9d0c40`, `xar` `#2` → `#3`,
     `neg_control_alt_xar_mutated`).
5. **`bv_decide` comparison benchmarks.** `KeccakBvSplit` (70 lines)
   checks 9 stage-split bit-vector goals (θ `eor3`+`rax1`, five `xar` ρ/π
   rotations, `bcax` χ, `bcax` χ+ι, and scalar deferred-rotation χ);
   `KeccakBvWholeLane` (55 lines) checks one unsplit whole-round lane-0
   goal composing θ, ρ, π, χ, and ι across 25 × 64-bit inputs and `rc`
   (comparing ARMv8.4-A parenthesization against FIPS 202 order).

## Instruction coverage and the `ld1r` gap

Checking the decoded instruction words against unmodified `ArmPilot`
yields:

- **`sha3_keccak_f1600` (scalar):** **288 / 288** words decode and
  execute in unmodified `ArmPilot`.
- **`sha3_keccak_f1600_alt` (ARMv8.4-A SHA3):** **106 / 107** words
  decode in unmodified `ArmPilot` (`covered_106_of_107` via
  `decide +kernel`). The one missing word is index 59, `0x4ddfcc3f`
  (`ld1r { v31.2d }, [x1], #8`,
  `decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc`),
  which `ArmPilot` rejects (`dispatch 0x4ddfcc3f = none := rfl`).

`decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc` is
absent from `admin/sail/Armv9.lean.txt` even though `admin/import-sail`
already imports `ld1S` (no-writeback `ld1`) and `ld4rPost` (post-increment
`ld4r`) and already defines the `replicateLoads` helper. Supporting
`sha3_keccak_f1600_alt` in production therefore requires regenerating the
Sail snapshot (`admin/sail-snapshot` + `admin/import-sail`) and proving
another instruction equivalence under condition 2 of
[`proofs/docs/aarch64-sail.md`](../proofs/docs/aarch64-sail.md).

There is a second target-split wrinkle on `sha3_keccak_f1600_alt`:
`HaveSha3::check_fast()` in `rind/src/low/aarch64/cpu.rs` returns `None`
outside `cfg!(target_vendor = "apple")`, so `sha3_keccak_f1600_alt` is not
compiled into the `aarch64-unknown-linux-gnu` release library
([`ALGORITHMS.md`](../ALGORITHMS.md) records `not in the Linux build`, and
`admin/apple-bytes` verifies its bytes on Apple objects). Today
`admin/aarch64-words` builds `Rind/Aarch64/Release/*.lean` from Linux
release objects only, so moving `sha3_keccak_f1600_alt` onto `Release/`
release-word calls would also need Apple Mach-O extraction.

## Measurements

All measurements ran on `azure-arm` (Linux 6.18.68 `aarch64`), base commit
`0d5610b7f3305c4d2c1ddcb3ca79a0a083e7ffaf`, `s2n-bignum` base
`aa59eba476b9f08fd1f09b6db5ede656f2f48eb0`, `sail-arm`
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, Lean `v4.36.0`, and `cake_lpr`
from `sh/subshell.sh prove`. Each cell below is one fresh process measured
via `os.wait4` (`ru_maxrss` in KiB and monotonic wall seconds).
Incremental [`admin/kernel-replay.lean`](../admin/kernel-replay.lean) runs
used `--workers=1 --check-unused` with `--skip-replay` on unchanged local
imports while auditing the full transitive repo-local import closure
(`replayed / total` lists the local modules checked). `KeccakQuad`,
`KeccakScalar`, `KeccakAlt`, `KeccakBvSplit`, and `KeccakBvWholeLane` ran
with an empty allowlist (for the two `bv_decide` benchmarks,
`kernel-replay` admits checked `_native.bv_decide.ax_*` axioms whose LRAT
certificates `cake_lpr` checks separately); `KeccakBridge` and `All4Sail`
allowed only `spike.keccakBridge.aapcs64_call.sha3_spike`.

| Module(s) | Lines | `lean -o` s / KiB | Incremental replay s / KiB (replayed/total) |
| --- | ---: | ---: | ---: |
| `KeccakQuad` | 250 | 1.92 / 1602152 | 6.98 / 4711208 (1/5) |
| `KeccakScalar` | 2349 | 29.18 / 2694788 | 20.58 / 4959436 (1/11) |
| `KeccakAlt` | 1634 | 16.20 / 2249252 | 11.26 / 4845192 (1/11) |
| `KeccakBridge` | 272 | 6.70 / 3081708 | 50.88 / 6733296 (1/150) |
| **All 4 Sail-native modules (`All4Sail`)** | **4505** | **54.00 (sum)** | **72.35 / 6837056 (4/150)** |
| `KeccakBvSplit` (9 stage-split goals) | 70 | 0.36 / 679776 | 4.22 / 2304852 (1/1) |
| `KeccakBvWholeLane` (1 unsplit round lane) | 55 | 0.44 / 682888 | 4.21 / 2311136 (1/1) |

### `bv_decide` certificates and `cake_lpr` rechecking

Scanning and extracting certificates with
[`admin/check-bv-lrat.lean`](../admin/check-bv-lrat.lean) and rechecking
each certificate with an uncached `cake_lpr` invocation gave:

| Target | `bv_decide` certs | Extract s / KiB | CNF / LRAT bytes | Uncached `cake_lpr` s / KiB |
| --- | ---: | ---: | ---: | ---: |
| `KeccakQuad` + `KeccakScalar` + `KeccakAlt` + `KeccakBridge` | 0 | — | 0 / 0 | 0 |
| `KeccakBvSplit` (9 goals; `theta_d_eq` closed w/o cert) | 8 | 2.15 / 2786388 | 152 / 80 | 0.012 / 15508 |
| `KeccakBvWholeLane` (1 lane of 1 round, `p cnf 11392 13374`) | 1 | 2.19 / 2795296 | 243855 / 1458664 | 0.048 / 92348 |

Every emitted certificate verified `s VERIFIED UNSAT`. Even one unsplit
round lane produces a 1.46 MB LRAT proof (`11,392` variables, `13,374`
clauses); scaling unsplit `bv_decide` across 25 lanes would generate
roughly 36 MB of LRAT proofs and ~1.2 s of `cake_lpr` checking per round
shape. By contrast, `Quad` symbolic execution emits **zero** `bv_decide`
certificates—even fewer than Rind's existing Sail-native AArch64 SHA-1
proof (`proofs/Rind/Aarch64/Sha1*.lean`, 16 files / 3,581 lines, which
emits 18 `bv_decide` LRAT certificates across 6 modules).

Compile time, replay time, and certificate volume are not the reason to
reject Sail-native Keccak: the `Quad` approach makes the proof fast and
`bv_decide`-free.

## Sail-native Lean vs locally replayed HOL Light

| Dimension | Locally replayed HOL Light (current) | Sail-native Lean over `ArmPilot` (spike) |
| --- | --- | --- |
| Live `✓` status (`benchmarks/lean-proofs/`) | **Live `✓` (0 blockers)** for `sha3_family_digest` and `sha3_family_context` | **Demotes to `?` (12 blockers)** matching `rind.aarch64.sha1_hash` (`ArmPilot.*`, `Aapcs64`, `Machine`, `Abi`, `CallDesc`, `MemoryBytes`, `Release/Sha3`, `Abi/Sha3`, `Sha3Linked`) until all 3 Sail conditions hold |
| Custom axioms reached by Rust spec | 2 generated HOL Light axioms (14 lines in [`S2nSha3.lean`](../proofs/Rind/Aarch64/Generated/S2nSha3.lean)), which upstream's CI proves (Rind stopped replaying them in [#3224](https://github.com/kixel-ai/rind/pull/3224)) | **Still needs a custom axiom**: Aeneas declares both `asm!` wrappers `opaque` ([`FunsExternal.lean`](../proofs/Rind/Aarch64/Hash/FunsExternal.lean)), so HOL axioms are traded for an ABI call axiom (`aapcs64_call.sha3`) over `CallDesc` |
| Trusted ABI / ISA surface | `s2n-bignum` audited HOL Light ARM model + `admin/hol-axioms` statement bridge + `admin/prove-bytes` / `admin/apple-bytes` | Sail runtime + `ArmPilot` equivalence proofs (conditions 1–3) + 419 lines of shared trusted ABI/machine defs (`Machine.lean`, `Aapcs64.lean`, `Abi.lean`, `CallDesc.lean`, `MemoryBytes.lean`) + per-family `Abi/Sha3.lean`, `Generated/Sha3Linked.lean`, `Release/Sha3.lean` (plus Apple extraction for `_alt`) |
| Constant-time proof | Already proved upstream (`SHA3_KECCAK_F1600_SUBROUTINE_SAFE` and `SHA3_KECCAK_F1600_ALT_SUBROUTINE_SAFE`) | Proved directly over `ArmPilot` (`constant_time_inline`, `constant_time_alt_inline`); no new CT coverage gained |
| Proof footprint | 841 lines upstream (`sha3_keccak_f1600.ml` 528 + `sha3_keccak_f1600_alt.ml` 313, sharing 278-line `keccak_spec.ml`) + 14 generated Lean lines | 4,505 lines of Rind-owned Lean proof (~5× larger), plus `Release/Sha3.lean`, `Abi/Sha3.lean`, `Generated/Sha3Linked.lean`, and release-byte check glue |
| Missing ISA / tooling work | None | Add `ld1r` to `admin/sail-snapshot` / `admin/import-sail` + prove equivalence under condition 2; add Apple Mach-O word extraction for `sha3_keccak_f1600_alt` |
| Repo churn | None | `proofs/copies.toml` is unaffected (`S2nSha3.lean` is not copied), but **134 pinned blocks** (53 `#print axioms`, 78 `#bv_axioms`, 3 witness checks) in the former [AArch64 inventory](https://github.com/kixel-ai/rind/blob/0d5610b7f3305c4d2c1ddcb3ca79a0a083e7ffaf/proofs/Rind/Aarch64/Axioms.lean) change |
| Retires HOL Light from Rind? | No | **No**: `admin/hol-axioms-aarch64.toml` still has 106 other `aarch64` axioms—including multi-lane `sha3_keccak2_f1600`, `sha3_keccak4_f1600`, and `sha3_keccak4_f1600_alt` (3,199 upstream HOL Light lines)—plus 140 generated HOL Light axioms on `x86_64` (`admin/hol-axioms.toml` 90 + `admin/hol-axioms-x86_64.toml` 50, including `sha3_keccak_f1600` and `sha3_keccak4_f1600`) |

In short, replacing the two `sha3-aarch64` HOL Light axioms today pays a
~5× Rind-maintained proof cost, requires extending `ArmPilot` with `ld1r`
and Apple word extraction, churns 134 axiom pins, removes neither custom
axioms nor HOL Light from the repository, adds no constant-time coverage,
and immediately costs `sha3-aarch64` its live `✓`.

## What would change the decision

Keep the `s2n-bignum` HOL Light axioms
([`proofs/docs/hol-light.md`](../proofs/docs/hol-light.md)) for
`sha3-aarch64`, and focus
`ArmPilot` work on clearing the three Sail conditions for routines that
actually depend on `ArmPilot` today.

Revisit moving `sha3-aarch64` onto `ArmPilot` only once:

1. All three Sail conditions in
   [`proofs/docs/aarch64-sail.md`](../proofs/docs/aarch64-sail.md) hold,
   so switching keeps `sha3-aarch64` at `✓` instead of demoting it to `?`.
2. Either Rind is retiring HOL Light from `aarch64` as a whole (including
   multi-lane `keccak2`/`keccak4` and the remaining 103 non-Keccak
   axioms) or Rind introduces an AArch64 Keccak routine without an
   upstream `s2n-bignum` HOL Light proof.
3. `ld1r` (`decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc`)
   is added to `admin/import-sail` and proved equivalent under condition 2,
   and release-word extraction covers Apple-only `sha3_keccak_f1600_alt`.

If those conditions are ever met, reuse the degree-2 `Quad` symbolic
algebra rather than whole-round `bv_decide` so the proof stays fast and
emits zero `bv_decide` certificates.
