# [M] Cosimulate BINSEC lifts and stubs against real CPU execution in CI

## Goal

Continuously cosimulate every unique unstubbed instruction encoding that BINSEC decodes from `rind`'s release `ct-binsec` test binary—plus every stub rendered by `admin/ct-binsec`'s `STUBS` (`ext`, `tbl`, `cnt`, `umaxp`, etc.)—against real CPU execution in `.github/workflows/ctgrind.yml`'s `binsec` job so any future `unisim_archisec` / BINSEC semantic mislift or buggy `admin/ct-binsec` stub fails closed in CI instead of silently exploring wrong paths.

Non-goals: writing a custom DBA IR parser/interpreter (use BINSEC's own concrete `-sse` execution instead, aligning with [prune-admin-tooling](/quest/m4/prune-admin-tooling.md)), delaying the surgical `vregsinks` fix in [fix-binsec-aarch64-vreg-zeroing](/quest/m0/fix-binsec-aarch64-vreg-zeroing.md), cosimulating instructions BINSEC intentionally denies in `UNDECODED` or replaces via `CONTRACTS`/`LIBC`, or posting new upstream BINSEC bugs without maintainer approval ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-import` `#3297`): ✅ split continuous CI cosimulation out of [fix-binsec-aarch64-vreg-zeroing](/quest/m0/fix-binsec-aarch64-vreg-zeroing.md) into this `[M]` quest using BINSEC `-sse` concrete execution against a small `mmap(PROT_RWX)` CPU harness modeled on `admin/vg-cosim-runner.rs:1-120` rather than a custom DBA parser (rejected: combining binary-wide cosimulation with the `vregsinks` patch in one PR, which risks stalling the soundness fix on unrelated newly discovered decoder bugs; writing a custom DBA parser that inflates `admin/` LOC).

Verified integration points in current `main`:
- `.github/workflows/ctgrind.yml:429-458` runs the `binsec (${{ matrix.backend }})` matrix job (`x86_64`, `portable`, `aarch64`) on `ubuntu-24.04-arm` (`aarch64`) and `ubuntu-latest` (`x86_64`/`portable`) inside `nix develop .#binsec` with a 60-minute timeout (`nightly.yml:76-82` runs `x86_64` and `aarch64` nightly; weekly runs `portable`).
- `admin/ct-binsec:507-516, 577-600` defines `STUBS` and `render_stubs()`, and `admin/ct-binsec:1070-1085` drives `binsec -sse`.
- `admin/vg-cosim-runner.rs:1-120` already establishes the fixed-address `mmap(PROT_RWX)` + `sigaltstack`/`sigaction` fault-catching pattern for executing single machine-code encodings between register save/restore prologues and epilogues on Linux.

Implementation steps:

1. **Extract unique target encodings from the release `ct-binsec` test binary:**
   - Collect the unique instruction encodings executed/present in the `ct-binsec` release test binary (starting with `aarch64`, and optionally extending to `x86_64` where straightforward), separating:
     - Unstubbed register/SIMD/memory encodings that BINSEC decodes (filtering out control-flow, system/barrier, `UNDECODED`, `CONTRACTS`, and `LIBC`-replaced instructions that cannot run as single-instruction concrete steps, with an explicit allowlist of excluded classes/opcodes so exclusions stay visible and bounded).
     - Every stubbed encoding produced by `admin/ct-binsec`'s `STUBS` (`ext`, `tbl`, `cnt`, `umaxp`, etc.), tested with its rendered `replace opcode` / `replace <addr>` script so hand-written stubs are continuously verified against hardware too.
2. **Cosimulate BINSEC `-sse` concrete execution against real CPU execution (zero custom DBA parser):**
   - For each unique encoding across deterministic seeded register states (choosing non-zero upper halves in `q0..q31`, non-zero GPRs, and varied NZCV flags so stale-bit and flag bugs surface immediately), run BINSEC `-sse` concretely on a minimal harness/core and extract all architectural destination bits (`q0..q31`, GPRs, NZCV; plus touched scratch memory for load/store encodings if covered).
   - Execute the exact same encoding on the runner's real CPU from the identical initial state using a small native `mmap(PROT_RWX)` runner modeled on `admin/vg-cosim-runner.rs:1-120` (reusing shared runner logic where clean rather than duplicating large boilerplate), and fail loud on any bit mismatch, printing the encoding, disassembly, initial state, CPU post-state, and BINSEC post-state.
   - Keep runtime comfortably inside `.github/workflows/ctgrind.yml:444`'s 60-minute job budget alongside `admin/ct-binsec --timeout 480` (batching or parallelizing encodings across cores).
3. **Add a fail-closed negative self-test (`AGENTS.md`):**
   - Add a negative test proving that a synthetic mislift (a flipped destination bit or a stale upper 64 bits on a 64-bit vector register write, e.g., via a deliberately broken `replace opcode` override) is caught and exits non-zero.
4. **Wire into `.github/workflows/ctgrind.yml` and handle any newly uncovered decoder bugs:**
   - Run the cosimulation check inside `.github/workflows/ctgrind.yml:429-458`'s `binsec` job (at minimum on `aarch64` `ubuntu-24.04-arm`, and on `x86_64` `ubuntu-latest` if enabled cleanly) and wire any unit/negative self-tests into `admin/ct-binsec --check` / `quest.toml`.
   - If binary-wide cosimulation uncovers any new unfiled `unisim_archisec` or BINSEC semantic bugs beyond [binsec/binsec#76](https://github.com/binsec/binsec/issues/76), patch/stub cleanly or file in-repo follow-up issues, document any workaround in `UPSTREAM.md`, and record any unfiled upstream bug as waiting for maintainer approval before posting upstream ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)).
5. **Verify:**
   - Run the full cosimulation suite and negative self-test on `aarch64` Linux (`azure-arm`) inside `nix develop .#binsec`, measure added wall time, and run `admin/ct-binsec --check`, `sh/test_affected.py`, and `just ci`.

## Hosts

- linux - runs `nix develop .#binsec`, `binsec -sse`, and the `mmap(PROT_RWX)` CPU runner
- aarch64 - executes AArch64 encodings natively against `unisim_archisec` / BINSEC lifts

## Required

- [Patch unisim_archisec AArch64 vregsinks to zero upper bits on scalar and 64-bit vector writes](/quest/m0/fix-binsec-aarch64-vreg-zeroing.md) - fixes the known AArch64 64-bit/scalar upper-half bug first so the CI gate starts green

## Related

- [#3297](https://github.com/kixel-ai/rind/issues/3297) - source issue; closed by `fix-binsec-aarch64-vreg-zeroing.md`
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - motivates reusing `binsec -sse` concrete execution instead of adding a custom DBA parser
