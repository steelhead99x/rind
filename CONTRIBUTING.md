# Quick Commands

| Task | Command |
| --- | --- |
| Gate a command | `quest gate <command>`, but not for `just check`, `just fix`, `just ci`, `just prove`, `just prove-bytes`, or `admin/bench-report collect`, which gate themselves |
| Local checks | `just check` |
| Pre-PR gate | `just ci` |
| Test a family | `just test <family>` |
| Run tests directly | `cargo nextest run --cargo-profile test-fast` |
| Check Lean proofs | `just prove lean <Module>` or `just prove lean --changed` |
| Benchmark | `nix run .#swole -- bench main -- -p rind-bench --bench <name>` or `sh/subshell.sh bench -- swole sim main -- -p rind-bench --bench <name>` |
| Constant-time tools | `sh/subshell.sh ctgrind -- admin/ctgrind --release`, `sh/subshell.sh sde -- admin/ct-sde`, `sh/subshell.sh binsec -- admin/ct-binsec`, `sh/subshell.sh ct-qemu-i686 -- admin/ct-qemu --target i686-unknown-linux-gnu`, or `sh/subshell.sh ct-vartime -- admin/ct-vartime` |

# Getting oriented

[docs/README.md](docs/README.md) indexes all project documentation.
[docs/architecture.md](docs/architecture.md) covers the API and the layering,
[docs/platforms.md](docs/platforms.md) the CPU requirements,
[ALGORITHMS.md](ALGORITHMS.md) whose code runs on each path,
[Building and testing](#building-and-testing) the tests, and
[the audit guide](docs/audit/overview.md#checks-and-their-limits) what each check covers.
Agents should also read [AGENTS.md](AGENTS.md) and the instructions nested
under the files they change.

# Building and testing

`thirdparty/vectors` holds the aws-lc, BoringSSL, Wycheproof, CAVP, CCTV, and
ring vector files the tests read, which `admin/sync-vectors` copies from the
revisions it pins, so a plain clone runs every test. `SLOW_TESTS=1` adds
the large sets, such as CCTV's million ML-KEM vectors, which the nightly
`build` workflow runs on every CPU tier.

The independent Rust oracle must share no code with `rind`. Where `aws-lc-rs`
lacks the algorithm, follow the applicable RFC, FIPS, LAMPS or IETF standard.

For the [required wipes](AGENTS.md#required), use `low::zeroise` or
`low::zeroise_value`. Enums containing only key types omit `Drop` so callers
can move keys out.

`cargo bench` runs each benchmark once, as a check. The benchmarks are
[swole](https://github.com/kixel-ai/swole) `#[bench]` functions, and the swole
that `flake.nix` pins times them. From the dev shell, time a change's
benchmarks paired with main's, on any host:
```shell
nix run .#swole -- bench main -- -p rind-bench --bench sha2
```

On x86_64 Linux, count a change's instructions against main's under SwoleSim, as the weekly bench does:
```shell
sh/subshell.sh bench -- swole sim main -- -p rind-bench --bench sha2
```

For paired `bench` and `sim` runs, both checkouts must use the harness version
that matches the runner. If the pins differ, run `bench` in each checkout with
its own `nix run .#swole -- bench -- -p rind-bench --bench sha2`. For instruction
counts, run `sim` in each checkout with its own
`sh/subshell.sh bench -- swole sim -- -p rind-bench --bench sha2`.
Compare instruction counts only when their series labels match.

[docs/benchmarks.md](docs/benchmarks.md#updating-this-report) says how to refresh the benchmark report.

`just check`, `just fix`, `just ci` and the self-hosted merge queue use [Quest](https://github.com/kixel-ai/quest/blob/main/SETUP.md)
from the host PATH. To match the locked version used by GitHub-hosted checks,
install `jq` on the host and run this before entering `nix develop` or direnv:

```shell
rev=$(jq -er '.nodes[.nodes.root.inputs.quest].locked.rev' flake.lock) &&
  test -n "$rev" &&
  nix shell "github:kixel-ai/quest/$rev"
```

[Nix](https://nixos.org) provides the rest of the toolchain.
`sh/subshell.sh <shell> -- <command>` runs a command in one of
`flake.nix`'s named shells as `nix develop .#<shell> --command <command>`.
It never collects garbage: freeing the Nix store is the host operator's job, which the
maintainers' hosts leave to one collector under disk pressure. `just check` is the
local loop over what the branch changed: it
checks formatting (`just fix` applies it), builds the tests of the changed
crates and their dependents in one pass with clippy as the compiler wrapper,
runs them, and runs the repository lints that take a second.
Private tests live in `rind`. Public-API tests and differential oracles live
in the unpublished `rind-tests`, with public unit tests under `it::unit`.
What several crates' tests share, such as the vector file readers, lives in the
unpublished `rind-test-support`, which never depends on `rind`.
`just check` selects the affected primitive families across both packages
for a change to `rind/src/{low,mid,high}/`, by the map in `admin/test-scope.toml`.
A change to one of `rind-tests`' test binaries runs that binary, and one to a file the
map lists as `full` runs both suites. Private changes skip downstream
adapters. The dedicated `abi-check` task runs `rind`'s tests through assembly
trampolines on supported hosts (`sh/abi-check.sh --lib`) for a change to the
assembly or its wrappers, and the nightly `abi-check-extended` both suites for
any change to `rind`. `just abi-check` runs the changed families' part of it. An
assembly call needs a test in `rind` that reaches it. A test added to
`rind-tests/tests/`, or a primitive's new file, needs its entry in the map,
which the `scope` and `structure-source` tasks check. So does an algorithm `rind`
newly exports: the map's `[oracles]` name each primitive's Wycheproof, aws-lc,
and independent tests and its fuzz target. `just check` runs three modules at a time (`sh/dispatch.sh`
lists the `CHECK_*` variables that change that).

A primitive `rind` newly exports, or a new module of `rind/src/high` or
`rind/src/aead`, needs an entry in `COVERED` in `admin/constant_time.py` naming
its constant-time check, such as a `ct_binsec_...` harness in
`rind/src/test/binsec.rs`, or that it takes no secret. The `vg-traces` task
fails without one, or once the harness is gone. It runs no harness: nightly
does, so run the ones your change reaches, such as
`sh/subshell.sh binsec -- admin/ct-binsec mlkem`.
Where BINSEC cannot decode an instruction, supplement the audited-ISA
constant-time proof with `admin/ctgrind`, `admin/ct-sde` or `admin/ct-qemu`.

For one part of the code while you edit it:

| Command | Runs |
|---|---|
| `just test aes rsa` | both packages' tests of those families, whatever the branch changed |
| `just abi-check aes` | their unit tests through the assembly trampolines |
| `just parse-asm p256` | the driver that writes those s2n-bignum routines, or every driver |
| `just regenerate --only aws-lc` | one upstream's importers, or with no option every upstream's |
| `just prove-bytes --routine bignum_add` | the comparison of one imported routine with its proof's code, and of the axioms about it with its theorems, which needs the statements a full `just prove-bytes` caches |
| `just ctgrind unit aes` | the constant-time checks whose names match |

None replaces `just check` or `just ci`.
`just ci` runs the pre-PR gate over the same diff: the tasks in
[`quest.toml`](quest.toml) the diff reaches, through `quest test` (`sh/ci.sh`).
Its `pr` tier is the merge queue's set, which tests every crate the diff
changes and every dependent; `just ci` adds the Rust targets' other builds and
the docs (`rs-extended`), the site, and the semver marks. Quest keeps each
passing task's result on this host, keyed on what it reads, so a rerun on
unchanged inputs, such as the pre-push hook's after a `just ci`, takes
seconds. `just ci --all` runs every task over the whole tree with no reuse,
the cross, MSRV, wasm, no-std, adapter-API, module-graph,
patch, and `admin/build-cost` fixture tasks among them. The
nightly run covers the same checks, running the browser fixture once in
`wasm` and the drop checks once in `drop-listings-full`. It reuses public Quest
passes, as does the queue. Both Rust suites key passes on the host's CPU features. `CHECK_MODULES=cross just ci` runs one task over the
diff, and `CHECK_MODULES=-vartime just ci` leaves one out. The
scheduled workflows' tools are in [Running the tools](#running-the-tools),
including scoped Lean builds for proof development.

Both build their tests under the `test-fast` profile in `Cargo.toml`, a lightly
optimized dev build with assertions and overflow checks on, since the slowest
tests run minutes at `opt-level = 0`. For a bare test run, pass it as
`cargo nextest run --cargo-profile test-fast`; `admin/ctgrind` and the other
dev builds stay unoptimized.

Run Rust tests with `cargo nextest run`, never plain `cargo test`:
`.config/nextest.toml` ends a test that runs past its profile's hang bound,
about twice the slowest healthy test, so a deadlock fails the run instead of
holding it until the job's timeout. nextest runs no doc tests, so from the workspace
root run those with the same per-executable deadline as `rs-extended`:

```bash
MBX_SCHEDULER_TESTS=0 CARGO_ENCODED_RUSTDOCFLAGS=$'--test-runtool\x1f'"$PWD/sh/doctest.sh" cargo test --doc --profile test-fast
```

Each crate's integration test files are modules of one binary,
`tests/it/main.rs`, since every test binary compiles and links the crate's
dependencies again. A file keeps a `tests/NAME.rs` binary of its own when it
is its crate's only one, or when it cannot share a process with the others:
it installs a `#[global_allocator]` or a process-wide default, forks while no
other test may run, or changes a library's global state. An adapter's constant-time checks are `tests/it`'s
`ctgrind` module, whose marks are no-ops outside valgrind; `admin/ctgrind`
runs that module alone.

`cargo vet --locked` fails when the published rind crate's dependencies gain
a crate or version no audit covers, as [SECURITY.md](SECURITY.md#supply-chain)
describes. Plain `cargo vet` first fetches the imported audits and the
publishers of new versions into `supply-chain/imports.lock`, which may cover
it: a release by a publisher `supply-chain/audits.toml` trusts passes once
recorded, and `cargo vet trust` renews a trust whose `end` date has passed.
Otherwise review its code with `cargo vet diff` or `cargo vet inspect` and
record the review with `cargo vet certify`. A new exemption needs the
maintainer's approval.

## Running the tools

Use `just --list` for cross-target, feature and test recipes. For the
[constant-time checks](docs/audit/overview.md#checks-and-their-limits), run
the relevant command on Linux from the repository root.

```shell
sh/subshell.sh ctgrind -- admin/ctgrind --release
sh/subshell.sh sde -- admin/ct-sde
sh/subshell.sh ct-qemu-i686 -- admin/ct-qemu --target i686-unknown-linux-gnu
sh/subshell.sh binsec -- admin/ct-binsec
sh/subshell.sh ct-vartime -- admin/ct-vartime
```

`sh/dispatch.sh task vg-traces` checks the constant-time coverage of what
`rind` exports, VG trace coverage and BINSEC contracts without running the
emulators. See [ctgrind.yml](.github/workflows/ctgrind.yml)
for target-specific shells and [the proof guide](proofs/README.md) for
host requirements and individual proof commands.

## Benchmark proof marks

`benchmarks/verified/` pins the Lean theorems behind each claim, by fully
qualified name and with every target's copies. Each name must exist in the
current tree, even where `link` points to an older commit. Its [policy header](benchmarks/verified/README.md) says what
each mark means, and `admin/lean_foundations.py` defines what a ✓ requires: a
kernel-replayed end-to-end Lean proof with zero `sorry`, zero `native_decide`,
zero open hypotheses, and every reached Lean axiom explicitly allowlisted in
`proofs/allowed-axioms.jsonl` and published verbatim on `rind.kixel.me` with
mechanical trust-base footnotes ([axioms and footnotes](#axioms-and-footnotes)).

For a new theorem, prove `hypotheses_of% theoremName` and add
`#check_witness rind.target.theoremName using witnessName` in the family's
`proofs/Rind/<Arch>/Checks/<Family>Witnesses.lean`. Use the fully qualified
theorem name at the start of the command. List any additional contracts outside
the benchmark pins in `proofs/required-witnesses.txt`. The [witness
checks](proofs/docs/ledger.md) also reject VG specifications in statements.
Kernel replay records each theorem's reached axioms, trust footnotes, upstream
foundations, source locations, and statement assumptions in
`benchmarks/lean-proofs/`. Review changes there against the proof.

The site builds the [ledger](https://rind.kixel.me/rigor/ledger),
[foundations & axioms](https://rind.kixel.me/foundations), and
[benchmark report](https://rind.kixel.me/benchmarks) from source with
`admin/ledger render --site` and `admin/bench-report render --site`.
Like `admin/bench-report check`, it checks the canonical shards and checksums,
pinned roots, and marks without requiring a full replay of every Rust or docs
edit. Each target and family has its own JSON file. The checksum in
`shared.json` covers shared axiom records and the last full replay's `inputs`
digest in `meta.json`.

Refresh the committed `docs/benchmarks.md` with `admin/bench-report render`
when updating benchmark or build-cost data and for a release refresh.
Ordinary proof changes can leave those tables at the previous snapshot.
`admin/bench-report check` still checks the README and SVGs. If those change,
run `render` and stage just the affected outputs. `render --check` also checks
the Markdown snapshot.

Check a change's proofs, and the verdicts it can change, with:

```shell
just prove lean --changed
```

The `prove` shell pins [slean](https://github.com/vjeux/slean) for the
`Rind` and `RindGenerated` proof libraries. Stock Lean builds their dependencies
and every checker, and replays the compiled declarations. A plain `lake build`
uses stock Lean, so use `just prove lean <Module>` to exercise the proof build
and add `--replay` before the module to check its local import closure.
[Proofs](proofs/README.md) describes the separate outputs and caches.

Stage any file deletions first. If a verdict that the change can affect differs,
it fails once the proofs have run. It says what each theorem gains and loses
and writes the new verdicts. Review them, then commit what this updates:

```shell
rm -rf benchmarks/lean-proofs && cp -a .tmp/prove/changed-replay/lean-proofs benchmarks/
admin/bench-report check
just prove lean --changed
```

To print the path from a theorem to each blocker or trust footnote:

```shell
python3 admin/lean_dependencies.py --reach .tmp/prove/changed-replay/dependencies <theorem>
```

After a merge, run `just prove lean --changed` even if Git merged the
shards cleanly. Either branch can change what the other's proofs rest on.
For a conflict within a shard, start with the base branch's copy and use
the replay to regenerate it. Always replace the whole output directory
so a retired family's old file cannot survive.

- **A new spec or hand model:** list any Rind-authored specification in
  `SPECS_AWAITING_GROUNDING` (footnote `⁴`), in `admin/lean_foundations.py`. A module that
  defines Aeneas's externals or holds a `-- quote:` gets footnote `⁶` by itself.
  Any other hand-written module a ✓'s statement reaches must be in
  `STATED_MODULES`, or it blocks the ✓: list one only after reading that its
  definitions are an upstream's spec or no spec at all.
- **When to run it all:** main's nightly run checks what `--changed` leaves and
  uploads its summary, which `admin/bench-report refresh-lean` downloads before
  a `render --from` or `--strict-lean`. Run the full `just prove lean` only for
  a change to `proofs/lean-toolchain` or to a package other than Kraken in
  `proofs/lake-manifest.json`, or for a strict render past the last summary. It
  alone updates `inputs`. For Rust edits that leave the translations unchanged,
  `PROVE_REFRESH_SUMMARY=1 just prove lean` does so from an earlier full run in
  the same checkout.

## Axioms and footnotes

Shrink the trust base without discarding proofs. Prefer monomorphic Rust for
Aeneas and direct proofs over Kraken or Sail to extra axioms, local specs,
hand models, ABI bindings, cosimulated ISA slices or vendored proof mirrors.
Keep upstream pins accurate. Never remove or narrow a spec or footnote that still applies
or put a module containing a Rind spec or hand model in `STATED_MODULES`.
Protect every verification gate, including `#check_spec_boundary` and the
release-byte checks. Before retiring a check, trace what it protects and
prove with a negative test that bad evidence still fails.

Rind does not gate `✓` on manual maintainer signing. Instead, mechanical CI
checks enforce the proof boundary and disclose every non-upstream dependency
directly on `rind.kixel.me`:

1. **Zero `sorry`, zero `native_decide`, zero open hypotheses:** `admin/kernel-replay.lean`
   replays every module through a fresh Lean kernel, `admin/olean-audit.lean`
   enforces `admin/tcb-allowlist`, `cake_lpr` rechecks `bv_decide` LRAT
   certificates, and `admin/lean_dependencies.py` rejects any `✓` whose pinned
   theorems leave an open hypothesis (`open_assumptions`), reach an axiom
   outside `proofs/allowed-axioms.jsonl` or of no known kind, or state a module
   that `admin/lean_foundations.py` does not classify.
2. **Explicit verbatim axioms:** every non-standard Lean `axiom` reached by a
   `✓` proof is recorded in `benchmarks/lean-proofs/shared.json` and rendered
   verbatim on `/verified/<id>` and `/foundations` with source links and
   provenance (`abi-call`, `rind-hol`, `upstream-hol`, `quoted-upstream`).
3. **Mechanical trust-base footnotes (`¹–⁶`):** `TRUST_FOOTNOTES` in
   `admin/lean_foundations.py` automatically tags `✓` marks on tables and proof
   pages whenever a proof touches Arm Sail (`¹`), Rind's cosimulated x86-64 ISA
   (`²`), ABI call axioms (`³`), Rind-authored specs (`⁴`), Rind/forked HOL
   Light proofs (`⁵`), or SIMD/Rust hand models (`⁶`). A plain `✓` rests solely
   on Lean, Mathlib, Aeneas/Charon, and unmodified audited upstream foundations.

To add a new `✓`, add the pinned theorems in `benchmarks/verified/*.toml`, add
witnesses in `Checks/*Witnesses.lean`, allowlist any new axiom in
`proofs/allowed-axioms.jsonl` and `admin/ledger` once the maintainer approves it, run `just prove lean --changed`,
and copy the updated `benchmarks/lean-proofs/` snapshot.

Rind's ✓ covers functional correctness and panic freedom only. What checks an
operation's constant time goes in `benchmarks/constant-time.toml`, whose
entries name test harnesses through `admin/constant_time.py`, Lean files and
imported routines in [the theorem table](ALGORITHMS.md#s2n-bignums-constant-time-theorems).
Review which routines each operation calls. Omitted rows show as unchecked.

After each scheduled run of `weekly.yml` or `nightly.yml` on main,
`site-deploy.yml` reads its proof jobs and rebuilds the site. One run that didn't pass marks Rind's ✓s
stale, and two show them as ?, until a later scheduled check passes what failed.
A cached night clears only a nightly failure. A Sunday failure clears after a
Sunday replay, or after a nightly `keys`, Lean upload, or Bytes check actually
runs. Pushes and dispatches don't count.
`admin/replay_status.py` states the whole rule, and prints the current state.
To clear a failure that wasn't the proofs' fault, rerun the run's failed jobs.

## Proof hosts

`admin/prove` runs on Linux. Its `lean` target also runs on aarch64 macOS.
The proof runner does not support Windows, although the Windows library builds
and unit or integration tests remain supported by their workflows.

# Commits


## Commit format

PRs land on `main` as squash commits, so the PR title becomes the commit subject in `git log`; the body keeps the PR's commit messages and co-author trailers, not the PR description.

- Mark a breaking change with `!` (`feat!: ...`), which `sh/semver.sh` checks.
- Never commit binaries or build artifacts.

# PRs

Keep the body short and structured, not narrated.
Have at least these sections:

- **Problem**: a summary of the problem and why this PR is needed.
- **Approach**: a summary of the approach taken to solve the problem.
- **Impact**: a bullet point for every public API change made. A breaking one says how to migrate, and the PR title marks it with `!` (`feat!: ...`).
- **Alternatives**: any alternative approaches considered.
- **Follow-ups**: any issues encountered or quests created.

For PRs you write, run `just check` before every push and `just ci` before opening a PR, marking it ready, or pushing to a ready PR. CI runs no checks on pull requests. The queue and `just release-check` cover release-plz's release PR.

For Dependabot PRs, inspect the lockfile diff and confirm the PR leaves the review tools and their configuration untouched. Run `sh/cooldown.sh <base>` and `cargo vet --locked` on the PR's head for local review. Run `just ci` only in the merge queue or in a disposable VM or container with a clean home, no tokens, and no SSH agent. Dependency updates can run new build scripts and tests.
Compare `just ci-select <base>` with `CHECK_QUEUE=1 just ci-select <base>` to see which applicable checks the queue omits (`rs-extended`, `semver`, and `site` are the only ones it can). If any are omitted, run `just ci <base>` in the disposable runner before picking the PR.

Never run an outside contributor's PR (its author lacks write access) on your own host: its `justfile`, build scripts, and tests run with your credentials. Its first run is the merge queue's, after the maintainer has read it and picked it. To test trusted code on another platform, such as macOS, run the checks on a host that has it over SSH.

## Scheduled workflows

See [docs/ci.md](docs/ci.md#scheduled-workflows) for scheduled workflows.

## Merge queue

See [docs/ci.md](docs/ci.md#merge-queue) for the merge queue.

# AI

AI-assisted issues, pull requests, reviews, and comments are welcome.
Prefer a quest for work needing durable scope or coordination.

# Vulnerabilities

Report a vulnerability privately, as [SECURITY.md](SECURITY.md) says, never in
an issue, pull request, or quest.

# Upstream

rind began as a fork of [ctz/graviola](https://github.com/ctz/graviola) and no longer tracks it: graviola's changes are not merged in, and rind is reshaped freely.
Report bugs in graviola or any other upstream rind imports, depends on, or works around as you find them. Agents need the maintainer's approval of the text before posting outside `kixel-ai`, `kixelated` and `moq-dev`.
Link each report from its `UPSTREAM.md` entry where it has one. Only adapters wait for upstream fixes. For other non-TCB code and build tools, fork or patch as described below. For trusted foundations, restructure rind or prove directly in Lean.
Report a vulnerability privately, through the upstream's security policy, and link it from `UPSTREAM.md` only once it is public.
Each `Written for Graviola by ...` header is attribution; keep it on files that carry one.
When copying code under narrower terms, put the upstream copyright notice and
SPDX expression on each copy, including proof files that embed its instructions.
Add the paths to [the license manifest](admin/upstream-licenses.toml) and put
the same notices in any generator that writes them. `just check` and `just ci`
check those declarations.

When rind needs a non-TCB upstream changed, by its own fix or an unmerged upstream pull request, it patches its own fork: it forks that upstream and vendors the fork's whole tree in this repository, in place of a submodule, and takes upstream's later commits by merging them into it. Trusted verifiers, specs, and ISA foundations are excluded ([AGENTS.md](AGENTS.md#development)); do not expand the existing `thirdparty/s2n-bignum` fork with new ISA-model or spec edits.
Never vendor an upstream file unchanged from an older base, or only the changed files over a pinned upstream: the first reverts every later upstream commit to that file, and the second silently shadows them.
[UPSTREAM.md](UPSTREAM.md#forks) names each fork and where its list of rind's changes lives, so they can be offered upstream.
A tool rind only runs or builds, never compiling it into what it ships, is the exception: its fork lives in its own kixel-ai repository, one commit per change on a `rind/<base>` branch, and `flake.nix` pins it by hash.

[UPSTREAM.md](UPSTREAM.md) lists every workaround for a bug or gap in a tool or dependency rind doesn't own.
A PR that adds such a workaround adds its entry there and names the entry in the workaround's comment; a PR that drops one removes it from its entry, and deletes the entry once it lists no workaround.

# Releases

See [docs/releases.md](docs/releases.md) for release checks, versioning, and publishing.
