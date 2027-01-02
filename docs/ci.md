# CI and merge queue

## Scheduled workflows

[Nightly](../.github/workflows/nightly.yml) runs checks, lints,
proofs, regeneration and the nightly legs of build, ctgrind and sanitizers. [Weekly](../.github/workflows/weekly.yml)
runs fuzzing, benchmarks, the weekly legs of build, ctgrind and sanitizers,
Miri, x86 CPU tests and a full proof run. ctgrind's nightly legs are valgrind
and BINSEC on native x86_64 and aarch64 Linux; its weekly ones are the denied CPU
tiers, the portable backend, SDE, QEMU, 32-bit ARM, and the LTO and size
profiles. The 32-bit Windows build runs weekly
and at release. Both 64-bit Windows targets and macOS run nightly.

Each suite is a workflow of its own, which also runs on demand with `gh workflow run <name> --ref <branch>`, a `bench`, `ctgrind`, `prove`, or `fuzz` dispatch naming only what the change reaches: off `main` it fails if it names nothing, unless passed `-f all=true`. A `prove` dispatch naming `lean` off `main` is refused because PRs use `just prove lean --changed` locally. An off-`main` `-f all=true` Lean run restores read-only verdicts and Lake artifacts from `main`, while main and scheduled runs keep their uncached soundness policies. A nightly Lean run that fails, or reaches 345 of its 360 minutes, saves the verdicts of the modules the kernel already accepted under `partial-lean-`. Later push runs may restore those partial verdicts, and nothing takes them for a pass. Running out of time is no verdict, so every run tries the remaining modules again even if main has not moved. None of them runs on a pull request: dispatch the ones your change reaches on your branch before review. `prove` checks everything every Sunday at 18:00 UTC, and every night whatever main has not passed on the same inputs. It checks a push to main only when it lands a release PR; a PR checks the Lean proofs it affects with `just prove lean --changed`. Fix a failed night before other proof work. Its proofs gate no merge: a failure on main alerts, and a release waits for them (see [Releases](releases.md)). One quick check does: where a change moves the machine code of rind's release drops, `just ci` and the queue fail until [`just prove drop-listings`](../proofs/docs/release-rust.md#after-a-change-to-the-drop-code) updates the proofs' copy of it.

On `kixel-ai/rind`'s `main`, the Nix-backed x86_64 Linux jobs in `prove`, `check`, `miri`, `x86-cpu`, `sanitizers`, `build` (stable glibc and portable) and `fuzz` use the `public-async` runners. `prove`'s `lean` job needs more memory than `desktop`'s has, so it takes only `azure-x64`'s. `build`'s `wasm` job and `prove`'s `spec-server-build`, `spec-tests` and `model-check` jobs use `azure-arm`'s `public-async-arm64` runners. So do `prove`'s aarch64 `vg` row, `build`'s aarch64 glibc job and `lints`' aarch64 clippy. Branch and fork dispatches use GitHub-hosted runners.

### Benchmark runners

On upstream `main`, `bench` pins x86_64 timing (including dispatch-only
legacy rows) to `azure-x64` in `public-async` to keep runs off desktop's
hybrid cores. It uses `public-async-arm64` for aarch64. Each job on Azure’s
Xeon 6973P-C or Cobalt 200 exports the `bench-native` shell once.
The guard and scheduled gate stay on GitHub-hosted
Ubuntu. Branches and forks run every job on GitHub-hosted runners.

Keep `instructions` on `ubuntu-24.04` so dispatches and the weekly
`kixel-metrics` artifact use the same runner pool. At
[`d9770c8f9`](https://github.com/kixel-ai/rind/commit/d9770c8f9ce37783beb20b0a2b4b1619ac95576d),
`swole sim` on azure-x64's Xeon and the
[hosted weekly run](https://github.com/kixel-ai/rind/actions/runs/51984721209)
shared 564 benchmark IDs across `aes_gcm`, `chacha20poly1305` and `sha2`.
Their instruction series differed (`x86_64-1fcd172d73bb` on Azure,
`x86_64-45572f149328` on hosted), and 264 raw counts differed. This rules
out using the two sets interchangeably without isolating the cause.

### Proofs on public-async-arm64

`build`'s `wasm` job and `prove`'s `spec-server-build`, `spec-tests`, and
`model-check` jobs run on `public-async-arm64`. Because `spec-tests` and
`model-check` compare Lean with rind built for the host, their Rust side
exercises the aarch64 backend there rather than the x86_64 backend.

## Merge queue

PRs land on `main` through Kixel Quest's queue (`quest-queue/main/candidate`), as squash commits.
Queue the reviewed head with `quest merge <pr> --land <sha>` (`/quest-merge` does this).
Pull requests run no CI. The queue builds each candidate against `main` on x86_64 and aarch64 Linux, and `main`'s ruleset requires both. [`quest.toml`](../quest.toml) lists the tasks, of which the queue runs the `pr` tier, and `CHECK_QUEUE=1 just ci-select <base>` prints the ones a diff reaches. `just ci` before the PR adds `rs-extended`, `semver` and `site`. The nightly and weekly suites run the rest, and alert on a break that two PRs make only together.
These builds live in `.github/workflows/queue-build.yml`, which `queue.yml` calls from `main`, so a PR's edit to it runs only after the PR lands.

Two proof-side tasks gate merges when their paths change. `vartime` looks for variable-time instructions in rind's release builds. `prove-bytes`, which the queue runs on aarch64 alone, compares imported assembly with its proofs' code on Linux and Apple, and the generated Lean axioms with their HOL Light theorems. It takes two minutes with the theorems' statements cached. The queue starts from those main's last nightly saved and prints any a candidate changes, some 23 minutes for all of them. `just ci` fails instead when this host has not cached them: run `just prove-bytes` once, which does.

A PR the queue drops for a failed build or a conflict gets a Codex fixer, which requeues it or hands it back with a diagnosis.
The admin bypass of `main`'s ruleset is for emergencies.
