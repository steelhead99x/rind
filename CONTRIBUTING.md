# Getting oriented

[ARCHITECTURE.md](ARCHITECTURE.md) covers the API and the layering,
[PLATFORMS.md](PLATFORMS.md) the CPU requirements,
[ALGORITHMS.md](ALGORITHMS.md) whose code runs on each path,
[Building and testing](#building-and-testing) the tests, and
[TESTING.md](TESTING.md) what checks each primitive on each CPU tier.
Agents should also read [AGENTS.md](AGENTS.md) and the instructions nested
under the files they change.

# Building and testing

`thirdparty/vectors` holds the aws-lc, BoringSSL, Wycheproof, CAVP, and CCTV
vector files the tests read, which `admin/sync-vectors` copies from the
revisions it pins, so a plain clone runs every test. `SLOW_TESTS=1` adds
the large sets, such as CCTV's million ML-KEM vectors, which the nightly
`build` workflow runs on every CPU tier.

A test that leaves part of itself out, for a CPU feature the machine lacks or
a set only `SLOW_TESTS` runs, calls `crate::test::skipped(why)` (outside
`rind`, writes `skipped: <why>` to stdout past libtest's capture) and is
listed in `.config/nextest.toml`'s success-output override, so a passing
run's log names what did not run; `test::skips::every_skip_is_shown` checks
both.

`cargo bench` runs each benchmark once, as a check. The benchmarks are
[swole](https://github.com/kixel-ai/swole) `#[bench]` functions, and the swole
that `flake.nix` pins times them. From the dev shell, time a change's
benchmarks paired with main's, on any host:
```shell
nix run .#swole -- bench main -- -p rind-bench --bench sha2
```

On x86_64 Linux with ADX (Broadwell or later), count a change's instructions against main's under Valgrind, as the weekly bench does ([TESTING.md](TESTING.md#scheduled-workflows) says what it counts):
```shell
nix develop .#bench --command swole sim main -- -p rind-bench --bench sha2
```
Compare counts from separate `swole sim` runs only when their target directories sit at the same path, or one as long: the bench binary's path moves the estimated cycles by up to about 1% ([#439](https://github.com/steelhead99x/rind/issues/439)). `swole sim main` builds both sides alike.

For paired `bench` and `sim` runs, both checkouts must use the harness version
that matches the runner. If the pins differ, run `bench` in each checkout with
its own `nix run .#swole -- bench -- -p rind-bench --bench sha2`. For instruction
counts, run `sim` in each checkout with its own
`nix develop .#bench --command swole sim -- -p rind-bench --bench sha2`.
Compare instruction counts only when their series labels match.

[BENCHMARKS.md](BENCHMARKS.md#updating-this-report) says how to refresh the benchmark report.

With [Nix](https://nixos.org), `nix develop` (or direnv) provides CI's
toolchain. `just check` is the local loop over what the branch changed: it
checks formatting (`just fix` applies it), builds the tests of the changed
crates and their dependents in one pass with clippy as the compiler wrapper,
runs them, and runs the repository lints that take a second.
A change to rind's private code under `rind/src/low/` skips its dependents, and
one to `rind/src/{low,mid,high}/` runs only rind's tests for the primitive
families it touches, by the map in `admin/test-scope.toml`, and skips the
dependents too unless it changes a public signature or a file other than Rust
source; a test added to
`rind/tests/`, or a primitive's new file, needs its entry there, which `just
check` checks; a crate that starts calling another family needs its entry in
the map's `[adapters]` updated, which `just check` checks too. `just check`
runs three modules at a time (`sh/dispatch.sh` lists the `CHECK_*` variables
that change that).
`just ci` runs the pre-PR gate over the same diff: the tasks in
[`quest.toml`](quest.toml) the diff reaches, through `quest test` (`sh/ci.sh`).
Its `pr` tier is the merge queue's set, which tests every crate the diff
changes and every dependent; `just ci` adds the Rust targets' other builds and
the docs (`rs-extended`), the site, and the semver marks. Quest keeps each
passing task's result on this host, keyed on what it reads, so a rerun on
unchanged inputs, such as the pre-push hook's after a `just ci`, takes
seconds. `just ci --all` runs every task over the whole tree with no reuse,
the cross, MSRV, wasm, no-std, adapter-API, constant-time, structure, Python,
patch, and `admin/build-cost` fixture tasks among them. The
full matrix runs nightly. `CHECK_MODULES=cross just ci` runs one task over the
diff. The
scheduled workflows' tools are in [TESTING.md](TESTING.md#running-the-tools),
including scoped Lean builds for proof development.

Both build their tests under the `test-fast` profile in `Cargo.toml`, a lightly
optimized dev build with assertions and overflow checks on, since the slowest
tests run minutes at `opt-level = 0`. For a bare test run, pass it as
`cargo nextest run --cargo-profile test-fast`, as `build.yml`'s CPU tiers do;
`admin/ctgrind` and the other dev builds stay unoptimized.

Run Rust tests with `cargo nextest run`, never plain `cargo test`:
`.config/nextest.toml` ends a test that runs past its profile's hang bound,
about twice the slowest healthy test, so a deadlock fails the run instead of
holding it until the job's timeout. nextest runs no doc tests, so run those as
`timeout 5m cargo test --doc`.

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

## Windows

The Lean proofs' chain, `admin/prove lean`, runs on a native Windows x86_64
host with AVX2, without nix or WSL, given:

- [Git for Windows](https://gitforwindows.org/), whose bash runs rind's
  scripts with its `perl`, `curl`, and GNU tools. `.gitattributes` checks
  every file out with the `\n` line ends those scripts need, whatever
  `core.autocrlf` says; a checkout made with `\r\n` before that rule keeps
  them until checked out again, by committing any edits and running
  `git rm -rq --cached . && git reset -q --hard`;
- [rustup](https://rustup.rs/), with the `x86_64-pc-windows-msvc` host and
  Visual Studio's C++ Build Tools, which link build scripts and the vector
  programs;
- [elan](https://github.com/leanprover/elan), which installs the Lean
  `proofs/lean-toolchain` pins;
- Python 3.11 or later as `python3` or `python` on `PATH`, such as
  python.org's, rather than the Microsoft Store's stub.

In Git for Windows' bash, `admin/prove lean` runs itself through
`admin/windows-shell`, which on first use installs the rest, the toolchains
through rustup and Charon and Aeneas under `~/.cache/rind/`, as
[TESTING.md](TESTING.md#running-the-tools) describes.
`admin/windows-shell <command>` runs any other command with the same tools,
such as `cd proofs && ../admin/windows-shell lake build`, or, with
[just](https://github.com/casey/just) installed,
`ALLOW_HOST_TOOLCHAIN=1 admin/windows-shell just check`, whose Python needs
its `python3`.

# Commits

PRs land on `main` as squash commits, so the PR title becomes the commit subject in `git log`; the body keeps the PR's commit messages and co-author trailers, not the PR description.

- Use conventional-commit subjects (`feat(rustls): ...`, `fix: ...`, `chore: ...`, `docs: ...`)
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

For Dependabot PRs, inspect the lockfile diff and confirm the PR leaves the review tools and their configuration untouched. Run `sh/cooldown.sh <base>` and `cargo vet --locked` on the PR's head for local review. Run `just ci` only in the merge queue or in a disposable VM or container with a clean home, no tokens, and no SSH agent. Dependency updates can run new build scripts and tests. Check the [prebuilt version rules](#releases) before queueing a lockfile update.
Compare `just ci-select <base>` with `CHECK_QUEUE=1 just ci-select <base>` to see which applicable checks the queue omits (`rs-extended`, `semver`, and `site` are the only ones it can). If any are omitted, run `just ci <base>` in the disposable runner before picking the PR.

Never run an outside contributor's PR (its author lacks write access) on your own host: its `justfile`, build scripts, and tests run with your credentials. Its first run is the merge queue's, after the maintainer has read it and picked it. To test trusted code on another platform, such as macOS, run the checks on a host that has it over SSH.

The scheduled workflows run as [TESTING.md](TESTING.md#scheduled-workflows) lists, or on demand with `gh workflow run <name> --ref <branch>`, a `bench` or `ctgrind` dispatch naming only what the change reaches. None of them runs on a pull request: dispatch the ones your change reaches on your branch before review. `prove` also runs on each push to main that reaches it, checking the bytes, and the HOL Light proofs and the cosimulation for inputs main has not passed. No workflow checks the Lean proofs until a self-hosted runner can: run `admin/prove lean` locally on a change that reaches them. Its proofs gate no merge: a failure on main alerts, and a release waits for them (see [Releases](#releases)).
PRs land on `main` through GitHub's merge queue, one PR at a time, as squash commits.
Queue the reviewed head with `quest merge <pr> --land <sha>` (`/quest-merge` does this).
`queue-pr.yml`'s `pull_request_target` run reports the required `Queue build / Build` check as a skipped job on each push to or edit of a pull request, a fork's included, running `main`'s copy with read access only, without checking out the PR or starting a runner; a head pushed with a `GITHUB_TOKEN` starts no run, so edit its PR's title or body to report it, and GitHub starts no `pull_request_target` run for a fork branch named like a SHA, so open that PR again from another branch. `queue.yml` runs only for the merge group, so no pull request's run can hide the group's checks. The merge group runs `just ci` against the merge group's base on the self-hosted runner, and that job's own result decides the group, unless a fork PR pushed at the group's public commit reports its skipped contexts there: accepted, since a group holds only picked PRs (see `queue-pr.yml`).
It runs `quest.toml`'s `pr` tier with no pass reused from the runner's disk (`CHECK_QUEUE` in `sh/ci.sh`): the host's Rust tests of every crate the group changes and their dependents, and the quick repository lints. Changes to the FIPS crates also check the module under its cfg and answer ACVP offline (`fips`). Changes under `admin/wasm-fixture/` also lint the fixture and published adapters for `wasm32-unknown-unknown`, where the fixture's dependencies are enabled (`wasm-fixture`). A change to the ESP32-S3's 26-bit Poly1305 (`rind/src/low/generic/poly1305_32.rs` and the helpers it inlines) or its scan (`admin/esp32s3-poly1305`) also runs the scan on both ESP32-S3 targets (`esp32s3-poly1305`), in `nix develop .#esp32s3`, whose esp toolchain `flake.nix` pins by hash. The rest of `rs` (`rs-extended`: the other targets' builds, rind's feature sets, the FIPS module on a change to rind, the doc tests, and the docs) and the slower nightly tasks run locally in `just ci` before the PR and again in `check.yml`'s nightly run, where a break two PRs make only together shows and alerts. The remaining checks, including the Intel SDE models, `regenerate`, and `prove`, run on schedule.
Beside it, `Queue build / Build aarch64 Linux` runs the group's tests natively on aarch64, on the `public-linux-arm64` runner, a VM on the maintainer's Mac mini that kixel-ai's dotfiles sets up, and is reported as skipped on pull requests the same way; main's ruleset requires its context too, so it fails the group as `Build` does.
These builds live in `.github/workflows/queue-build.yml`, which the merge group calls from `main`, so a PR's edit to it runs only after the PR lands.
A PR the queue drops for a failed build or a conflict gets a Codex fixer, which requeues it or hands it back with a diagnosis.
The admin bypass of `main`'s ruleset is for emergencies.

# AI

AI-assisted issues, pull requests, reviews, and comments are welcome.
Prefer a quest for work needing durable scope or coordination.

# Vulnerabilities

Report a vulnerability privately, as [SECURITY.md](SECURITY.md) says, never in
an issue, pull request, or quest.

# Reviews

The maintainer reviews the full release batch before approving a release-plz
PR, including the version of each prebuilt package set by hand. See
[Releases](#releases).

# Upstream

rind began as a fork of [ctz/graviola](https://github.com/ctz/graviola) and no longer tracks it: graviola's changes are not merged in, and rind is reshaped freely.
Report bugs in graviola or any other upstream rind imports, depends on, or works around as you find them, with the maintainer's OK on the text where [AGENTS.md](AGENTS.md#development) asks for it, and link each report from its `UPSTREAM.md` entry where it has one; never block on the fix.
Report a vulnerability privately, through the upstream's security policy, and link it from `UPSTREAM.md` only once it is public.
Each `Written for Graviola by ...` header is attribution; keep it on files that carry one.
When copying code under narrower terms, put the upstream copyright notice and
SPDX expression on each copy, including proof files that embed its instructions.
Add the paths to [the license manifest](admin/upstream-licenses.toml) and put
the same notices in any generator that writes them. `just check` and `just ci`
check those declarations.

When rind needs an upstream changed, by its own fix or an unmerged upstream pull request, it patches its own fork: it forks that upstream and vendors the fork's whole tree in this repository, in place of a submodule, and takes upstream's later commits by merging them into it.
Never vendor an upstream file unchanged from an older base, or only the changed files over a pinned upstream: the first reverts every later upstream commit to that file, and the second silently shadows them.
[UPSTREAM.md](UPSTREAM.md#forks) names each fork and where its list of rind's changes lives, so they can be offered upstream.
A tool rind runs rather than builds, such as Charon and Aeneas on Windows, is the exception: its fork lives in its own kixel-ai repository, which publishes release binaries that rind pins by hash.

[UPSTREAM.md](UPSTREAM.md) lists every workaround for a bug or gap in a tool or dependency rind doesn't own.
A PR that adds such a workaround adds its entry there and names the entry in the workaround's comment; a PR that drops one removes it from its entry, and deletes the entry once it lists no workaround.

# Releases

`just ci` runs `sh/semver.sh` over each published crate a PR changes ([STABILITY.md](STABILITY.md#checked-before-every-release)): a breaking change to `rind` needs `!` in the PR title, and an adapter's needs `!` with the adapter's name as the scope, as in `fix(rind-ring)!:`, or a move to its upstream's next breaking release.
A PR with any `!` also sets the next version of every adapter it changes by hand (its next patch, or its upstream's next breaking release), even when the adapter only follows a rind rename; a version already newer than the adapter's latest release tag stands.

release-plz opens a release PR from `main`, and publishing happens only when that PR merges.
release-plz manages crate versions, with the manual bumps described below.
Correct a release's notes on `main`, never with a commit on the release PR's branch: release-plz force-pushes a PR it alone wrote, but closes one carrying a commit of anyone else's and opens a new PR without it, which happens on each merge to `main` that touches a crate, so every correction would be pushed again and `just release-check` rerun.
Release-plz regenerates the notes from commit titles on every run, so a correction is input to that: a pattern in `.release-plz.toml`'s `[changelog]` that rewrites an entry's title (release-plz runs each twice, so a pattern must not match its own output), a `commit_parsers` entry that skips one, or a migration note in its `body` template, keyed on the crate and version. Setting any of those keys replaces release-plz's default for it, so restate the default's own entries beside the correction.
Delete an entry once its release ships.
It creates a GitHub Release for each tag it pushes, with its changelog entry as the body, and only rind's marked latest.
If creating one fails, the release job stops there and alerts, leaving later crates and pyrind's PyPI upload undone. Rerun the failed `Release` run, which finishes them but skips the tag already pushed, then create that tag's Release by hand with `gh release create <tag> --verify-tag --latest=false --title <tag> --notes-file <its CHANGELOG.md entry>`, passing `--latest` for rind's.
A rerun uses the workflow and scripts as of the release's commit, so when one of them caused the failure, land the fix, then run `gh workflow run release.yml --ref main -f before=<the release commit's parent>`. That run uploads whatever pyrind and pyrind-cryptography release PyPI lacks (`sh/pypi-unpublished.sh`) and publishes any crate the release left undone.
The publish job hashes the `cargo package` archive and uses that digest to check the crates.io download immediately after Cargo succeeds. It attests the verified archives in the same job, including on a partial release. A missing attestation fails the job after release-plz has finished creating tags and GitHub Releases for its successful publishes.
Rerunning the job cannot sign a crate an earlier attempt published, since release-plz skips that version and the publisher's digest stayed in that attempt's runner, so the rerun passes with it unsigned.
If a crate published but its attestation failed transiently (an index timeout, a download or signing failure, or a cancellation before signing), dispatch `gh workflow run crate-attest.yml --ref main -f crate=<crate>@<version>`. That separate workflow verifies the already-published archive against its crates.io index checksum, refuses one built from a commit off `main`'s first-parent history, and attests it under a registry-verification predicate, which records the check and claims nothing about who built the archive.
If the error says the crates.io checksum differs from the publisher's archive, crates.io holds bytes the release did not package: investigate before attesting anything.

`sh/package-preflight.sh` packages every crate the next release could publish in one `cargo package`, verifying each against its siblings' archives, so a manifest error or missing build input in a late adapter shows before `rind` uploads; it needs no crates.io credentials and uploads nothing.

A release PR merges only after `just release-check` passes at its head, so nothing publishes that the full suite has not passed.
It dispatches every scheduled workflow but `bench` and `Scorecard` on the PR's branch, so each runs its whole scheduled matrix on the head, and waits for them all, which takes as long as the slowest.
An agent merging a release PR, as `/quest-merge` does, runs it first.
It records the result as the `release-check` status on the head the runs tested, so a release-plz update to the PR needs a new run.
A release PR that raises rind's minor version also waits for a refresh of the benchmark report (maintainer, 2026-11-09), planned as a quest from `quest/m5/bench-report-refresh.md`'s last version in git history and run as [Updating this report](BENCHMARKS.md#updating-this-report) describes, so the report measures what ships.
`just ci` fails a scheduled workflow that a dispatch would not run whole.
Before a release PR's commit publishes, `release.yml`'s Proofs job waits for a `prove` run on `main` with the commit's inputs to pass (`sh/release-proved.sh`): that run checked the bytes, the cosimulation, and every HOL Light proof of the released code that main had not passed on the same inputs. It checks no Lean proof (see [TESTING.md](TESTING.md#scheduled-workflows)), so until `prove.yml` has a strict Lean job again, on a self-hosted runner, `sh/release-proved.sh` fails every release instead of publishing it unchecked ([quest](quest/m0/nightly-green/prove-lean-time-limit.md)). A failure there stops the release and alerts. After a flake, rerun that `prove` run's failed jobs, then the failed `Release` run; a real failure needs a fix on main and a new release PR.

Each published `rind-<consumer>` adapter's version begins with the breaking part of the upstream version it adapts (major.minor below 1.0, major from 1.0 on), so rind-rustls 0.23.x adapts rustls 0.23; the rest of the version is the adapter's own.
`sh/adapter-versions.sh`, in `just ci`, fails when the two drift.
An adapter's API is its upstream's, so it changes only with upstream's; the PR that moves an adapter to upstream's next breaking release sets the adapter's version to match.
release-plz cannot cap a bump: a breaking change it finds in an adapter, by cargo-semver-checks or a `!` commit that touches the adapter's files, makes its release PR propose the next breaking version, which that check then fails. `sh/semver.sh` catches the `!` in the PR that carries it.
A change that restores upstream's API fixes a bug: set its patch version by hand, and the maintainer yanks the divergent releases if needed. Hold or revert any other breaking change.
A version set by hand ahead of the published one is kept as is, and the next release PR publishes it.

A `Cargo.lock` update that changes the production dependencies of `rind-python`
needs a stable version in its `Cargo.toml` ahead of its latest release. Keep
an already pending version, and
use the planned version from an open release PR when it proposes a larger bump.
For a dependency fix alone with no release planned, set the next patch version.
Run `cargo update --workspace` after editing versions. The merge queue checks
Cargo's normal and build dependency trees with `--target all`, excluding
dev-dependencies. This covers dependencies outside the validation host,
including those selected by backend cfgs Cargo cannot map to shipped targets.
A change to a dependency used by no shipped target can still require a patch
bump.
The guard counts a release-plz changelog entry on the base branch as a
release from the moment the release PR lands.

Before approving a release PR, review the full batch of changes since
each crate's last release tag. If the batch has a breaking change and a
pending version is too low, set the required version on `main` under the
crate's version policy. For a pending pre-1.0 pyrind patch that would carry
a breaking change, raise the minor version. Check the regenerated release PR.

The release job publishes through crates.io trusted publishing, so no registry token is stored: crates.io issues a short-lived token only to `release.yml` running in the `publish` environment, which only `main` can deploy to.
Trusted publishing cannot create a crate, so the maintainer publishes a new crate's first version by hand from `main` before the release PR that would publish it merges.
Use a crates.io token scoped to `publish-new` for that crate name with a short expiry, never stored as a secret, and revoke it afterwards.
Push the tag release-plz would have made, `<crate>-v<version>` at the commit it was published from, since release-plz diffs the crate's next release, and links its notes, from that tag.
Then add the crate's trusted publisher for `release.yml` and the `publish` environment, so release-plz publishes every later version, and turn on its crates.io "require trusted publishing" setting, as every published rind crate has, so no API token can publish it.
