# [XS] Dependabot PRs run just ci off credentialed reviewer hosts

## Goal

Reviewing a Dependabot PR no longer runs unaudited crates' build scripts or tests on a reviewer's credentialed host, matching the outside-contributor policy in `CONTRIBUTING.md`.

## Plan

Found by the re-review of [kixel-ai/rind#1151](https://github.com/kixel-ai/rind/pull/1151) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `CONTRIBUTING.md:96` instructs whoever reviews a Dependabot PR to run `just ci` locally before the pick, while `supply-chain/config.toml` sets `dev-criteria = []` on `[policy.rind]` and leaves non-`rind` workspace crates unaudited. A Dependabot lockfile update can therefore select a new dev-dependency or build-dependency whose build script or tests execute with the reviewer's host credentials even if the PR is rejected.

Decided 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1380](https://github.com/kixel-ai/rind/issues/1380)): ✅ reviewers run `sh/cooldown.sh` and inspect the lockfile diff locally, and execute `just ci` for Dependabot PRs only in the merge queue or a credential-free disposable runner, matching the outside-contributor policy (rejected: requiring `cargo vet` audit coverage for every newly selected dev/build dependency before local `just ci`; accepting the cooldown risk and keeping local `just ci` on reviewer hosts).

- Update `CONTRIBUTING.md` (and `REVIEW.md` if it mirrors the Dependabot review rule) to require running `sh/cooldown.sh` and inspecting the lockfile diff / `cargo vet` status locally, and running `just ci` only in the merge queue or an isolated credential-free environment (VM/container with no SSH agent, tokens, or home directory).
- Check whether any local script or workflow gate assumes a human ran `just ci` locally on Dependabot PRs before queueing, and ensure the documented Dependabot review flow works cleanly with the merge queue.

## Closes

- [#1380](https://github.com/kixel-ai/rind/issues/1380)
