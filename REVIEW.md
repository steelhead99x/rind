Repository-specific review rules for `rind` (extends Quest's shared review rules, read from the base branch).

# Cryptography checks

Assume a secret leaks and hostile input breaks it until the diff shows otherwise. On every added or touched path, a breach of `AGENTS.md`'s Required rules is a finding, checked first:

- **Constant time**: trace each secret through the change; a new secret not covered by `low::ct::secret_slice` or `admin/ctgrind` is a finding.
- **Panics**: any panic reachable from caller input is a finding unless the types rule it out.
- **Coverage**: missing Wycheproof tests (where vectors exist) or differential tests (oracles in `TESTING.md`) make a primitive or encoding incomplete. Verify edges (zero, modulus, empty and maximal lengths, malformed encodings).
- **Wiping**: a missing wipe, or a wipe of anything the rules leave unwiped, is a finding.

# Adapter checks

Each third-party provider adapter lives in its own crate, exactly matches its upstream provider API, and lists unsupported operations in its README. Treat divergence as a patch-release bug.

# Dependabot

Inspect the lockfile diff and confirm the review tools and their configuration are untouched before running them on a Dependabot PR's head. Each release `sh/cooldown.sh <base>` lists is a finding until it clears `.github/dependabot.yml`'s cooldown (7 days). Its Bun lockfile updates (`site/bun.lock`, `site/deploy/bun.lock`) resolve under each directory's `bunfig.toml` `minimumReleaseAge`, which holds every package to the same 7 days. Run `cargo vet --locked` for local review. [CONTRIBUTING.md](CONTRIBUTING.md#prs) explains when to run `just ci` in a disposable runner before picking the PR.
