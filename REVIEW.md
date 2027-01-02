Repository-specific review rules for `rind` (extends Quest's shared review rules, read from the base branch).

# Cryptography and adapter checks

Assume a secret leaks and hostile input breaks it until the diff shows otherwise. On every added or touched path, a breach of [AGENTS.md's Required rules](AGENTS.md#required) is a finding, checked first. Check that tests cover the edges: zero, the modulus, empty and maximal lengths, and malformed encodings.

# Dependabot

Inspect the lockfile diff and confirm the review tools and their configuration are untouched before running them on a Dependabot PR's head. Each release `sh/cooldown.sh <base>` lists is a finding until it clears `.github/dependabot.yml`'s cooldown. Run `cargo vet --locked` for local review. [CONTRIBUTING.md](CONTRIBUTING.md#prs) explains when to run `just ci` in a disposable runner before picking the PR.
