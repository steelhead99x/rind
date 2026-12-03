# [S] Release attests only crates it published

## Goal

`.github/workflows/release.yml` signs SLSA provenance only for `.crate` archives published by that workflow (matched by publisher-recorded archive digest, never by `.cargo_vcs_info.json` commit SHA alone), and refuses any dirty or manually uploaded archive.

## Plan

Found by the re-review of [kixel-ai/rind#1040](https://github.com/kixel-ai/rind/pull/1040) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `sh/released-crates.sh` (lines 32 to 45) downloads crates.io archives and selects every crate whose `.cargo_vcs_info.json` `.git.sha1` matches a commit in the Release run's range, ignoring `.git.dirty` and who published it. A crate published by hand (such as a new crate's first version, which `CONTRIBUTING.md` publishes manually) at a commit in that range would be falsely attested as built by the workflow.

- Record each published archive's name, version, and SHA-256 digest in an immutable artifact/manifest emitted by the trusted publish job (`cargo publish` / `release-plz release`), and verify the downloaded archive digest against that manifest before signing attestation.
- Also reject any `.crate` archive whose `.cargo_vcs_info.json` has `dirty: true` as defense in depth.
- On workflow retries after a partial publish, attest only archives whose digests appear in the publish job's recorded manifest; if evidence cannot be recovered for an archive, leave it unattested rather than attributing a manual upload to the retry.
- Coordinate with [release-gate](/quest/m0/release-checks/release-gate.md)'s `release.yml` updates and cover dirty, manually published, and clean workflow-published cases in script tests.

## Related

- [release-gate](/quest/m0/release-checks/release-gate.md) - updates `release.yml` and `sh/released-crates.sh` for `stable`

## Closes

- [#1392](https://github.com/kixel-ai/rind/issues/1392)
