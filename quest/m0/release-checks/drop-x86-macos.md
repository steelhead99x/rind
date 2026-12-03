# [S] x86_64 macOS leaves rind's CI and release artifacts

## Goal

No rind workflow runs on an x86_64 macOS runner (`macos-15-intel`, `macos-13`), and no release ships an `x86_64-apple-darwin` artifact: no pyrind wheel and no rind-dart prebuilt library. The docs that list supported and tested platforms say x86_64 macOS is no longer tested or shipped. The next release's notes say so, through a changelog entry in each affected crate or package.

Non-goals: removing rind's x86_64 Apple code, which the x86_64 iOS simulator (`x86_64-apple-ios`) still builds; the prove job's cross-compiled Mach-O byte check (`admin/apple-bytes`), which reads object code without a macOS runner.

## Plan

Decided 2026-12-01 by the maintainer: ✅ drop x86_64 macOS (`macos-15-intel`, `macos-13`, `x86_64-apple-darwin`) from CI, release checks and release artifacts. This is a user-visible platform drop, so the release notes must mention it.

What changes, from a search of the tree on 2026-12-01 (`grep -rn 'macos-15-intel\|macos-13\|x86_64-apple-darwin'`):

- `build.yml`: the `build (macos-15-intel, stable)` row (95 minutes median, the second-longest release leg) and the `dart (macos-15-intel)` row.
- `python.yml`: the `macos-15-intel` / `x86_64-apple-darwin` wheel. Intel Mac users of pyrind then get the sdist and build it themselves, if their toolchain can.
- `dart-libraries.yml`: `x86_64-apple-darwin` in the Apple library's targets, so rind-dart's prebuilt macOS library is arm64 only. Keep `rind-dart/hook/build.dart`'s `(OS.macOS, Architecture.x64)` mapping for building from source, untested, and make sure a missing prebuilt library falls back to that build or fails with a message naming the platform drop, never a bare missing-file error. Update `rind-dart/test/hook_test.dart` to match.
- Docs: `PLATFORMS.md` (CI tests macOS on `aarch64` only, and x86_64 macOS joins the untested targets), `README.md`'s platform paragraph, `rind-python/README.md` ("macOS on x86_64 and Apple silicon"), `rind-dart/README.md`'s Platforms section, and `.config/nextest.toml`'s doc-test bound comment, which names `macos-15-intel` as its slowest runner (re-measure the bound on the remaining runners).
- `flake.nix`'s `x86_64-apple-darwin` target in the prove shell stays: `admin/apple-bytes` cross-compiles it to check the proofs cover the Mach-O bytes, which the x86_64 iOS simulator shares.
- Changelogs: a note saying x86_64 macOS is no longer tested, naming the artifact that no longer ships, in rind's (whose tested platforms change), pyrind's and rind-dart's (whose artifacts this drops) release notes. release-plz regenerates `rind/CHANGELOG.md` and `rind-python/CHANGELOG.md` from commit titles, so hand edits there never reach a release: give rind and pyrind the note through `.release-plz.toml`'s `[changelog]` (a migration note in its `body` template keyed on the crate and version, as CONTRIBUTING.md's Releases section describes). `rind-dart/CHANGELOG.md` is hand-maintained, so its note goes under its unreleased section.

Verify: `grep -rn 'macos-15-intel\|macos-13' .github` is empty; the release checks and a scheduled batch run with no Intel macOS job; `sh/release-check.sh --check` (or its replacement from [release-gate](/quest/m0/release-checks/release-gate.md)) passes.
