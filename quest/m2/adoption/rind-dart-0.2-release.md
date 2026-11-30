# [XS] Publish rind 0.2.0 and rind_cryptography 0.1.1 to pub.dev

## Goal

pub.dev lists [rind](https://pub.dev/packages/rind) 0.2.0, rind-dart's
per-algorithm libraries, and
[rind_cryptography](https://pub.dev/packages/rind_cryptography) 0.1.1, which
requires it. Until then an app can't depend on both packages: rind_cryptography
0.1.0 requires rind ^0.1.1.

## Plan

- [dart-release.yml](/.github/workflows/dart-release.yml) publishes each
  package from its tag: push `rind-dart-v0.2.0` at the `main` commit that
  made rind-dart 0.2.0, and once pub.dev lists rind 0.2.0, push
  `rind-cryptography-v0.1.1` at the same commit, since that run tests
  rind_cryptography against rind from pub.dev.
- Done when both versions are on pub.dev and both runs passed.
- Decided 2026-11-29 (maintainer, /quest-run): an agent may push the release tags, rind-dart-v0.2.0 after #1214 lands, then rind-cryptography-v0.1.1 once pub.dev lists rind 0.2.0.
