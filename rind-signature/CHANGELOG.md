# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [3.1.0](https://github.com/kixel-ai/rind/compare/rind-signature-v3.0.0...rind-signature-v3.1.0) - 2026-12-11

### Added

- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))
- *(rind-signature)* inherent ed25519 SigningKey::verify; streaming multipart ECDSA and ML-DSA ([#1622](https://github.com/kixel-ai/rind/pull/1622))

### Other

- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
