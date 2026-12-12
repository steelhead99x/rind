# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.6.2](https://github.com/kixel-ai/rind/compare/rind-openmls-v0.6.1...rind-openmls-v0.6.2) - 2026-12-11

### Added

- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))
- *(hpke)* [**breaking**] HPKE's post-quantum KEMs ([#1442](https://github.com/kixel-ai/rind/pull/1442))

### Other

- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
- *(release)* set rind-rustls 0.23.6, rind-openmls 0.6.2, rind-openssl 3.0.1 by hand ([#1747](https://github.com/kixel-ai/rind/pull/1747))

## [0.6.1](https://github.com/kixel-ai/rind/compare/rind-openmls-v0.6.0...rind-openmls-v0.6.1) - 2026-12-04

### Added

- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))

### Other

- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
