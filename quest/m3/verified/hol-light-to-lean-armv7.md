# [XL] rind's armv7 HOL Light proofs are ported to Lean

## Goal

Every armv7 proof in `proofs/hol-light/armv7/` (~36,400 lines as of 2026-12-10) is a Lean theorem on pyca/verified-garbage's ARMv7 instruction model, functional correctness and leakage contracts alike, about the bytes rind's build emits. Once [hol-light-to-lean](/quest/m3/verified/hol-light-to-lean.md) has also landed, `admin/prove hol-light`, `admin/prove cosim`, the fork's AArch32 model, and the DMTCP session tooling go.

## Plan

Split from [hol-light-to-lean](/quest/m3/verified/hol-light-to-lean.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit) so x86_64 and aarch64 HOL Light porting does not wait on vendoring VG's ARMv7 model or on in-flight armv7 HOL Light proofs.

- Vendor pyca/verified-garbage's ARMv7 instruction model through `admin/import-vg-models` and cosimulate it against `qemu-arm`, replacing `admin/prove cosim`'s AArch32 coverage.
- Split this quest into per-family children when it starts (AES/vpaes/bsaes, GHASH, SHA-1/SHA-2, ChaCha20/Poly1305, X25519/curves, Keccak, RSA Montgomery).
- Retire `admin/prove hol-light`, `admin/prove cosim`, the `hol-light-armv7` CI job, `common/chacha20poly1305.ml` (loaded by `proofs/hol-light/armv7/chacha_armv4.ml`), and DMTCP session tooling once no proof rests on rind's HOL Light files or the fork's AArch32 / x86 model additions (keeping `admin/prove bytes` and `/admin/hol-axioms` for upstream s2n-bignum theorems).

## Required

- [armv7 is proven](/quest/m3/verified-armv7/README.md) - finishes in-flight armv7 HOL Light proofs before porting `proofs/hol-light/armv7/` to Lean

## Related

- [rind's x86_64 and aarch64 HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean.md) - ports x86_64 and aarch64 HOL Light proofs on already-vendored VG models
