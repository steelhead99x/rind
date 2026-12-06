# [M] ML-DSA-65 keygen and load-verify on the iPads run as fast as aws-lc-rs's

## Goal

`mldsa65-keygen` and `mldsa65-load-verify` on the iPad Pro M4 and the iPad mini A17 Pro take no more than 1.10× aws-lc-rs's time in a Full run, from 1.63× to 1.91× today (steelhead99x/rind#263), keeping sign and plain verify, which already lead on every device, where they are.

## Plan

- After [Keccak](/quest/m2/speed/ipad/keccak.md) lands, re-measure: ExpandA is about 75 keccak2 calls per ML-DSA-65 keygen or key load, and tr is about 15 one-way permutations, so these rows move with it. Plain verify, which pays neither in the timed step, is ahead, which fits.
- Leads for what remains (`benchmarks/ipad-opt-leads.md` section 4): keygen allocates and zero-fills 47 polynomials and runs 2K extra NTTs only to cache the signing expansion (build it on first sign instead, which needs a `no_std` once-cell that keeps the key `Sync` and is wiped with it, so `rind/tests/zeroing.rs` still passes; measure that against expanding eagerly on load first); load-verify's first verify zero-fills a 30 KiB `vec!` that `expand_a` overwrites; tr's absorb could ride in ExpandA's half-empty last four-way batch; and check whether LLVM vectorises the portable `mldsa_reduce` for `aarch64-apple-ios`.
- The two constant-time notes in that document's section 6 are review notes, not part of this quest; leave them unless a change here touches those lines.
- Re-check the ACVP and Wycheproof vectors, the differential tests against aws-lc-rs and libcrux, ctgrind, and `rind/tests/zeroing.rs` for any lazily built key state.

## Hosts

- macos - builds RindBench (steelhead99x/moq-bench-game's `rindbench/`, with `RIND_DIR` set to the branch) for iOS; the owner runs each A/B on the iPad Pro M4 and the iPad mini A17 Pro

## Required

- [Keccak on the iPads](/quest/m2/speed/ipad/keccak.md) - the SHAKE share of keygen and key loading

## Closes

- [#263](https://github.com/steelhead99x/rind/issues/263)
