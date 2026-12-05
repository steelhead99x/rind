# [M] ML-KEM keygen and encaps on the iPads run as fast as aws-lc-rs's

## Goal

`mlkem{512,768,1024}-keygen` and `-encaps` on the iPad Pro M4 and the iPad mini A17 Pro take no more than 1.10× aws-lc-rs's time in a Full run, from 1.26× to 1.82× today (steelhead99x/rind#262), without slowing decaps, the combined row, or the `X25519MLKEM768` handshake on any host.

## Plan

- After [Keccak](/quest/m2/speed/ipad/keccak.md) lands, re-measure: keygen spends about two-thirds of its work in Keccak-f1600 on x86 profiles, so part of this gap may close with it. Then split what is left on an iPad between Keccak, the NTT and basemul, and sampling, with one-way and two-way permutation counts per operation from an instrumented build (`benchmarks/ipad-opt-leads.md` section 5 step 3).
- Leads (`benchmarks/ipad-opt-leads.md` section 3): fill idle Keccak lanes by batching the ninth SampleNTT state with the leftover CBD states in 768 keygen and the three-lane CBD batch in encrypt; a hybrid scalar plus NEON four-way Keccak on Apple, against two keccak2 calls; and keygen work aws-lc does not do (transposing A, boxing `Decoded`). ML-KEM-768 encaps on Apple runs verified-garbage's routine, so its row moves only with VG's Keccak or a dispatch change, measured against rind's path.
- Upstream kixel-ai/rind's quest `quest/m2/speed/mlkem768-keygen-lazy-decode.md` works on ML-KEM-768 keygen on the macOS M4 and M5 Pro (packed SHAKE128 states, eager `H(ek)`, row-order sampling). Take what it lands through the fork's upstream sync before writing a competing change here, and measure it on the iPads first.
- Keep `kpke_keygen`, `encaps_rind`, and `decaps_rind`'s Aeneas-translatable structure, update affected proofs in the same PR, and re-check ctgrind and `rind/tests/zeroing.rs`.

## Hosts

- macos - builds RindBench (steelhead99x/moq-bench-game's `rindbench/`, with `RIND_DIR` set to the branch) for iOS; the owner runs each A/B on the iPad Pro M4 and the iPad mini A17 Pro

## Required

- [Keccak on the iPads](/quest/m2/speed/ipad/keccak.md) - the SHAKE share of keygen and encaps

## Closes

- [#262](https://github.com/steelhead99x/rind/issues/262)

## Related

- [ML-KEM-1024's eight-way CBD](/quest/m2/speed/mlkem1024-cbd-8way.md) - x86 batching of the same sampler
