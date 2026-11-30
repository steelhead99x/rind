# [L] X25519 and Ed25519 verification run on AVX-IFMA without AVX-512

## Goal

On x86_64 CPUs that have IFMA only as AVX-IFMA (VEX encoding, ymm registers, no AVX-512, such as Arrow Lake), X25519 and Ed25519 verification run pyca/verified-garbage's IFMA routines re-encoded for VEX instead of s2n-bignum's mulx ones, where the check in the Plan shows the win on an idle host. The re-encoded bytes are not VG's proven ones, so the tier lands unproven with [its proof planned](/quest/m4/verified/avx-ifma-curve25519.md). Every other CPU keeps the routine it runs now. If Ed25519 verification measures under 5% faster, this quest keeps only X25519; if both do, its PR records the measurement and deletes the quest.

## Plan

[steelhead99x/rind#178](https://github.com/steelhead99x/rind/pull/178) (`perf/avx-ifma-curve25519`, a fork PR, draft) carries the work. VG's `vg_x25519_ifma` and Ed25519 verification routines take 0.5 to 0.7 of s2n-bignum's time on Zen 4, but rind gates them on `avx512ifma`, so a CPU with only AVX-IFMA (CPUID.7.1:EAX bit 23) runs the slower routine.

Measured in #178 on a Core Ultra 9 275HX (Arrow Lake: AVX-IFMA, no AVX-512), one binary for both variants (`RIND_CPU_DISABLE_avxifma=1` selects the mulx path), A and B interleaved, `rind-bench` against aws-lc-rs in the same run, microseconds per operation. The host was busy, so only 1 round for X25519 and 3 for Ed25519 pass the 1.02 control rule, against the 5 required, and every figure is indicative:

| operation | core | mulx (A) | AVX-IFMA (B) | B over A | aws-lc-rs |
|---|---|---:|---:|---:|---:|
| X25519 generate and agree | E-core, best quiet pair | 35.7 | 26.15 | 0.73 | 37.24 |
| Ed25519 verify | E-core, best quiet pair | 30.02 | 27.29 | 0.91 | 42.22 |
| X25519 | P-core, round 2 (8 rounds, 1 clean) | 20.39 | 18.68 | 0.916 | 22.38 |
| Ed25519 verify | P-core, round 2 | 17.65 | 15.48 | 0.877 | 25.17 |

Over all 8 P-core rounds, unfiltered, B over A has a median of 0.93 (0.81 to 1.01) for X25519 and 0.89 (0.72 to 0.98) for Ed25519 verify. Against aws-lc-rs, X25519 goes from 0.96 to 0.70 on the E-core and Ed25519 verification from 0.71 to 0.65. Zen 5 never takes this tier: it also has AVX-512 IFMA, which dispatch picks first.

Decided 2026-11-29 (maintainer, /quest-run): the unproven re-encoded tier: ✅ A, take the VEX re-encoding where it is measurably faster, and plan a follow-up quest to verify it, as AGENTS.md's rule allows useful rewritten assembly to land unproven only with a planned proof (rejected: B wait for VG's VEX variants, C X25519 only). The follow-up is [the proof quest](/quest/m4/verified/avx-ifma-curve25519.md), added in this PR.

What makes the tier unproven: the converted routines are not VG's proven bytes. `admin/avx-ifma/convert.py` re-encodes 335 instructions of the ladder and 517 of the verification equation from EVEX to VEX, renames the ladder's three ymm16 to ymm18 accumulators onto registers dead across their range, and spills one around the range where none is (28 spills into a 96-byte frame the ladder allocates; #178 also zeroes that frame before each of its 11 `ret`s, which the port drops, since AGENTS.md wipes no stack temporary the rewrite itself adds and the wipe exception covers only a wipe proven upstream code builds in). Nothing proves the output equal to the input. AGENTS.md's rule is to run the fastest source and plan its proof; this is that case, with one more wrinkle: the verified ✓ for `x25519-ecdh`, and for `ed25519-verify` only if verification takes the tier too, is lost on the hosts that take it until [its proof quest](/quest/m4/verified/avx-ifma-curve25519.md) lands. Of the benchmark hosts that is only `desktop`, whose column BENCHMARKS.md then shows without that ✓; #178 counted 5 columns only because the saved CPUID records lack the bit, which the change below fixes.

Decision rule, measured on `desktop` with no other work running (a P-core pinned, then an E-core), `main` against #178 merged with `main`, interleaved, 5 rounds with the aws-lc-rs control within 1.02. `desktop`'s Core Ultra 7 270K Plus has AVX-IFMA: CPUID leaf 7, subleaf 1 returned EAX `0x44c009d7` on 2026-11-29, bit 23 set, although Linux 7.0's `/proc/cpuinfo` prints no `avx_ifma` flag, so read the bit, not the flag, and confirm the B variant takes the tier before timing it:

- Take X25519 if it is at least 5% faster than at `main` and Wycheproof, the differential tests, and `admin/ct-sde` pass on the tier. #178's P-core median is 7%, its E-core 27%.
- If X25519 falls under 5%, this quest and [its proof quest](/quest/m4/verified/avx-ifma-curve25519.md) close, whatever Ed25519 measures.
- Take Ed25519 verification only if it is also at least 5% faster. Below that, dispatch X25519 only, and drop the verification routines and their converter output.
- Refuse it, delete this quest and [its proof quest](/quest/m4/verified/avx-ifma-curve25519.md), and record the numbers in ALGORITHMS.md if both fall under 5%: the weight of a generator, 12,000 lines of generated assembly, and a lost ✓ is not worth less than that.

If taken, #178's changes land as it carries them:

- `admin/avx-ifma/convert.py`, run by `admin/avx-ifma/generate`, which `admin/regenerate` calls so CI catches drift, produces `rind/src/low/x86_64/avx_ifma/` from VG's vendored `vg_x25519_ifma`, `vg_x25519_exchange_ifma`, `vg_ed25519_verify_equation_ifma`, and `vg_ed25519_verify_avx2_ifma` (the variant without SHA-512 instructions). The output is byte-identical under binutils 2.41 and 2.46. VG's base-point and signing routines use 512-bit registers and stay on s2n-bignum.
- `cpu` gains `avxifma`; `Curve25519AvxIfma` and an aarch64 stub as for `Curve25519Ifma`; `adx_mux::curve25519_x25519` and `mid::ed25519` pick it after the AVX-512 tier. `RIND_CPU_DISABLE_avxifma` is its override, and `build.yml` gains a tier with it denied.
- The ladder allocates its 96-byte frame at entry (`lea -96(%rsp),%rsp`), not the red zone, since Windows has none. A test reads the generated sources for any `(%rsp)` access below the stack pointer.
- Constant time: `admin/ct-sde x25519_avx_ifma` under the Arrow Lake model (`-arl`) gave identical 187,933-line traces for two seeds and differs on the planted leaks; Ed25519 verification takes only public inputs. `admin/ctgrind` cannot cover the tier (valgrind hides ADX, so it is never taken), and `admin/ct-binsec` denies `avxifma` untested.
- The unproven tier shows in `benchmarks/verified.toml` only where dispatch selects it: both existing proven paths (AVX-512 IFMA, and s2n-bignum's mulx) stay eligible for the ✓, and the saved CPUID records are updated so a host that lacks `avxifma` still matches. Only a host with `avxifma` set and `avx512ifma` clear loses the ✓ for X25519, and for Ed25519 verification only if it takes the tier, and ALGORITHMS.md marks that tier with ⚡, not ✓.
- Differential: 100,000 X25519 and 10,000 Ed25519 verifications against aws-lc-rs, 0 mismatches and the same result digest with the tier and with it denied; 200 tier tests pass both ways. A second run on 1,000,000 X25519 and 100,000 Ed25519 gave the same.

The proof is not this quest's: [its own quest](/quest/m4/verified/avx-ifma-curve25519.md) proves the converter's output equal to VG's Lean-modelled bytes, or, if VG ships VEX variants first, which supersede `admin/avx-ifma`, composes their theorems through the wrapper and dispatch, as that quest says.

Not covered by #178: Windows runs (CI only), the aarch64 stub build, `admin/regenerate` in CI, BINSEC, and a P-core re-run on an idle host.

Intel's cores that downclock for 512-bit vectors (Skylake-SP through Tiger Lake) are a 512-bit concern [PLATFORMS.md](/PLATFORMS.md) records: this quest adds a tier for cores that have no AVX-512 at all, and runs ymm registers only, so it never meets that. The speed epic's list of work left out raises an RSA tier on AVX-IFMA; this is X25519 and Ed25519 only, and the same evidence caution applies: that quest was left out for lack of an A/B, and this one has one.

## Hosts

- linux - `desktop`, the AVX-IFMA host the decision rule measures on, runs Ubuntu

## Related

- [x86_64's dual RSAZ IFMA exponentiation is proven](/quest/m4/verified/rsa-x86-ifma.md) - the other proof work on IFMA kernels
