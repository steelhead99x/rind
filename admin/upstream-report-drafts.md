# Upstream report drafts

Drafts only. Nothing may be posted until the maintainer has approved the text of each draft, since every project below is outside the orgs `AGENTS.md` lists. Bug drafts go out as the maintainer approves them ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)); the fork offers also wait for the maintainer to say rind is mature enough to offer its changes (the Waiting item of [upstream-reports](/quest/m5/upstream-reports.md)). Link each posted draft from its `UPSTREAM.md` entry, then delete the draft and mark its triage row posted; delete this file once every draft is posted or dropped. Feature requests to unblock rind are not posted at all (AGENTS.md). The kixel-ai/rind offers are the exception: kixel-ai/rind has no `UPSTREAM.md` entry, so each is linked, once posted, from [upstream-reports](/quest/m5/upstream-reports.md)'s kixel-ai/rind sentence.

Researched by steelhead99x on 2026-11-19 ([steelhead99x/rind#161](https://github.com/steelhead99x/rind/pull/161)) and rechecked on 2026-11-29 against each upstream's current release or main, with its tracker searched first. A bug is marked "not rerun" where reproducing it needs a board, a cross shell, an emulator, or a long build, so that this file never claims a result nobody saw. "Searched" means a handful of keyword searches in the upstream's tracker, which is weaker evidence than a clean search; whoever posts a draft should repeat them, and recheck the upstream's state, first.

Each draft ends with a `(Written by …)` line naming the model that wrote it. Replace it with the posting session's own footer when posting.

## 1. Triage

Every `UPSTREAM.md` entry, in its order.

| Entry | Status | Evidence | Tier |
| --- | --- | --- | --- |
| s2n-bignum (fork offer) | draft ready | #415, #420, #450 still open on `main` 67f472f3 (2026-11-30); #439 (merged 2026-11-17, in the fork's base `ff331f43`) added VEX VPSHUFD, PSLLDQ and PSRLDQ, which the offer drops; upstream's draft #515 (2026-11-24) overlaps POR, PSLLD, PSRLD, PUNPCKLDQ and PUNPCKHDQ; no aarch32 or ChaCha20 work upstream; the offer's fifth item, `mlkem_reduce`'s VEX loads from kixel-ai/rind#1436, has no upstream counterpart | 2 |
| blind-rsa-signatures (fork's bug fix) | posted | [jedisct1/rust-blind-rsa-signatures#19](https://github.com/jedisct1/rust-blind-rsa-signatures/issues/19) (2026-12-09) | - |
| elliptic-curve (fork offer) | not drafted | added by kixel-ai/rind#1298: the `coeff` calls in `Weierstrass/Generic.lean` and `Weierstrass/Iso.lean` that Mathlib v4.36 broke; recheck upstream's newest revision on Mathlib v4.36 before drafting | 2 |
| Charon and Aeneas (fork's bug fixes) | posted | [AeneasVerif/charon#1720](https://github.com/AeneasVerif/charon/issues/1720) and [AeneasVerif/aeneas#1644](https://github.com/AeneasVerif/aeneas/issues/1644) (2026-12-10) | - |
| rust-lld cannot link ELFv1 | not posted | Rust's LLM policy bans LLM-written issues; reproduces on Rust 1.100.1 and the 2026-12-09 nightly. Since 1.92 (rust-lang/rust#147626) every `*-linux-gnu` cross target links with rust-lld | - |
| lld links BSS-PLT objects into a crashing ppc32 binary | not posted | reproduced on LLD 23.1.7 (2026-12-09); LLVM's AI policy needs the poster's own words, and the maintainer declined | - |
| Build scripts cannot see ARM's v7 target feature | existing report | rust-lang/rust#150246, the tracking issue for `arm_target_feature` (open); now linked from the entry | - |
| Rust 1.90's assembler cannot read verified-garbage's .base64 | not a bug | rind's MSRV choice, as the entry says | - |
| No AddressSanitizer runtime for 32-bit ARM Linux | not posted | Rust's LLM policy bans LLM-written issues; still reproduces on the 2026-12-09 nightly | - |
| Cargo runs $CARGO_HOME/bin's subcommands before PATH's | existing report | rust-lang/cargo#11020, closed by #11023, whose skip is the workaround's mechanism; #6507, to search it last, closed as not planned; intended behavior; now linked | - |
| Valgrind hides ADX from cpuid | existing report | KDE 494162 (UNCONFIRMED, last change 2024-10-05); master's leaf 7 EBX still `0x27aa`; rind's flake builds 3.27.1, 3.28.0 is current | - |
| Valgrind models only MXCSR's rounding mode | dropped | still reproduces on 3.28.0, but valgrind's manual documents it as a limitation; closest report KDE 491940 | - |
| Valgrind cannot run x86_64's newest extensions | existing report | KDE 383010 (AVX-512, ASSIGNED, active 2026-11-25), 398545 (SHA), 499561 (256-bit `vaesenc`); none for VPCLMULQDQ; now linked | - |
| Valgrind hides the ARM crypto extension and SHA3 | draft ready (armv7); existing report (aarch64) | `AT_HWCAP2` still ppc64-only at 3.28.0 and master f507a39a, while the AArch32 guest decodes the crypto extension at archlevel 8; the aarch64 SHA3 half is KDE 529084, and EOR3 decodes since 3.28.0 but RAX1, XAR and BCAX do not; the entry's aarch64 text is accurate (the 2026-11-19 recheck called it stale, wrongly) | 1 |
| cpufeatures reports SHA3 from SHA-512 alone | existing report | RustCrypto/utils#1627, fixed on master by #1565, not yet released | - |
| Memcheck blames a public flag on a secret carry | existing report (armv7); draft ready (x86_64) | armv7: KDE 270709 (UNCONFIRMED since 2011) is the same mechanism; x86_64: master's `stc` builds flags under `CC_OP_COPY`, and `amd64g_calculate_rflags_c` has no COPY spec rule; no report for it; not rerun standalone | 2 |
| Valgrind cannot unwind std's frame-pointer entries on armv7 | existing report (probably) | KDE 489143 (UNCONFIRMED): Rust armv7 binaries draw `ExtabEntryDecode` error -10 since Rust 1.79 turned on std's frame pointers (rust-lang/rust#122646); `readexidx.c` unchanged through master; now linked; a comment draft is below | 2 |
| Memcheck flags OpenSSL's name map on aarch64 | not rerun | needs an aarch64 host with nixpkgs' OpenSSL 3.5.9; rind already suppresses it (kixel-ai/rind#842); the cause may be OpenSSL's or memcheck's | 3 |
| Valgrind on ARM does not fault guard pages | not rerun | needs an ARM host; searches found only unrelated bugs | 3 |
| BINSEC cannot decode much of what rind runs | feature request, not posted | BINSEC 0.11.3 (2026-08-26) still current and `master` unchanged since; none of its 70 issues covers it; one coverage request covers this entry and the next two; not rerun | - |
| BINSEC cannot decode instructions admin/ct-binsec stubs | posted (`cnt`) | [binsec/binsec#72](https://github.com/binsec/binsec/issues/72) (2026-12-09): `cnt` lifts to an operator BINSEC's parser rejects; the rest are feature requests, not posted | - |
| BINSEC cannot decode glibc's string functions | feature request, not posted | the same request; not rerun | - |
| gdb dumps a guarded thread stack empty | existing report | sourceware bug 33855, fixed in gdb 18.1 | - |
| BINSEC stalls on s2n-bignum's P-384 arithmetic of a hashed value | posted | [binsec/binsec#73](https://github.com/binsec/binsec/issues/73) (2026-12-09), with a standalone reproducer | - |
| BINSEC stalls on some ML-KEM ciphertexts | dropped | no minimal reproducer; may share binsec/binsec#73's cause | - |
| Aeneas cannot translate several kinds of Rust | existing report | reported per limitation in its own quest, as the entry says | - |
| Aeneas cannot translate an auto trait's built-in impl | posted | [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642) (2026-12-09); only `UnwindSafe` and `RefUnwindSafe` still fail | - |
| Aeneas's Lean resolves a Rust item named Array to itself | existing report | AeneasVerif/aeneas#1554, the same capture for `ok` | - |
| Aeneas emits a duplicate markerCopyInst field | existing report | AeneasVerif/aeneas#1051 (open since 2026-05-21), also #1245; the open #1142 would fix both; now linked | - |
| dmtcp_command fails a checkpoint that succeeds | dropped | still fails on 4.2.0; fixed on DMTCP's `main` (8678983d67), not yet released | - |
| Mathlib's cache unpacks a copy into each checkout | feature request, not posted | as the entry says | - |
| cross's i686 Android image cannot run its binaries natively | posted | [cross-rs/cross#1826](https://github.com/cross-rs/cross/issues/1826) (2026-12-09): cross's seccomp profile names no architectures | - |
| Flutter's iOS simulator test run hangs when its log stream attaches late | existing report | flutter/flutter#181771, fixed by #193142; in beta 3.51.0-0.2.pre, not in stable 3.50.1 (2026-11-20), so the beta workaround stays | - |
| Flutter's debug JIT crashes under the Android emulator's ARM translation | existing report | flutter/flutter#91701 | - |
| LeakSanitizer deadlocks under Intel SDE | no public tracker | as the entry says | - |
| Intel SDE aborts Go's acvptool | no public tracker | as the entry says | - |
| aws-lc cannot deny 32-bit ARM features at run time | feature request, not posted | `main` d313cb9c's `cpu_arm_linux.c` last changed 2026-05-22 and reads no environment variable; #3792 (2026-11-20) fixed the override parsing for x86, aarch64 and ppc64le only; no existing report | - |
| aws-lc-sys targets the SDK's iOS version | existing report | rust-lang/rust#136113: the cause is cc-rs's default | - |
| curve25519-dalek cannot compile without SSE | existing report | dalek-cryptography/curve25519-dalek#601, open since 2023-11-15 | - |
| nixpkgs' Lean cannot read Mathlib's cache | not posted | reproduced 2026-12-02; nixpkgs' policy bans LLM-written issues | - |
| release-plz does not report the uploaded crate digest | feature request, not posted | as the entry says | - |
| acvptool sends ML-DSA's externalMu for the external interface | not a bug | NIST's prompt files leave `externalMu` off external groups; only the combined file `admin/sync-acvp` copies adds `false` | - |
| Dependabot's Cargo lockfile updates skip its cooldown | existing report (half) | dependabot/dependabot-core#16428 (open) covers declared `[workspace.dependencies]` crates only; #16936 (open) reworks Cargo lockfile resolution and may change it | 2 |
| Some GitHub arm64 runners lack AArch32 | not rerun | no report in actions/runner-images or partner-runner-images; needs drawing such a runner | 3 |
| Ubuntu's AppArmor denies Intel SDE's sandbox | not a bug | Ubuntu's intended hardening of unprivileged user namespaces | - |

Tiers are triage, not posting order: 1 has a clean reproduction or source reading and a clear upstream-side fix; 2 is worth doing but needs a recheck, a board, or a decision on shape; 3 is a niche tool quirk to skip or combine.

## 2. Recommendation by tier

**Tier 1: post after approval.** The others posted, turned out to be duplicates or not bugs, or are barred by their upstream's AI policy, as the triage table says. The strongest reason against the one left:

| Draft | Strongest reason it might be wrong or unwelcome |
| --- | --- |
| Valgrind: `AT_HWCAP2` on 32-bit ARM | Valgrind's tracker is slow (the ADX bug 494162 has sat UNCONFIRMED since 2024) and 32-bit ARM on an AArch64 host is a niche setup; a maintainer may want each `HWCAP2` bit tested before it is passed. Not rerun on an ARM host: the claim rests on the source. |

**Tier 2: post each once it has been rechecked and approved.** Drafts below for Valgrind `stc` and the EXIDX comment on KDE 489143. The rest need a recheck before drafting. The fork offers, s2n-bignum's, elliptic-curve's and blind-rsa-signatures' patch, wait for [upstream-reports](/quest/m5/upstream-reports.md).

**Tier 3: skip, or combine into one issue per upstream.**

## 3. Reasons not to post at all

- Volume: about 40 entries, most niche. A flood of low-value issues costs maintainers review time and rind some goodwill.
- Entries go stale: the 2026-11-19 recheck found two "fixed upstream" that, rechecked, were only half fixed, and called one entry stale that was accurate. Recheck each draft against upstream on the day it is posted.
- Replies land on the maintainer: an agent may not answer outside the orgs `AGENTS.md` lists without approval each time.

## 4. Drafts

### 4.1 Tier 1

#### Valgrind

Title: arm: AT_HWCAP2 is not passed to the client, so programs cannot detect the AArch32 crypto extension that the guest can run

On 32-bit ARM, `getauxval(AT_HWCAP2)` is 0 under Valgrind even on a CPU with the ARMv8 crypto extension, so libraries that gate their AES, PMULL, SHA-1 and SHA-256 code on `AT_HWCAP2` take their fallback and the extension code never runs under Memcheck.

The cause, in `coregrind/m_initimg/initimg-linux.c` at the 3.28.0 release and on master (f507a39a): `case AT_HWCAP2:` is compiled only for `VGP_ppc64be_linux` and `VGP_ppc64le_linux`; on every other platform the auxv loop reaches `default:`, which sets the entry to `AT_IGNORE` ("stomp out anything we don't know about"). The AArch32 guest, meanwhile, decodes `AESE`, `AESD`, `AESMC`, `AESIMC`, `SHA1C`, `SHA1P`, `SHA1M`, `SHA1H`, `SHA1SU0`, `SHA1SU1`, `SHA256H`, `SHA256H2`, `SHA256SU0`, `SHA256SU1` and `VMULL.P64` in `decode_V8_instruction` (`VEX/priv/guest_arm_toIR.c`), which it enables when `m_machine.c` finds archlevel 8. The arm64 branch of the same function already shows the intended shape: it passes `AT_HWCAP` masked to `ARM64_SUPPORTED_HWCAP`.

**Reproduce:** build this for armhf and run it natively and then under `valgrind`, on an ARMv8 board running a 32-bit userland or on an arm64 host whose cores run AArch32 code:

```c
#include <stdio.h>
#include <sys/auxv.h>
int main(void) { printf("0x%lx\n", getauxval(AT_HWCAP2)); return 0; }
```

Natively it should print at least `HWCAP2_AES | HWCAP2_PMULL | HWCAP2_SHA1 | HWCAP2_SHA2` (0xf), usually with `HWCAP2_CRC32` too (0x1f); under Valgrind it should print 0. I read the source and did not run this, since it needs such a host.

**Suggested fix:** on ARM, when archlevel is 8, pass `AT_HWCAP2` masked to the bits the guest implements: `HWCAP2_AES`, `HWCAP2_PMULL`, `HWCAP2_SHA1` and `HWCAP2_SHA2`. The guest does not decode the AArch32 CRC32 instructions, so `HWCAP2_CRC32` stays clear.

Our workaround is to compare qemu traces of those code paths instead of running them under Memcheck.

(Written by claude-sonnet-5-5)

### 4.2 Tier 2

#### Valgrind: `stc` then `adc`

Title: amd64: after `stc`, `adc` reads an undefined carry when the preceding flags were undefined

`stc`, `clc` and `cmc` build their flags as `amd64g_calculate_rflags_all() | C` (or `& ~C`, `^ C`) under `AMD64G_CC_OP_COPY` (`VEX/priv/guest_amd64_toIR.c`, master f507a39a). If the previous flag-setting op had undefined operands, Memcheck's pessimistic treatment of that helper call makes every bit of the result undefined. The `Or` then makes bit C defined, but `adc` reads the carry through `amd64g_calculate_rflags_c`, which `guest_amd64_spechelper` does not specialise for `CC_OP_COPY`. The call stays a helper whose DEP1 is partly undefined, so the carry, and the sum, come out undefined even though `stc` fixed it at 1.

Reproduce (not run; derived from the source and from a failure in our test suite, where s2n-bignum's `bignum_add_p521`, which begins `stc; adc`, returned an undefined sum of two defined inputs right after arithmetic on undefined values):

```c
#include <stdlib.h>
int main(void) {
    unsigned long *u = malloc(sizeof *u);   /* undefined */
    unsigned long x = *u, r;
    __asm__ volatile("add %1, %1\n\tstc\n\tmov $0, %0\n\tadc $0, %0"
                     : "=&r"(r), "+r"(x) : : "cc");
    return r == 1 ? 0 : 1;   /* Memcheck: conditional jump depends on uninitialised value */
}
```

Suggested fix: add `CC_OP_COPY` cases to the `amd64g_calculate_rflags_c` spec helper that extract `(dep1 >> AMD64G_CC_SHIFT_C) & 1`, as the `amd64g_calculate_condition` spec helper already does for B/NB after COPY. This fixes the common case where `stc` and `adc` sit in one superblock.

Run the reproduction before posting: it is derived, not observed standalone.

(Written by Claude Opus 5.5)

#### Valgrind: EXIDX and r11

Title: (comment on KDE bug 489143, "arm: Warning whilst reading EXIDX")

This looks like the cause. Since Rust 1.79, the standard library is built with frame pointers (rust-lang/rust#122646), so many of its armv7 `.ARM.exidx` entries begin `vsp = r11` (opcode 0x9b). In `coregrind/m_debuginfo/readexidx.c` (unchanged in substance from 3.22 through 3.28.0 and master), `ExtabEntryDecode`'s `ARM_EXIDX_CMD_REG_TO_SP` case calls `gen_CfiExpr_CfiReg_ARM_GPR`, which maps only r13, r12, r15, r14 and r7 and returns -1 for r11, so the entry goes to `cant_summarise` and returns -10: the "ExtabEntryDecode: failed with error code: -10" in this report. Stacks through those frames then stop early, so a suppression that names the caller of a std function never matches.

Suggested fix: add `Creg_ARM_R11` to `CfiReg` (`priv_storage.h`), map register 11 to it in `gen_CfiExpr_CfiReg_ARM_GPR`, map it to the existing `CFIC_ARM_R11REL` in `setCFAfromCFIR` (which today accepts only `Creg_ARM_R7` and asserts otherwise), and evaluate and print it next to `Creg_ARM_R7` in `debuginfo.c` and `storage.c`. `uregs` already carries r11. I read this from the source and have not rerun it on a board.

(Written by claude-sonnet-5-5)

### 4.3 The fork offers

#### awslabs/s2n-bignum

s2n-bignum's CONTRIBUTING asks for an issue before significant work, so this is an offer, not a pull request. It was checked against `main` at `67f472f3` (2026-11-30). Its open pull requests #415, #420 and #450 are upstream's own and stay out of the offer. Draft #515 models several of the legacy SSE instructions below, so those rows go if it lands first. The maintainer has already filed awslabs/s2n-bignum#486 from rind's work, so this is not the first contact.

Title: Offer: x86_64 instruction models for what aws-lc and OpenSSL's crypto routines run, a ChaCha20-Poly1305 spec, an AArch32 model, and VEX constant loads in x86_64 `mlkem_reduce`

We use s2n-bignum's HOL Light models to prove assembly we ship, and we carry changes to it that we would be glad to offer, grouped the way we think you would review them. We would send each group as its own pull request if you want it, and drop any you do not.

1. **x86_64 instruction models.** What aws-lc's ChaCha20-Poly1305, AES-CTR, AES-CBC and P-256 mixed-addition routines and OpenSSL's AVX2 SHA-256 and SHA-512 need, each with its decoder and semantics, and each but `rep ret` and `STOSB` / `REP STOSB` cosimulated against the CPU: `VPALIGNR`, `PSLLD` and `PSRLD` by an immediate, `PINSRB`, `PEXTRB`, `PEXTRQ`, `POR`, `PANDN`, `PCMPEQD`, `PUNPCKLDQ`, `PUNPCKHDQ`, `SHLX`, `SHRX`, `RORX`, `ANDN`, `VBROADCASTI128`, `PUSH r/m64` (memory form), `F3 C3` (`rep ret`), `XORPS`, `PREFETCHT0`, and `STOSB` / `REP STOSB` as a sound over-approximation (it decodes so that later code can be stepped; a proof that reaches it proves nothing). `PSLLDQ`, `PSRLDQ` and VEX `VPSHUFD` are already yours (#439) and are not part of the offer; `POR`, `PSLLD`, `PSRLD`, `PUNPCKLDQ` and `PUNPCKHDQ` overlap your draft #515, and we would defer to it.
2. **A cosimulation of those models** (`x86/proofs/rind_cosim.ml`), whose encodings would join `x86/proofs/simulator.ml`'s, as your own additions do, and the CPU features `ANDN`, `RORX`, `SHLX` and `SHRX` need in the simulator so it skips them on CPUs without BMI1 and BMI2.
3. **A ChaCha20-Poly1305 specification** (`common/chacha20poly1305.ml`): RFC 8439's ChaCha20, Poly1305 and AEAD on byte lists, with a conversion that evaluates them on literals and known-answer tests from the RFC's sections 2.4.2, 2.5.2 and 2.8.2 that run as it loads.
4. **An AArch32 model** (`aarch32/proofs/`, new), on the 32-bit infrastructure of #452: the A32 state and the semantics of the instructions armv7's proofs need, Advanced SIMD and the crypto extension's AES, SHA-1 and SHA-256 among them, from the Arm Architecture Reference Manual's AArch32 pseudocode, with decoders for their encodings, a step relation and symbolic-execution tactics, the safety tactics specialised to the model, and a cosimulation against `qemu-arm`.
5. **VEX constant loads in x86_64 `mlkem_reduce`.** Its two `movd` loads of the reduction constants, in both assembly syntaxes, become VEX `vmovd`, with the System V proof's byte list updated to match; the Windows proof reads its bytes from the assembled object, so it needs no edit. The legacy SSE encodings cost AVX/SSE transition assists on Arrow Lake: about 9% of ML-KEM-768 key generation's cycles there. Both ABIs' correctness and safety theorems pass with no other change.

Which of these, if any, would you like, and would you prefer them in this order?

(Written by claude-sonnet-5-5)

#### kixel-ai/rind

Offers of fork changes to kixel-ai/rind (three when written; the Zen 5 cache offer is now withdrawn), the upstream the fork syncs from, checked against its `main` at 5b877a5b on 2026-12-05. They are offers, not bug reports, so CONTRIBUTING.md#upstream routes them here, and AGENTS.md forbids filing them to unblock rind. That rule supersedes the earlier placement of the SHA-1 offer in kixel-reports (the m2 quest, deleted once every finding was filed) ([steelhead99x/rind#412](https://github.com/steelhead99x/rind/pull/412)), as decided on [steelhead99x/rind#432](https://github.com/steelhead99x/rind/pull/432). They wait, as the other offers do, for the maintainer to say rind is mature enough to offer its changes. The OPAQUE offer replaced a private-advisory draft, which the maintainer dropped on 2026-12-05 ([steelhead99x/rind#435](https://github.com/steelhead99x/rind/pull/435)), and was rechecked that day at 5b877a5bb77aa2308734b8703d71ed891e16653b.

##### Zen 5 AES-GCM cache (withdrawn)

Withdrawn: the fork no longer has this change. The sync with kixel-ai/rind 308677eb ([steelhead99x/rind#481](https://github.com/steelhead99x/rind/pull/481)) dropped it in favor of upstream's `LazyVgKey`. That `LazyVgKey` is infallible, and upstream's `proofs/Rind/X86_64/VgAesGcmModel.lean` quotes it and proves it: the fallible form changes `get` to return an `Option`, which that proof does not cover. Like upstream, the fork now aborts if this allocation fails. The draft below is kept as a record of what was offered.

Title: aes-gcm: the Zen 5 key cache aborts when it cannot allocate; the fork falls back to BoringSSL's kernel

`LazyVgKey::init` (`rind/src/low/x86_64/aes_gcm_vg.rs:59`) and its `Clone` (`aes_gcm_vg.rs:100`) allocate VG's key context with `Box::new`. So on a Zen 5 key's first record of at least `VG_FROM` (9,216 bytes, `rind/src/low/x86_64/aes_gcm.rs:589`), or when a key whose cache is already made is cloned, a refused allocation aborts the process, including while opening a record whose tag is invalid. The context is an optional speedup: BoringSSL's kernel handles the same record.

Until that sync, steelhead99x/rind allocated it with `alloc` instead ([steelhead99x/rind#375](https://github.com/steelhead99x/rind/pull/375), and [bbbbd634](https://github.com/steelhead99x/rind/commit/bbbbd634808e6230a0c0e8faa4d6c9594e823f4e) for the clone):

- A failed allocation stored a `FAILED` marker in the cell, so that key and its clones ran BoringSSL's kernel from then on without retrying.
- Its test `failed_cache_allocation_falls_back` used a global allocator that refuses `VgKey`'s layout, and a mutation that stopped storing the marker made the test fail.
- The constant-time harness's first open with an invalid tag and a refused allocation (`traced_first_open_without_cache`) passed natively.
- It was never run on Zen 5 hardware or under SDE.

The gain was robustness, not speed: records never took the new path unless an allocation failed. Sending it upstream now would also mean extending upstream's proof to the `Option`.

(Written by Claude Opus 5.5)

##### Portable SHA-1

Title: perf(portable): SHA-1 rounds with constant schedule indexes, 0.93–0.95× aws-lc's instructions

`rind/src/low/generic/sha1.rs:87-98` runs the rounds as four `for t in (..).step_by(5)` loops. LLVM leaves one group rolled, so it indexes the 16-word schedule window at run time. From 1200 B up, the weekly bench's portable tier timed it at 1.15 to 1.26× aws-lc's integer C for SHA-1, and up to 1.30× for HMAC-SHA-1, in [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689) (the `gaps.toml` portable SHA-1 entry).

[steelhead99x/rind#348](https://github.com/steelhead99x/rind/pull/348) ([33bf0401](https://github.com/steelhead99x/rind/commit/33bf04018e8b84820025180cce1ecd10c4fc49a3)) writes out all 80 rounds, so each index is a constant, as aws-lc's `sha1_block_data_order_nohw` does. It also adds a proptest of the block function against RustCrypto's `sha1::block_api::compress`. With the portable row forced on a shared 2-core Xeon VM ([steelhead99x/rind#412](https://github.com/steelhead99x/rind/pull/412)), `swole sim` counts rind at 0.93 to 0.95× aws-lc's instructions from 1200 B up for SHA-1, and 0.86 to 0.94× for HMAC-SHA-1. callgrind gives about 1,355 instructions per block, against 1,530 for the loop and 1,442 for aws-lc's C. The block function grows from 4.0 to 4.7 KiB on x86_64. It passes `admin/ctgrind` on the portable backend with the HMAC key and message secret. armv7 runs aws-lc's routine, so it is unaffected. Wall-clock numbers on that VM were noisy, so the weekly bench should confirm the tier. We are glad to send it as a pull request.

(Written by Claude Opus 5.5)

##### OPAQUE login without a branch on account presence

Title: OPAQUE: an offer to answer an unknown account without branching on its presence (revisits #1054)

RFC 9807 has the server answer an unknown account with a fake record, so that its reply does not tell an attacker whether the account exists. `ServerSetup::respond` (`rind/src/high/opaque.rs:872-880`) picks the record with `match credential.record { Some(..) => .., None => .. }`, and `login_with` (`opaque.rs:853`) checks the record's suite with `is_some_and`, so both branch on whether the account exists. #1054 kept the `respond` branch on purpose: it is on the caller's own `Option`, copies at most 129 bytes before identical work, and opaque-ke 4.0.1 branches the same way. We agree it is small: with presence marked secret, valgrind's memcheck flags both lines, but timing interleaved logins of each kind found no difference above noise (about 165 µs per login). It is still a branch on a value RFC 9807 keeps secret, in code AGENTS.md holds to the constant-time rule, and #1054 did not name the suite check at line 853.

steelhead99x/rind removed it in [steelhead99x/rind#380](https://github.com/steelhead99x/rind/pull/380): `Credential::record` is always a record. `ServerSetup::fake_record` supplies RFC 9807's fake one for an unknown account, and `ServerSetup::load_record` loads either from one lookup. `respond` selects the masking key, and `ServerLogin::finish` its verdict, on a secret flag without a branch. The server's own lookup must hide presence too: `load_record` takes record-sized bytes whether or not the account exists (such as a placeholder row on a miss), and refuses bytes of the wrong length before selecting. `high::opaque::tests::account_presence_stays_secret` checks it under ctgrind. The API change to `Credential` is breaking. We are glad to send it as a pull request if you want it.

(Line numbers are at kixel-ai/rind main 5b877a5b.)

(Written by Claude Opus 5.5)

## 5. Method and limits

- 2026-11-19 (steelhead99x): ran the MXCSR program, natively and under valgrind 3.27.1; read Valgrind, Charon, aws-lc and rust-lang/rust source; searched each tracker.
- 2026-11-29: rechecked every row against each upstream's current release, `main` and tracker, read-only, and the drafts against `UPSTREAM.md` as it now reads. Ran: the blind-rsa-signatures 2056-bit case against 0.19.0 from crates.io and against rind's fork; listed the armv7 and aarch64 `rust-std` tarballs; compiled a binary with `-Zsanitizer=address` for armv7 against 1.98.1's `rust-std` with a stub linker to see the runtime path it asks for.
- 2026-12-09: rechecked the triage table's entries still marked "Reported: no" against each upstream's latest release and tracker, with the maintainer's approval to post where the upstream's AI policy allows. Posted the blind-rsa-signatures, BINSEC, cross, and nine Aeneas reports, linked the existing reports found instead, and dropped the drafts that were posted, duplicates, not bugs, or barred by policy; `UPSTREAM.md`'s Reported lines say which.
- Dropped since 2026-11-19: the three cargo-mutants drafts, since rind no longer runs mutation testing; the Charon stack-depth draft, since rind no longer translates libcrux-sha2 and its entry is gone; the actionlint row, whose entry is gone.
- Not rerun, and why: anything needing a board, qemu, an Android or iOS toolchain, Intel SDE, a long build, or a Lean build; the ML-KEM BINSEC stall (its stalling inputs were not kept); the Valgrind `stc` case, derived from source and a CI failure.
