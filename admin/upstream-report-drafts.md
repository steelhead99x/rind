# Upstream report drafts

Drafts only. Nothing here has been posted, and nothing may be posted until the maintainer has said rind is mature enough to report upstream (the Waiting item of [the quest](/quest/m2/upstream-reports.md)) and has approved the text of each draft. Every project below is outside the orgs `AGENTS.md` lists.

Researched by steelhead99x on 2026-11-19 ([steelhead99x/rind#161](https://github.com/steelhead99x/rind/pull/161)) and rechecked on 2026-11-29 against each upstream's current release or main, with its tracker searched first, as the quest's Plan asks. A bug is marked "not rerun" where reproducing it needs a board, a cross shell, an emulator, or a long build, so that this file never claims a result nobody saw. "Searched" means a handful of keyword searches in the upstream's tracker, which is weaker evidence than a clean search; whoever posts a draft should repeat them, and recheck the upstream's state, first.

Each draft ends with a `(Written by …)` line naming the model that wrote it. Replace it with the posting session's own footer when posting.

## 1. Triage

Every `UPSTREAM.md` entry, in its order.

| Entry | Status | Evidence | Tier |
| --- | --- | --- | --- |
| s2n-bignum (fork offer) | draft ready | #415, #420, #450 still open on `main` 083c8625 (2026-11-29); #439 (merged 2026-11-17, after the fork's base `3f01260f`) also added VEX VPSHUFD, so it leaves the offer with PSLLDQ and PSRLDQ; upstream's draft #515 (2026-11-24) overlaps POR, PSLLD, PSRLD, PUNPCKLDQ and PUNPCKHDQ; no aarch32 or ChaCha20 work upstream | 2 |
| rust-lld cannot link ELFv1 | not rerun | needs the powerpc64 shell; `main`'s powerpc64 spec is still `ElfV1`, and bootstrap turns on self-contained lld per host (rust-lang/rust#155437, related); no existing report found | 3 |
| lld links BSS-PLT objects into a crashing ppc32 binary | not rerun | needs nixpkgs' ppc32 gcc and qemu-ppc; lld's PPC.cpp has Secure PLT code only and no BSS-PLT diagnostic; no existing report found | 3 |
| Build scripts cannot see ARM's v7 target feature | existing report | rust-lang/rust#150246, the tracking issue for `arm_target_feature` (open); now linked from the entry | - |
| Rust 1.90's assembler cannot read verified-garbage's .base64 | not a bug | rind's MSRV choice, as the entry says | - |
| No AddressSanitizer runtime for 32-bit ARM Linux | draft ready | rustc accepts `-Zsanitizer=address` there since rust-lang/rust#155571, but the armv7 `rust-std` tarballs, nightly 2026-11-29 and 1.98.1, ship no `_rt.asan` library where aarch64's does, since bootstrap's `supported_sanitizers` lists none for the target; rustc then links a missing `librustc-*_rt.asan.a`; no existing report | 1 |
| Cargo runs $CARGO_HOME/bin's subcommands before PATH's | existing report | rust-lang/cargo#11020, closed by #11023, whose skip is the workaround's mechanism; #6507, to search it last, closed as not planned; intended behavior; now linked | - |
| Valgrind hides ADX from cpuid | existing report | KDE 494162 (UNCONFIRMED, last change 2024-10-05); master's leaf 7 EBX still `0x27aa`; rind's flake builds 3.27.1, 3.28.0 is current | - |
| Valgrind models only MXCSR's rounding mode | draft ready | rerun on 3.27.1 (2026-11-19: native `0x1FBF`, valgrind `0x1F80`); `amd64g_create_mxcsr` unchanged at 3.28.0 and master f507a39a; no report (110209 and 283114 differ) | 2 |
| Valgrind cannot run x86_64's newest extensions | existing report | KDE 383010 (AVX-512, ASSIGNED, active 2026-11-25), 398545 (SHA), 499561 (256-bit `vaesenc`); none for VPCLMULQDQ; now linked | - |
| Valgrind hides the ARM crypto extension and SHA3 | draft ready (armv7); existing report (aarch64) | `AT_HWCAP2` still ppc64-only at 3.28.0 and master f507a39a, while the AArch32 guest decodes the crypto extension at archlevel 8; the aarch64 SHA3 half is KDE 529084, and EOR3 decodes since 3.28.0 but RAX1, XAR and BCAX do not; the entry's aarch64 text is accurate (the 2026-11-19 recheck called it stale, wrongly) | 1 |
| cpufeatures reports SHA3 from SHA-512 alone | draft ready | master's `aarch64.rs` still tests `HWCAP_SHA3 \| HWCAP_SHA512` with `!= 0`; 0.3.1 still latest; RustCrypto/utils#1554, the same fix, was closed unmerged by its author within minutes; no issue; not rerun (needs arm64 and valgrind) | 1 |
| Memcheck blames a public flag on a secret carry | existing report (armv7); draft ready (x86_64) | armv7: KDE 270709 (UNCONFIRMED since 2011) is the same mechanism; x86_64: master's `stc` builds flags under `CC_OP_COPY`, and `amd64g_calculate_rflags_c` has no COPY spec rule; no report for it; not rerun standalone | 2 |
| Valgrind cannot unwind std's frame-pointer entries on armv7 | existing report (probably) | KDE 489143 (UNCONFIRMED): Rust armv7 binaries draw `ExtabEntryDecode` error -10 since Rust 1.79 turned on std's frame pointers (rust-lang/rust#122646); `readexidx.c` unchanged through master; now linked; a comment draft is below | 2 |
| Memcheck flags OpenSSL's name map on aarch64 | not rerun | needs an aarch64 host with nixpkgs' OpenSSL 3.5.9; rind already suppresses it (kixel-ai/rind#842); the cause may be OpenSSL's or memcheck's | 3 |
| Valgrind on ARM does not fault guard pages | not rerun | needs an ARM host; searches found only unrelated bugs | 3 |
| BINSEC cannot decode much of what rind runs | draft ready | BINSEC 0.11.3 (2026-08-26) still current and `master` unchanged since; none of its 70 issues covers it; one coverage request covers this entry and the next two; not rerun | 2 |
| BINSEC cannot decode instructions admin/ct-binsec stubs | draft ready | the same request, with the stubs added since (#969, #1033); not rerun | 2 |
| BINSEC cannot decode glibc's string functions | draft ready | the same request; not rerun | 2 |
| gdb dumps a guarded thread stack empty | not rerun | needs a kernel and glibc that install guard regions; one tracker search found nothing | 3 |
| BINSEC stalls on s2n-bignum's P-384 arithmetic of a hashed value | draft ready | folded into the stall draft; kixel-ai/rind#969: timed out at 480 s after 18,711 instructions in `bignum_tomont_p384`, the portable path finishing in about 20 s; no debugger on it, so a cause shared with the ML-KEM stall is unconfirmed; no existing report | 1 |
| BINSEC stalls on some ML-KEM ciphertexts | draft ready | kixel-ai/rind#841 (3 of 150 and 3 of 240 runs stalled; captured ciphertexts stall 12 of 12 replays, others finish 24 of 24); no existing report; not rerun here (needs about 100 runs) | 1 |
| Aeneas cannot translate several kinds of Rust | existing report | reported per limitation in its own quest, as the entry says | - |
| Aeneas cannot translate an auto trait's built-in impl | not rerun | Aeneas `main` b434e6e (2026-11-27) still raises for auto traits in `SymbolicToPureTypes.ml`; no existing report; #821 (marker traits) is related | 2 |
| Aeneas's Lean resolves a Rust item named Array to itself | not rerun | `main`'s `builtin_adts` still emits bare `Array`; no existing report; AeneasVerif/aeneas#1554 is the same capture for `ok` | 2 |
| Aeneas emits a duplicate markerCopyInst field | existing report | AeneasVerif/aeneas#1051 (open since 2026-05-21), also #1245; the open #1142 would fix both; now linked | - |
| Lean cannot compile P-384's comb as one literal | not rerun | Lean 4.36.0 is out, rind pins 4.35.0; needs the translation build; no existing report | 2 |
| dmtcp_command fails a checkpoint that succeeds | not rerun | DMTCP 4.2.0 (2026-06-26) is out and rind uses 4.1.1; needs a recheck on 4.2.0 first | 2 |
| Mathlib's cache unpacks a copy into each checkout | not rerun | no existing report; mathlib4#46262 and #46284 (open) would publish Lake's own cache, which removes the cause | 3 |
| Lean's .olean differs between builds of the same inputs | not rerun | leanprover/lean4#16811 (open, `.olean` bytes that depend on the checkout's path, reproduces on 4.35.0) may be this, unconfirmed; now noted in the entry | 2 |
| cross's i686 Android image cannot run its binaries natively | not rerun | cross's last release is v0.2.5 (2023-02-04); needs an Android image | 3 |
| Flutter's iOS simulator test run hangs when its log stream attaches late | existing report | flutter/flutter#181771, fixed by #193142; in beta 3.51.0-0.2.pre, not in stable 3.50.1 (2026-11-20), so the beta workaround stays | - |
| Flutter's debug JIT crashes under the Android emulator's ARM translation | not rerun | needs an emulator; one tracker search found nothing | 3 |
| LeakSanitizer deadlocks under Intel SDE | no public tracker | as the entry says | - |
| Intel SDE aborts Go's acvptool | no public tracker | as the entry says | - |
| aws-lc cannot deny 32-bit ARM features at run time | draft ready | `main` d313cb9c's `cpu_arm_linux.c` last changed 2026-05-22 and reads no environment variable; #3792 (2026-11-20) fixed the override parsing for x86, aarch64 and ppc64le only; no existing report | 2 |
| aws-lc-sys targets the SDK's iOS version | not rerun | needs an iOS toolchain | 3 |
| curve25519-dalek cannot compile without SSE | existing report | dalek-cryptography/curve25519-dalek#601, open since 2023-11-15 | - |
| blind-rsa-signatures (fork offer) | draft ready | 0.19.0 (2026-11-18) builds on `rsa` 0.10.0 and took the fork's test-vector fix, so the fork now carries only this; reproduced on 0.19.0 from crates.io (2026-11-29): a 2056-bit key blinds to 264 bytes and its own `blind_sign` refuses it; `main` 910a4d90 unchanged; no issue | 2 |
| nixpkgs' Lean cannot read Mathlib's cache | not rerun | nixpkgs' `lean4` 4.35.0 now ships leangz 0.1.19's `leantar` (both binary-cache outputs list `bin/leantar`), where Lean bundles 0.1.20; `lake exe cache get` with it is untried, and may make the workaround go | 2 |
| acvptool sends ML-DSA's externalMu for the external interface | draft ready | v5.15.0 (still latest) and `main` d313cb9c: `ml_dsa.go` lines 156 and 222 unchanged, `modulewrapper.cc`'s comment unchanged; open #3451 regenerates the test files without touching `ml_dsa.go`; no existing report; not rerun end to end | 1 |
| Dependabot's Cargo lockfile updates skip its cooldown | existing report (half) | dependabot/dependabot-core#16428 (open) covers declared `[workspace.dependencies]` crates only; #16936 (open) reworks Cargo lockfile resolution and may change it | 2 |
| Some GitHub arm64 runners lack AArch32 | not rerun | no report in actions/runner-images or partner-runner-images; needs drawing such a runner | 3 |
| Ubuntu's AppArmor denies Intel SDE's sandbox | not a bug | Ubuntu's intended hardening of unprivileged user namespaces | - |

Tiers: 1 is a first batch with a clean reproduction or source reading and a clear upstream-side fix; 2 is worth doing but needs a recheck, a board, or a decision on shape; 3 is a niche tool quirk to skip or batch.

## 2. Recommendation by tier

**Tier 1 (5 issues in 5 projects): post after approval.** The strongest reason against each:

| Draft | Strongest reason it might be wrong or unwelcome |
| --- | --- |
| Valgrind: `AT_HWCAP2` on 32-bit ARM | Valgrind's tracker is slow (the ADX bug 494162 has sat UNCONFIRMED since 2024) and 32-bit ARM on an AArch64 host is a niche setup; a maintainer may want each `HWCAP2` bit tested before it is passed. Not rerun on an ARM host: the claim rests on the source. |
| cpufeatures: SHA3 from SHA-512 | Its author proposed the same fix (RustCrypto/utils#1554) and closed it within minutes, which may mean a reason not visible in the PR; ask before sending a PR. Not rerun here. |
| aws-lc: acvptool `externalMu` | Confirmed in the code and NIST's file counts, not run end to end; aws-lc may treat acvptool as internal tooling. |
| BINSEC: stalls building terms | No standalone reproducer yet: the binaries, core dumps, scripts and a stalling ciphertext must be captured and attached first. One input in a hundred may be filed as a known performance limit. |
| Rust: no ASan runtime for armv7 | Small, but may be answered "sanitizers are unstable, build std yourself"; the target spec change (rust-lang/rust#155571) suggests they mean it to work. |

**Tier 2: hold for a second batch.** Drafts below for Valgrind MXCSR, Valgrind `stc`, the EXIDX comment on KDE 489143, BINSEC decoder coverage, aws-lc's 32-bit ARM override, the blind-rsa-signatures padding fix and the s2n-bignum offer. The rest need a recheck first.

**Tier 3: skip, or batch into one issue per upstream later.**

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

#### cpufeatures

Title: aarch64 Linux: `sha3` is reported when `AT_HWCAP` has either `HWCAP_SHA3` or `HWCAP_SHA512`, where Rust's `sha3` feature needs both

In `cpufeatures/src/aarch64.rs` (0.3.1 and master), the Linux detection for `sha3` tests `hwcaps & (HWCAP_SHA3 | HWCAP_SHA512) != 0`, so a CPU, or an emulator, that reports `HWCAP_SHA512` alone is said to have `sha3`. Rust's `sha3` target feature implies both, and code gated on it may run `EOR3`, `RAX1`, `XAR` or `BCAX`, which only `HWCAP_SHA3` promises. The same `!= 0` test reports `aes` on `HWCAP_AES` or `HWCAP_PMULL` alone, and `sm4` on `HWCAP_SM3` or `HWCAP_SM4` alone. The Apple path already requires both `armv8_2_sha512` and `armv8_2_sha3` for `sha3`.

We hit it under Valgrind on aarch64, which passes `HWCAP_SHA512` without `HWCAP_SHA3`: RustCrypto's Keccak took its `EOR3` kernel and Valgrind stopped the program with SIGILL.

**Suggested fix:** have the Linux `check!` require every bit of a feature's mask, `hwcaps & MASK == MASK`. We are glad to send that as a pull request. (RustCrypto/utils#1554 proposed the same and was closed by its author; if there is a reason this is wanted as is, we would like to know it.)

(Written by Claude Opus 5.5)

#### aws-lc: acvptool

Title: acvptool forwards ML-DSA's `externalMu` for the external interface, which the module wrapper reads as the internal interface

In `util/fipstools/acvp/acvptool/subprocess/ml_dsa.go` at v5.15.0 and on `main`, the sigGen and sigVer handlers pass `boolToBytes(group.ExternalMu)` to the wrapper for every group (lines 156 and 222), whatever the group's `signatureInterface`. NIST's ML-DSA sigGen and sigVer sets give the external-interface groups `externalMu: false`. The module wrapper's own comment in `modulewrapper.cc` says only `signatureInterface: internal` carries the `externalMu` field, so a wrapper that reads a present flag as the internal interface signs and verifies the external interface's tests without their context and domain separation, and answers them wrongly.

**Measured:** in rind's copies of NIST's files (`thirdparty/acvp/ML-DSA-sigGen-FIPS204.json`, `ML-DSA-sigVer-FIPS204.json`), every group has `externalMu` present: sigGen has 6 external groups with `false`, 6 internal with `true` and 6 internal with `false`; sigVer has 3, 3 and 3. `boolToBytes` returns nil only for an absent field, so each external group is sent a 1-byte `0`, and the wrapper's `!extmu.empty()` branch then takes the internal path.

**Reproduce:** wrap `ML-DSA-sigGen-FIPS204.json` in an ACVP array after an `{"acvVersion": "1.0"}` header and run an unpatched `acvptool` over it against aws-lc's module wrapper: the external groups' signatures differ from the expected ones. (I confirmed the code at both revisions and the file counts above; I did not run `acvptool` end to end for this report, which needs an unpatched build.)

**Suggested fix (small):** forward `externalMu` only when `group.SignatureInterface == "internal"`, in both handlers. We carry exactly that as a patch in our Nix packaging of `acvptool`.

(Written by claude-sonnet-5-5)

#### BINSEC

Before posting: capture each binary and core dump afresh, from `env -i` with only the variables the harness needs and synthetic inputs, since a core dump holds the process's environment and stack, and inspect each artifact for anything sensitive before attaching it.

Title: Exploration stalls building terms, with no solver query, on arithmetic over hashed values

BINSEC 0.11.3. We check the constant time of a Rust crypto library's test binaries (a core dump and a script each). In two places exploration stops making progress and sends the solver no query until the timeout, where nearby runs finish in seconds.

**1. P-384 arithmetic on a hashed value (every run).** Once s2n-bignum's x86_64 `bignum_tomont_p384` takes a field element hashed from a secret (a VOPRF client's hash to the curve), exploration visits 18,711 instructions in 480 s and stops there, inside `bignum_tomont_p384` according to `-sse-debug-level 2`'s trace. `bignum_modsub` on a scalar hashed from secret points stalls the same way. The same hash to the curve over a portable field implementation (fiat-crypto's) finishes in about 20 s. I did not attach a debugger to this one.

**2. ML-KEM decapsulation (about one input in a hundred).** For about one random ciphertext in a hundred, exploration stalls inside the re-encryption: the log shows `0 visited path covering 21223/21243 instructions`, where the other inputs finish in under ten seconds. The input alone decides it: three captured stalling ciphertexts stalled on 12 of 12 replays, and six other ciphertexts finished on 24 of 24, so it is not the machine, the core dump, glibc's choices or load. Swapping either half of a stalling ciphertext for a finishing one's (four mixes) always finished, so it is the pair, not one coefficient. Which ciphertexts stall also moves when the compiled code changes. A debugger on the stalled process (OCaml frames) shows `Term.sizeof`, called from `Term.mk_binary`, `Term.binary` and `Exec.assign`, at about step 366k.

Both may be the same term construction; I have only confirmed `Term.sizeof` for the second.

**Expected:** the exploration finishes, or at least reaches the solver. **Attached (to add before posting):** for each case the binary, the core dump and the script, and for the second a stalling ciphertext; the harness is `admin/ct-binsec` in [kixel-ai/rind](https://github.com/kixel-ai/rind), and the evidence is in [kixel-ai/rind#841](https://github.com/kixel-ai/rind/pull/841) and [kixel-ai/rind#969](https://github.com/kixel-ai/rind/pull/969).

Our workarounds: check the VOPRF client only on the portable field arithmetic, declassify the VOPRF server's published challenge before the subtraction, and decapsulate a fixed ciphertext that finishes.

(Written by claude-sonnet-5-5)

#### rust-lang/rust

Title: `-Zsanitizer=address` is accepted for `armv7-unknown-linux-gnueabihf`, but no `rust-std` ships its runtime, so the link fails

#155571 added `SanitizerSet::ADDRESS` to the `arm-unknown-linux-gnueabihf` and `armv7-unknown-linux-gnueabihf` target specs, so rustc accepts `-Zsanitizer=address` there and links `librustc-nightly_rt.asan.a` from the target's `rust-std`. No `rust-std` for those targets ships it: `supported_sanitizers` in `src/bootstrap/src/core/build_steps/llvm.rs` has no entry for them, so their dist builds no ASan runtime.

**Reproduce:** `tar tJf rust-std-nightly-armv7-unknown-linux-gnueabihf.tar.xz | grep _rt.` prints nothing (nightly 2026-11-29, and 1.98.1), where the aarch64 tarball lists `librustc-nightly_rt.asan.a`. Compiling any binary with `-Zsanitizer=address --target armv7-unknown-linux-gnueabihf` then hands the linker `lib/rustlib/armv7-unknown-linux-gnueabihf/lib/librustc-stable_rt.asan.a` (with 1.98.1 and `RUSTC_BOOTSTRAP=1`), which does not exist.

**Suggested fix:** build compiler-rt's ASan runtime for these targets, with an entry in `supported_sanitizers` and sanitizers enabled in their dist image; or, if it is not meant to ship, refuse the flag for them rather than fail at link time.

We fuzz 32-bit ARM without ASan until then.

(Written by Claude Opus 5.5)

### 4.2 Tier 2

#### Valgrind: MXCSR

Title: amd64: only MXCSR's rounding mode is kept, so `stmxcsr` after `ldmxcsr` reads back `0x1F80`

On Valgrind 3.27.1, a program that runs `ldmxcsr` with `0x1FBF` and then `stmxcsr` reads back `0x1F80` under Valgrind and `0x1FBF` natively:

```c
#include <stdio.h>
#include <xmmintrin.h>
int main(void) {
    _mm_setcsr(0x1FBF);
    printf("0x%X\n", _mm_getcsr());
    return 0;
}
```

At 3.28.0 and on master, `amd64g_check_ldmxcsr` keeps only bits 14:13 in `guest_SSEROUND` and `amd64g_create_mxcsr` returns `0x1F80 | (sseround << 13)`, so the exception status bits written by `ldmxcsr` (and `fxrstor`/`xrstor`) are lost. Intel's guidance for MXCSR-configuration-dependent timing is to run with those status bits set, so code that sets and checks them fails under Valgrind. The manual already says SSE2 has "no exceptions", which covers arithmetic not setting the flags, but not a value written by `ldmxcsr` failing to read back. Keeping the six status bits in the guest state would fix it; if that is not wanted, a line in the manual would do. Related but different: bug 110209 (fenv exception flags). I did not find an existing report.

(Written by claude-sonnet-5-5)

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

#### BINSEC: instruction coverage

Title: Decoder coverage for instructions that crypto code runs (AES-NI, VAES, EVEX, the Arm crypto extension, SVE, a few others)

BINSEC 0.11.3 stops with an undecodable or `uninterpreted` result at the instructions below, which constant-time checks of crypto code reach. We stub the cheap ones and deny the CPU features of the rest, so a decoder for any of them would remove a workaround. Which are in scope, and in what order, is your call; we can test a build against our harnesses.

| Architecture | Instructions |
| --- | --- |
| x86_64 | AES-NI, VAES, every EVEX encoding (glibc's AVX-512 string functions among them), and the `VSHA512` instructions, which we no longer run; `stc`, `clc`, `movmskps` and VEX `vmovmskps`, `vinsertf128` (VEX.256 0F3A 18), `vpermpd` (VEX.256.W1 0F3A 01) from a register or memory, `vmovshdup` (VEX F3 0F 16), `vbroadcastf128` (VEX.256 0F38 1A), `vextractps` to memory (VEX.128 0F3A 17), `vextractf128` to a register (VEX.256 0F3A 19), `stmxcsr` and `ldmxcsr` (0F AE /3 and /2), the `syscall` in glibc's `mprotect`, and `xtest` in glibc's TSX `memcpy` variants |
| aarch64 | the crypto extension's AES, PMULL and SHA instructions, SHA3's, every SVE encoding (for example SVE2's `xar`, and glibc's SVE `memcpy`), the `msr` that sets DIT, `mrs xN, tpidr_el0`, `tbl` with one to four table registers (8B and 16B), `cnt` (8B and 16B) |
| armv7 | NEON table lookups and the crypto extension |

We stub `stc`, `clc` and the others through `replace opcode`, which matches exact bytes, so we generate one stub per encoding from the binary's disassembly; a mask form of `replace opcode` would let one stub cover every encoding of an instruction.

(Written by claude-sonnet-5-5)

#### aws-lc: 32-bit ARM feature override

Title: Allow denying CPU features at run time on 32-bit ARM, as `OPENSSL_armcap` does on aarch64

aws-lc reads `OPENSSL_armcap` to deny CPU features on aarch64 (`cpu_aarch64_*.c`), but the 32-bit ARM detection in `crypto/fipsmodule/cpucap/cpu_arm_linux.c` (on `main`) reads only `getauxval` and `/proc/cpuinfo`. To benchmark or test the NEON-only path on a CPU that has the ARMv8 crypto extension we have to rebuild aws-lc with `-DOPENSSL_STATIC_ARMCAP -DOPENSSL_STATIC_ARMCAP_NEON`. Reading the same variable on 32-bit ARM would let one build run both paths. I did not find an existing report.

(Written by claude-sonnet-5-5)

### 4.3 The fork offers

#### awslabs/s2n-bignum

s2n-bignum's CONTRIBUTING asks for an issue before significant work, so this is an offer, not a pull request. It was checked against `main` at `083c8625` (2026-11-29). Its open pull requests #415, #420 and #450 are upstream's own and stay out of the offer. Draft #515 models several of the legacy SSE instructions below, so those rows go if it lands first. The maintainer has already filed awslabs/s2n-bignum#486 from rind's work, so this is not the first contact.

Title: Offer: x86_64 instruction models for what aws-lc and OpenSSL's crypto routines run, a ChaCha20-Poly1305 spec, and an AArch32 model

We use s2n-bignum's HOL Light models to prove assembly we ship, and we carry changes to it that we would be glad to offer, grouped the way we think you would review them. We would send each group as its own pull request if you want it, and drop any you do not.

1. **x86_64 instruction models.** What aws-lc's ChaCha20-Poly1305, AES-CTR, AES-CBC and P-256 mixed-addition routines and OpenSSL's AVX2 SHA-256 and SHA-512 need, each with its decoder and semantics, and each but `rep ret` and `STOSB` / `REP STOSB` cosimulated against the CPU: `VPALIGNR`, `PSLLD` and `PSRLD` by an immediate, `PINSRB`, `PEXTRB`, `PEXTRQ`, `POR`, `PANDN`, `PCMPEQD`, `PUNPCKLDQ`, `PUNPCKHDQ`, `SHLX`, `SHRX`, `RORX`, `ANDN`, `VBROADCASTI128`, `PUSH r/m64` (memory form), `F3 C3` (`rep ret`), `XORPS`, `PREFETCHT0`, and `STOSB` / `REP STOSB` as a sound over-approximation (it decodes so that later code can be stepped; a proof that reaches it proves nothing). `PSLLDQ`, `PSRLDQ` and VEX `VPSHUFD` are already yours (#439) and are not part of the offer; `POR`, `PSLLD`, `PSRLD`, `PUNPCKLDQ` and `PUNPCKHDQ` overlap your draft #515, and we would defer to it.
2. **A cosimulation of those models** (`x86/proofs/rind_cosim.ml`), whose encodings would join `x86/proofs/simulator.ml`'s, as your own additions do, and the CPU features `ANDN`, `RORX`, `SHLX` and `SHRX` need in the simulator so it skips them on CPUs without BMI1 and BMI2.
3. **A ChaCha20-Poly1305 specification** (`common/chacha20poly1305.ml`): RFC 8439's ChaCha20, Poly1305 and AEAD on byte lists, with a conversion that evaluates them on literals and known-answer tests from the RFC's sections 2.4.2, 2.5.2 and 2.8.2 that run as it loads.
4. **An AArch32 model** (`aarch32/proofs/`, new), on the 32-bit infrastructure of #452: the A32 state and the semantics of the instructions armv7's proofs need, Advanced SIMD and the crypto extension's AES, SHA-1 and SHA-256 among them, from the Arm Architecture Reference Manual's AArch32 pseudocode, with decoders for their encodings, a step relation and symbolic-execution tactics, the safety tactics specialised to the model, and a cosimulation against `qemu-arm`.

Which of these, if any, would you like, and would you prefer them in this order?

(Written by claude-sonnet-5-5)

#### jedisct1/rust-blind-rsa-signatures

The fork's only change since it moved to 0.19.0 is this fix, small and clear enough to send as a pull request with the issue's text as its description, if the maintainer prefers.

Title: Blinded messages and signatures are longer than the modulus when its size is not a multiple of 64 bits

With 0.19.0, a 2056-bit key (257-byte modulus) blinds a message to 264 bytes, and the same key's `blind_sign` then refuses it with `UnsupportedParameters`:

```rust
let sk = SecretKey::<Sha384, PSS, Randomized>::from_der(der_2056)?;
let pk = sk.public_key()?;
let r = pk.blind(&mut DefaultRng, b"hello")?;   // r.blind_message.len() == 264
sk.blind_sign(&r.blind_message)                  // Err(UnsupportedParameters)
```

`to_bytes_be_padded` in `src/lib.rs` returns `BoxedUint::to_be_bytes()` whole when it is at least `len` bytes, and those bytes span whole 64-bit limbs, so for such a modulus they carry leading zero bytes past `len`. RFC 9474 encodes every value at the modulus length. Trimming the excess leading zeros, which are always zero since every value is below the modulus, fixes blinding, signing and finalizing alike:

```rust
fn to_bytes_be_padded(n: &BoxedUint, len: usize) -> Vec<u8> {
    let bytes = n.to_be_bytes();
    let (excess, bytes) = bytes.split_at(bytes.len().saturating_sub(len));
    assert!(excess.iter().all(|&b| b == 0), "the value does not fit in {} bytes", len);
    let mut result = vec![0u8; len];
    result[len - bytes.len()..].copy_from_slice(bytes);
    result
}
```

With it, the same 2056-bit key blinds, signs and finalizes to 257 bytes, the signature verifies, and the RFC 9474 vectors still pass. We would be glad to send it as a pull request.

(Written by Claude Opus 5.5)

## 5. Method and limits

- 2026-11-19 (steelhead99x): ran the MXCSR program, natively and under valgrind 3.27.1; read Valgrind, Charon, aws-lc and rust-lang/rust source; searched each tracker.
- 2026-11-29: rechecked every row against each upstream's current release, `main` and tracker, read-only, and the drafts against `UPSTREAM.md` as it now reads. Ran: the blind-rsa-signatures 2056-bit case against 0.19.0 from crates.io and against rind's fork; listed the armv7 and aarch64 `rust-std` tarballs; compiled a binary with `-Zsanitizer=address` for armv7 against 1.98.1's `rust-std` with a stub linker to see the runtime path it asks for.
- Dropped since 2026-11-19: the three cargo-mutants drafts, since rind no longer runs mutation testing; the Charon stack-depth draft, since rind no longer translates libcrux-sha2 and its entry is gone; the actionlint row, whose entry is gone.
- Not rerun, and why: anything needing a board, qemu, an Android or iOS toolchain, Intel SDE, a long build, or a Lean build; the BINSEC stalls (the stalling inputs were not kept); the Valgrind `stc` case, derived from source and a CI failure.
