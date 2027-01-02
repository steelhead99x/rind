# Upstream workarounds

Every upstream rind forks, and every place it works around a bug or gap in a tool or dependency it doesn't own.
Each entry says what breaks, how to see it, the workaround and where it lives, whether it is reported upstream, and what lets the workaround go.
Each workaround's comment names its entry by heading, as [CONTRIBUTING.md](CONTRIBUTING.md#upstream) asks.

rind's own bugs, deliberate choices, and plain version pins are not listed.
"Reported" names an upstream issue rind filed or found; "no" means rind filed none, and says why when it was decided not to.

## Forks

Each upstream rind changes, with where its fork is vendored or pinned and where the list of rind's changes to it lives, as [CONTRIBUTING.md](CONTRIBUTING.md#upstream) asks.

### s2n-bignum

- **Breaks:** s2n-bignum's HOL Light x86_64 model cannot decode some instructions of aws-lc's ChaCha20-Poly1305 and ChaCha20 routines, or the SHA extensions rind's SHA-256 blocks run, and its SHA-256 and SHA-512 specs are in pull requests not yet merged, so those routines cannot be proven on it.
- **Fork:** `thirdparty/s2n-bignum`, upstream's whole tree at the base its `RIND.md` names (maintainer, 2026-11-13, on [kixel-ai/rind#701](https://github.com/kixel-ai/rind/pull/701)).
- **Changes:** listed in [its `RIND.md`](/thirdparty/s2n-bignum/RIND.md), which `admin/regenerate` checks lists every file that differs from upstream's: the model additions of [awslabs/s2n-bignum#450](https://github.com/awslabs/s2n-bignum/pull/450), the SHA extensions among them, rind's own additions, both cosimulated against the CPU, rind's ChaCha20-Poly1305 spec, and the specs of [awslabs/s2n-bignum#415](https://github.com/awslabs/s2n-bignum/pull/415) and [#420](https://github.com/awslabs/s2n-bignum/pull/420).
- **Offered:** no. #415, #420, and #450 are upstream's own open pull requests; rind's own changes need the maintainer's approval to post ([kixel-ai/rind#448](https://github.com/kixel-ai/rind/pull/448)). The `mlkem_tobytes` bound is reported as [awslabs/s2n-bignum#531](https://github.com/awslabs/s2n-bignum/issues/531) (maintainer, 2026-12-12, on [kixel-ai/rind#1807](https://github.com/kixel-ai/rind/pull/1807)). The faster AArch64 ML-DSA rejection sampler of upstream's draft [awslabs/s2n-bignum#500](https://github.com/awslabs/s2n-bignum/pull/500) was reverted from the fork, and waits for upstream to merge it (maintainer, 2026-12-30).
- **Goes when:** s2n-bignum merges each change and the fork's base moves past it.

## Compilers and linkers

### Build scripts cannot see ARM's `v7` target feature

- **Breaks:** stable Rust leaves the unstable `v7` feature out of `CARGO_CFG_TARGET_FEATURE`, so a build script cannot tell an ARMv7 target from an earlier one by feature.
- **Reproduce:** `rustc --print cfg --target armv7-unknown-linux-gnueabihf` on stable names no `v7`, which is what a build script sees.
- **Workaround:** `rind/build.rs` reads the version from the target triple.
- **Reported:** [rust-lang/rust#150246](https://github.com/rust-lang/rust/issues/150246), the tracking issue for the unstable ARM target features, `v7` among them.
- **Goes when:** the `v7` target feature is stable.

### Build scripts cannot see Zmmul or ARMv4T and ARMv5TE

- **Breaks:** Rust 1.98.1 has no `zmmul` target feature, so `cfg(target_feature)` never names it, and `v5te` and `v4t` are unstable or absent, so a build script cannot tell a RISC-V core with a multiplier but no divider, or an ARMv4T or ARMv5TE core, by feature.
- **Reproduce:** `rustc --print cfg --target riscv32i-unknown-none-elf -C target-feature=+zmmul` warns that `zmmul` is unknown and lists no target feature; `rustc --print cfg --target armv5te-unknown-linux-gnueabi` lists no `v5te`.
- **Workaround:** `rind/build.rs` picks the 26-bit Poly1305's 16-bit halves from the triple, and rind refuses to build on 32-bit RISC-V without `m` (`rind/src/low/portable/mod.rs`), so a Zmmul core is refused with the cores that have no multiplier.
- **Reported:** no.
- **Goes when:** `zmmul` and the ARM architecture versions are stable `target_feature` cfgs.

### Rust 1.90's assembler cannot read verified-garbage's `.base64`

- **Breaks:** pyca/verified-garbage prints its x86_64 machine code as `.base64` directives, which LLVM's assembler reads only from LLVM 22 (Rust 1.95); Rust 1.94 (LLVM 21.1) and rind's 1.90 MSRV stop at the first one.
- **Reproduce:** a `naked_asm!` holding `.base64 "uAEAAADD"` builds on Rust 1.95 and fails at the directive on 1.94, as `nix shell --inputs-from . 'rust-overlay#rust_1_94_0'` runs it.
- **Workaround:** `admin/import-vg` writes each `.base64` line as `.byte` lines of the same bytes, so rind's copy assembles to verified-garbage's machine code. Found in [kixel-ai/rind#811](https://github.com/kixel-ai/rind/pull/811).
- **Reported:** no; verified-garbage requires Rust 1.95, so this is rind's MSRV, not its bug.
- **Goes when:** rind's MSRV reaches Rust 1.95.

### Cargo runs $CARGO_HOME/bin's subcommands before PATH's

- **Breaks:** Cargo looks up an external subcommand such as `cargo-fmt` or `cargo-clippy` in `$CARGO_HOME/bin` before `PATH`, unless that directory is itself on `PATH`. On a host with rustup there, `cargo fmt` and `cargo clippy` inside a dev shell run rustup's default toolchain, not the flake's, while `command -v cargo-fmt` names the flake's. A newer rustfmt then reformats files CI accepts, and a toolchain without a cross target's standard library fails clippy with `can't find crate for core`.
- **Reproduce:** `nix develop --command cargo fmt --version` on a host whose `$CARGO_HOME/bin/cargo-fmt` is a rustup shim and whose `$CARGO_HOME/bin` is not on `PATH` reports rustup's rustfmt. GitHub's ubuntu-24.04 image puts `$HOME/.cargo/bin` on `PATH`, so CI does not hit this.
- **Workaround:** every dev shell's hook appends `$CARGO_HOME/bin` to `PATH` when it is missing, which turns off Cargo's lookup there first and leaves the flake's tools ahead of it.
- **Reported:** [rust-lang/cargo#11020](https://github.com/rust-lang/cargo/issues/11020), closed by [#11023](https://github.com/rust-lang/cargo/pull/11023), which skips `$CARGO_HOME/bin` when it is on `PATH`, the mechanism this workaround uses; [#6507](https://github.com/rust-lang/cargo/issues/6507), to search it last, was closed as not planned.
- **Goes when:** Cargo prefers `PATH`'s subcommands, which it declined in #6507.

### mbx shares proc macros between toolchains with and without rust-src

- **Breaks:** rustc writes a different crate hash for a proc macro when its toolchain has the `rust-src` component, whose sources it reads for the standard library's macros. mbx (2.4.0 through 2.5.1) gives both toolchains one key and, since [jdx/mr-boxington#1157](https://github.com/jdx/mr-boxington/pull/1157), keys a proc macro's dependents by that key instead of the library's bytes. A store both kinds of dev shell write to can then restore a crate beside a proc macro it was not built against, which rustc refuses as `E0463`, "can't find crate".
- **Reproduce:** `sh/test-mbx-toolchain.sh` without the workaround. In the wild, `sh/subshell.sh ctgrind -- admin/ctgrind adapters` failed on `time`, whose `time_macros` came from the other kind ([kixel-ai/rind#2437](https://github.com/kixel-ai/rind/issues/2437)).
- **Workaround:** every dev shell's hook in `flake.nix` sets `RUSTUP_TOOLCHAIN`, which mbx keys on and a Nix toolchain ignores, to say whether its toolchain has `rust-src`. rind then shares no Rust compilation with repositories that set no such name.
- **Reported:** [jdx/mr-boxington#1317](https://github.com/jdx/mr-boxington/issues/1317).
- **Goes when:** the mbx our hosts and CI run passes `sh/test-mbx-toolchain.sh` without the workaround.

## Constant-time analysis

### Valgrind hides ADX from `cpuid`

- **Breaks:** valgrind runs ADX instructions but clears ADX from the `cpuid` it reports, so `admin/ctgrind` would check only s2n-bignum's `_alt` routines.
- **Reproduce:** `is_x86_feature_detected!("adx")` prints `true` natively and `false` under valgrind on a CPU with ADX.
- **Workaround:** `admin/ctgrind` sets `VALGRIND_BUG_494162`, which `rind/src/low/x86_64/cpu.rs` reads to take the ADX routines anyway.
- **Reported:** [KDE bug 494162](https://bugs.kde.org/show_bug.cgi?id=494162).
- **Goes when:** the flake's valgrind reports ADX.

### Valgrind models only MXCSR's rounding mode

- **Breaks:** valgrind's x86_64 guest keeps only MXCSR's rounding mode, so `stmxcsr` reads `0x1F80` after `ldmxcsr 0x1FBF`, and the `low::mcdt` tests that read back Intel's MXCSR mitigation fail. The guard itself still loads and restores MXCSR there.
- **Reproduce:** `admin/ctgrind unit low::mcdt` fails `holds_and_restores` with `left: 8064, right: 8127`.
- **Workaround:** `rind/src/low/mcdt.rs` ignores those two tests under `--cfg rind_ctgrind`. Plain `cargo test` and x86-cpu.yml's SDE rows still run them.
- **Reported:** no; valgrind's manual lists "no exceptions" among its SSE2 limitations and says it ignores MXCSR modes it does not model. The closest report is [KDE bug 491940](https://bugs.kde.org/show_bug.cgi?id=491940).
- **Goes when:** valgrind keeps MXCSR's other bits.

### Valgrind cannot run x86_64's newest extensions

- **Breaks:** valgrind (through 3.28) decodes no AVX-512, SHA, or 256-bit VAES or VPCLMULQDQ instruction and hides them from `cpuid`, so ctgrind never reaches the code that uses them.
- **Workaround:** `admin/ct-sde` compares Intel SDE traces of those paths for two secrets, through the `ct_sde` tests (`rind/src/low/x86_64/ct_sde.rs`), in `ctgrind.yml`'s `x86_64-sde` job. Unlike ctgrind it sees only addresses, not variable-time instructions.
- **Reported:** [KDE bug 383010](https://bugs.kde.org/show_bug.cgi?id=383010) (AVX-512), [KDE bug 398545](https://bugs.kde.org/show_bug.cgi?id=398545) (SHA), and [KDE bug 499561](https://bugs.kde.org/show_bug.cgi?id=499561) (256-bit `vaesenc`); none found for VPCLMULQDQ.
- **Goes when:** valgrind decodes them and reports them in `cpuid`, and ctgrind runs on a host that has them; `admin/ct-sde` then duplicates ctgrind.

### Valgrind hides aarch64's SHA3 and DIT

- **Breaks:** on aarch64, valgrind (3.22 through 3.28) hides SHA3, which rind's SHA-512 instructions path also requires, and DIT, passing the SHA-512 bit alone. ctgrind never reaches the code that uses them, and so checks aarch64 with DIT clear.
- **Reproduce:** on a CPU with SHA3, `getauxval(AT_HWCAP)` has its bit natively and not under valgrind.
- **Workaround:** `admin/ct-qemu` and `admin/ct-qemu-plugin.c` compare qemu traces of those paths for two secrets, through the `ct_qemu` tests (`rind/src/low/ct_qemu.rs`), in `ctgrind.yml`'s `aarch64-qemu` job; `enables_dit_whenever_the_os_reports_it`, whose child process runs natively and finds the DIT valgrind hides, is ignored under ctgrind.
- **Reported:** the SHA3 half is [KDE bug 529084](https://bugs.kde.org/show_bug.cgi?id=529084); valgrind decodes EOR3 since 3.28.0 but not RAX1, XAR, or BCAX. None found for DIT.
- **Goes when:** valgrind runs SHA3 on aarch64.

### Memcheck blames a public flag on a secret carry

- **Breaks:** on 32-bit ARM, memcheck flags a branch or predicated instruction that reads only the Z flag of a logical op on public values, such as a `tst` or `ands`, when that op keeps the carry of a secret `adds` before it and a superblock boundary falls between them, which code layout decides. It flagged the portable P-384 scalar inverse's `step_by(4).rev()` loop, whose `ands r0, r0, #3` follows the inlined reduction of the secret, and whose `movweq` then poisons the loop counter and the table index. On x86_64, VEX builds `stc`'s flags from the previous op's, so s2n-bignum's `bignum_add_p521`, which begins `stc` then `adc`, returned an undefined sum of two defined inputs right after the generic backend's secret arithmetic in `low::generic::limb64::p521::test::field_ops`.
- **Reproduce:** at main's d0e8e97f1, `admin/ctgrind unit --target armv7-unknown-linux-gnueabihf --release -- high::ecdsa::tests::digest_signing_matches_message_signing` flags `fs_pow` at the default 50 instructions per superblock and at 30, and passes at 100. At 0470f9956 (kixel-ai/rind#817's first head), x86_64's `admin/ctgrind unit --release -- low::generic::limb64::p521::tests::field_ops` reports 2313 errors. The current command is `admin/ctgrind unit --release -- low::generic::limb64::p521::test::field_ops`.
- **Workaround:** `flake.nix` patches the valgrind of the `ctgrind-thumbv6m` shell to leave the carry out of N and Z after a logical op, since there the first 18 bytes of any page can draw a report too: VEX looks back that far, within the page, to rule out an `it` block; the portable P-256 and P-384 scalar inverses count nibbles with a plain range, whose loop 32-bit ARM tests with `cmp`, which sets every flag. The generic backend's tests mark their reference results public before comparing.
- **Reported:** the ARM half is [KDE bug 270709](https://bugs.kde.org/show_bug.cgi?id=270709); none found for x86_64's `stc`.
- **Goes when:** memcheck tracks the Z flag apart from the carry.

### Valgrind cannot unwind std's frame-pointer entries on 32-bit ARM

- **Breaks:** valgrind unwinds 32-bit ARM code through its `.ARM.exidx` entries, and can rebuild the stack pointer from `r7`, Thumb's frame pointer, but not from `r11`, ARM's (`readexidx.c`, 3.22 through 3.28). Rust's prebuilt std keeps frame pointers, so its entries begin `vsp = r11`. A debug build calls std's shared `<[u8]>::starts_with` rather than inlining it, so a memcheck stack in it stops there, and a suppression that names the caller never matches. rind-dimpl's `pem_signing` reported rustls-pki-types' PEM boundary test this way, before rind-dimpl decoded PEM with pem-rfc7468; the suppressions that name a caller below std's `from_utf8`, such as `rind-rcgen-pem-utf8` and `base64ct-last-block-ascii`, rely on the same recovery.
- **Reproduce:** at main's d0e8e97f1, on an arm64 host, `cargo test -p rind-dimpl --test ctgrind --features rind/__ctgrind --target armv7-unknown-linux-gnueabihf -- pem_signing` (later commits take `--cfg rind_ctgrind` in place of the feature) under `admin/ctgrind --run` reports `bcmp` called by `<[u8]>::starts_with` with no frame above it.
- **Workaround:** `admin/ctgrind` passes `--unw-stack-scan-thresh=3`, which recovered `rustls_pki_types::pem::read`, and recovers such callers, from the stack when an unwind stops within three frames. Scanned frames below the first can be stale return addresses.
- **Reported:** probably [KDE bug 489143](https://bugs.kde.org/show_bug.cgi?id=489143), whose Rust armv7 binaries draw the same EXIDX decode failure since std began keeping frame pointers.
- **Goes when:** valgrind's EXIDX reader takes `vsp = r11`.

### Valgrind on ARM does not fault guard pages

- **Breaks:** under valgrind on ARM, reading a `PROT_NONE` guard page does not fault, so `low::guard_pages`'s `planted_over_read_faults` fails.
- **Workaround:** `rind/src/low/mod.rs` leaves the `low::guard_pages` tests out under `--cfg rind_ctgrind`. Plain `cargo test` still runs them. Added in [kixel-ai/rind#607](https://github.com/kixel-ai/rind/pull/607).
- **Reported:** no.
- **Goes when:** valgrind faults the read on ARM, if the bounds tests are ever wanted under ctgrind.

### Memcheck blames an s390x condition read on a register's stale bits

- **Breaks:** LLVM reads an s390x compare's result with `ipm`, which keeps the register's other bits, then adds `0xF0000000` and shifts out bit 31. Memcheck's default addition rule spreads any undefined low bit up through the sum, so a stale, never-written register makes the result look undefined, and a branch on it is flagged with no origin, though no secret reaches it. ML-KEM's `sample_poly_cbd2` reported 604 such errors.
- **Reproduce:** `admin/ctgrind unit --target s390x-unknown-linux-gnu --release -- mlkem` in `nix develop github:kixel-ai/rind/0016e4967#ctgrind-s390x`, without `--expensive-definedness-checks=yes`.
- **Workaround:** `admin/ctgrind` passes `--expensive-definedness-checks=yes`, which models additions exactly, on every target.
- **Reported:** no.
- **Goes when:** memcheck's default instrumentation of s390x additions is exact where the addend's low bits are zero.

### Memcheck flags a byte atomic's neighbours on riscv64 and s390x

- **Breaks:** neither riscv64gc nor s390x has byte-wide atomics, so Rust's `AtomicU8` operations load-reserve the surrounding word and compare it under a mask; memcheck flags the loop's branch when the neighbouring bytes are uninitialised padding. s390x's byte compare-and-swap passed in one run, riscv64's failed.
- **Reproduce:** `admin/ctgrind unit --target "$RIND_QEMU_TARGET" --release -- wait_once` in `nix develop github:kixel-ai/rind/0016e4967#ctgrind-riscv64`, with `WaitOnce`'s state back on `AtomicU8`: each `wait_once` test fails in its `compare_exchange_weak`.
- **Workaround:** `low::generic::reuse_cache::ReuseCache` and `low::generic::wait_once::WaitOnce` keep their state in an `AtomicU32`.
- **Reported:** no.
- **Goes when:** memcheck tracks a masked compare's definedness bit by bit on both.

### Memcheck flags `FlatMap`'s size hint on s390x

- **Breaks:** on s390x, `FlatMap`'s size hint branches on an unused inner slot's uninitialised length, so memcheck flags a branch no secret reaches. RSA's `key_generation_known_answer` reported it, flat-mapping its hex input.
- **Reproduce:** `admin/ctgrind unit --target "$RIND_QEMU_TARGET" --release -- key_generation_known_answer` in `nix develop github:kixel-ai/rind/0016e4967#ctgrind-s390x`, with that test's input built by `flat_map` again.
- **Workaround:** the test collects each line and joins them (`rind/src/high/rsa.rs`).
- **Reported:** no.
- **Goes when:** memcheck stops flagging it, checked when a test next wants `flat_map` under ctgrind on s390x.

### Valgrind faults in nixpkgs' armhf dynamic loader

- **Breaks:** armhf memcheck faults in nixpkgs’ glibc 2.44 loader before main, writing below the stack pointer. It happens under qemu-arm and [natively on arm64](https://github.com/kixel-ai/rind/actions/runs/49162821631).
- **Reproduce:** memcheck from `pkgsCross.armv7l-hf-multiplatform.valgrind`, run as `flake.nix`'s `ctgrind-shell` runs ARMv6's, on any armhf C program.
- **Workaround:** `ctgrind.yml`'s `armv6` job runs armhf valgrind natively on the arm64 runner and links the tests with Ubuntu’s armhf gcc and glibc.
- **Reported:** no.
- **Goes when:** memcheck runs a dynamically linked armhf binary with nixpkgs’ loader.

### Memcheck flags its own armhf stack probes

- **Breaks:** GCC 16's `-fstack-clash-protection` writes below the ARM stack pointer before moving it, even for small frames. Memcheck reports invalid writes in its own preloaded allocators and exit handler during [test discovery](https://github.com/kixel-ai/rind/actions/runs/49164073625/job/151239482313).
- **Reproduce:** build `ctgrind-armv6` with nixpkgs' default stack clash protection and run an armhf program that calls `malloc` and `free` under its memcheck with Ubuntu's armhf glibc.
- **Workaround:** `flake.nix` disables `stackclashprotection` only when building armhf Valgrind. The tests keep their compiler flags and all memcheck diagnostics.
- **Reported:** no.
- **Goes when:** the armhf build with stack probes passes test discovery under memcheck.

### Valgrind rejects conditional ARMv6 memory barriers

- **Breaks:** Rust's ARMv6 compare-exchange emits a conditional data memory barrier. Valgrind 3.22 and 3.27.1 decode only the unconditional encoding, so even libtest's channel send raises SIGILL.
- **Reproduce:** [armv6](https://github.com/kixel-ai/rind/actions/runs/48960891418) failed on `0x0e077fba` and `0x0e070fba` with Ubuntu's armhf memcheck.
- **Workaround:** `ctgrind-armv6` patches VEX's ARM decoder to guard the existing fence with the instruction's condition. The test binary still targets ARMv6.
- **Reported:** no.
- **Goes when:** the pinned Valgrind decodes predicated `mcr p15, 0, Rt, c7, c10, 5`.

### QEMU misses MOPS memory accesses

- **Breaks:** With `qemu-aarch64` 11.1.2's `max` CPU, glibc 2.44 copies 40 bytes with `cpyfp`, `cpyfm` and `cpyfe`. The plugin sees the instructions but receives no memory callbacks for the copy. Both seeds of `ct_qemu_planted_copy_len` give the same 45 records.
- **Reproduce:** Set the aarch64 CPU in `admin/ct-qemu` back to `max` and run `nix develop .#ct-qemu-aarch64 --command admin/ct-qemu --target aarch64-unknown-linux-gnu pbkdf2` on aarch64 Linux.
- **Workaround:** `admin/ct-qemu` selects `neoverse-n2`, which has SHA3 and SVE2 but lacks MOPS. The first differing read is 15 rows of 64 bytes apart, as the two seeds require.
- **Reported:** No upstream report yet. [rind#2941](https://github.com/kixel-ai/rind/issues/2941) tracks the failed control.
- **Goes when:** QEMU reports the source and destination accesses of MOPS copies to plugins.

### BINSEC cannot decode much of what rind runs

- **Breaks:** BINSEC 0.11.3 stops at instructions it cannot decode: on x86_64, AES-NI, VAES, and every EVEX encoding; on aarch64, the crypto extension's AES, PMULL, and SHA instructions, SHA3's, every SVE encoding, such as SVE2's `xar`, and the `msr` that sets DIT. It also cannot decode x86_64's `VSHA512` instructions, which rind does not run.
- **Workaround:** `admin/ct-binsec`'s `UNDECODED` denies those features, leaving their paths to `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-qemu`, but for the verified-garbage routines in its `CONTRACTS`, such as the AVX-512 ML-KEM-768 and IFMA P-256 verification, which it stubs by their Lean leakage contracts to check the Rust around them.
- **Reported:** no; a feature request, which rind does not file (AGENTS.md).
- **Goes when:** a BINSEC release decodes each, feature by feature.

### BINSEC cannot decode instructions `admin/ct-binsec` stubs

- **Breaks:** BINSEC 0.11.3, with unisim_archisec 0.0.14's decoders, stops with `uninterpreted` at these instructions rind's code or glibc runs: on x86_64, `stc` (`f9`), `clc` (`f8`), `movmskps` and VEX `vmovmskps`, `vmovshdup` (VEX F3 0F 16), and at `opt-level = "z"` `vbroadcastf128` (VEX.256 0F38 1A), `vextractps` to memory (VEX.128 0F3A 17), and with fat LTO `vextractf128` to a register (VEX.256 0F3A 19), `stmxcsr` and `ldmxcsr` (0F AE /3 and /2, which Intel's MXCSR mitigation runs on a CPU that needs it), and the `syscall` in glibc's `mprotect`; on aarch64, `mrs xN, tpidr_el0` (glibc's `malloc`), `tbl` with one to four table registers (8B and 16B), `cnt` (8B and 16B), and `umaxp` (2S and 4S).
- **Reproduce:** `admin/ct-binsec` with `STUBS` emptied stops at the first one its harnesses reach, such as `stc` in `ct_binsec_ecdh_p521` on x86_64 or `tbl` in `ct_binsec_aes` on aarch64; with `CARGO_PROFILE_RELEASE_OPT_LEVEL=z`, `vbroadcastf128` in `ct_binsec_chacha20`. Removing just `umaxp` stops `ct_binsec_mldsa_87` at `umaxp v0.2s, v0.2s, v0.2s` on aarch64.
- **Workaround:** `admin/ct-binsec`'s `STUBS` gives each its effect in BINSEC's script language from objdump's disassembly of the test binary and glibc: position-independent encodings use `replace opcode` (which matches exact bytes), while RIP-relative memory operands (such as `opt-level = "z"`'s `vbroadcastf128` in ChaCha20) use per-site `replace <addr> by ... jump at <next> end` stubs resolved against each image's loaded base address; `tbl`, a constant-time table lookup, becomes a shift of the whole table, which needs no branch; `umaxp` selects each unsigned pairwise maximum with a conditional expression so checkct still tracks branches on the result; `stmxcsr` stores MXCSR's default, and `ldmxcsr` only loads its operand, since BINSEC models no floating-point state. Its script makes `mprotect` succeed without its system call.
- **Reported:** [binsec/binsec#72](https://github.com/binsec/binsec/issues/72) for `cnt`, which BINSEC decodes but lifts to an operator its own parser rejects; the rest are feature requests, which rind does not file (AGENTS.md).
- **Goes when:** a BINSEC release decodes them, or `replace opcode` matches an encoding by mask, so one stub covers every encoding of an instruction. `binsec -isa amd64 -disasm-decode <hex>` (`-isa aarch64` with the bytes in memory order) shows whether a release decodes an encoding without a harness.

### BINSEC renames a value past its copy's life

- **Breaks:** BINSEC 0.11.3 optimizes each straight run of code by renaming a value to the variable it is copied to, such as `r14` to the temporary `mov %r14,%rax` copies it through, and renames every use, including those after the temporary holds something else. The portable backend's P-256 `fe_from_mont` on x86_64 then computes a wrong result, so BINSEC refuses a P-256 key the CPU loads, and explores nothing after that.
- **Reproduce:** without the patch, `ct_binsec_ecdsa_p256`, `ct_binsec_hpke`, and `ct_binsec_key_encodings` panic on x86_64 under `RUSTFLAGS=$(<sh/portable.rustflags)`.
- **Workaround:** `admin/binsec-alias.patch`, which `flake.nix` applies, renames only while the copy lives.
- **Reported:** no; waits for the maintainer's approval to post.
- **Goes when:** a BINSEC release fixes `Default.commit` in `src/sse/compiler.ml`.

### BINSEC rotates a vector register wrong

- **Breaks:** BINSEC 0.11.3 leaves half of the destination stale for aarch64's 16-byte `ext` when its second source is also its destination, as in `ext v0.16b, v0.16b, v0.16b, #8`, which LLVM ends a big-endian store with. The encoded P-256 and P-521 public keys then come out wrong, so BINSEC refuses a key the CPU loads, and explores nothing after that.
- **Reproduce:** in the `binsec` shell, `binsec -isa aarch64 -disasm-decode 0040006e` assigns bits 0 to 63 of `q0` alone. With `ext` taken out of `admin/ct-binsec`'s `STUBS`, `ct_binsec_ecdsa_p256` panics on aarch64.
- **Workaround:** `admin/ct-binsec`'s `STUBS` gives every `ext` its effect.
- **Reported:** no; waits for the maintainer's approval to post.
- **Goes when:** a BINSEC release assigns all 128 bits for that encoding.

### BINSEC cannot decode glibc's string functions

- **Breaks:** glibc picks `memcpy` and friends for the CPU, and BINSEC 0.11.3 cannot decode the `xtest` in its TSX `_rtm` variants, the EVEX encodings of its AVX-512 ones, or aarch64's SVE `memcpy`.
- **Workaround:** `admin/ct-binsec`'s `LIBC` replaces whichever `memcpy`, `memmove`, `memset`, `memcmp`, and `bcmp` glibc picked with byte loops, as valgrind replaces them. Added in [kixel-ai/rind#604](https://github.com/kixel-ai/rind/pull/604).
- **Reported:** no; a feature request, which rind does not file (AGENTS.md).
- **Goes when:** BINSEC decodes them; the byte loops then only shorten the search.

### gdb dumps a guarded thread stack empty

- **Breaks:** glibc marks a thread stack's guard pages with `MADV_GUARD_INSTALL`, inside the stack's own mapping, so gdb fails to read the mapping and its core dump holds the stack empty.
- **Reproduce:** `generate-core-file` in a thread of any Rust test on a kernel and glibc that install guard regions; BINSEC then finds the stack unmapped.
- **Workaround:** `admin/ct-binsec` calls `madvise(MADV_GUARD_REMOVE)` on the stack's mapping before dumping.
- **Reported:** [sourceware bug 33855](https://sourceware.org/bugzilla/show_bug.cgi?id=33855), fixed in gdb 18.1.
- **Goes when:** the flake's gdb is 18.1 or later.

### BINSEC stalls on AVX2 P-384 public-key derivation

- **Breaks:** BINSEC 0.11.3 stalls in `vg_p384_mul4_avx2` while deriving the public key from the first private scalar in `ct_binsec_ecdsa_p384`. Both [weekly x86_64 builds](https://github.com/kixel-ai/rind/actions/runs/51959825540) reached 4,388 distinct instructions in 480 seconds without a solver query or a completed path.
- **Reproduce:** Restore the byte loop for every secret mark in `admin/ct-binsec` and run `admin/ct-binsec --timeout 60 ct_binsec_ecdsa_p384` on x86_64 with AVX2, BMI2 and ADX.
- **Workaround:** `admin/ct-binsec` gives each 48-byte mark one fresh 384-bit secret instead of concatenating 48 independent bytes. Both allow every bit pattern. The same core then finishes in 12 seconds, including the assembly. `ct_binsec_planted_p384_index` checks that successive marks give independent last bytes.
- **Reported:** No upstream report for [this stall](https://github.com/kixel-ai/rind/issues/2962) yet. [binsec/binsec#73](https://github.com/binsec/binsec/issues/73) describes a similar stall in different code.
- **Goes when:** Both x86_64 builds complete the signing check with the byte loop.

### BINSEC stalls on some ML-KEM ciphertexts

- **Breaks:** `ct_binsec_mlkem*` decapsulates a ciphertext, and for about one in a hundred of them BINSEC 0.11.3 stops making progress inside `kpke_encrypt`'s re-encryption: it sends the solver no query and visits no more than a few hundred thousand instructions in 480 s, where the others finish in under ten seconds. A sampled `gdb` backtrace caught it building a term, inside `Term.sizeof`, but one sample does not show where the time goes. A given ciphertext always stalls, so it is the input, not the runner, and swapping one half of a stalling ciphertext for another's makes it finish.
- **Reproduce:** run `admin/ct-binsec --timeout 60 ct_binsec_mlkem512` on the portable backend a few hundred times with a random `encaps()` message, as the check did before it pinned one.
- **Workaround:** the harness encapsulates a fixed message, so every run explores a ciphertext that finishes on every backend. Which ciphertexts stall moves with the compiled code: [kixel-ai/rind#870](https://github.com/kixel-ai/rind/pull/870)'s counted loops made the pinned `0x5a` message stall ML-KEM-768 on the portable backend, and `0x00` stall ML-KEM-1024, so the harness now pins `0x01`, which finishes every parameter set on x86_64 and portable in under ten seconds. A change that stalls the pinned message picks another, rather than raising the timeout.
- **Reported:** no; it has no minimal reproducer. It may share the cause of [binsec/binsec#73](https://github.com/binsec/binsec/issues/73), which rind reported for SHA-512 rounds feeding s2n-bignum's `bignum_tomont_p384`.
- **Goes when:** BINSEC builds that term without the stall; the harness may then draw random messages again.

### BINSEC stalls on aws-lc's NEON GHASH

- **Breaks:** BINSEC 0.11.3 visits about 1,400 instructions in 480 s of `gcm_ghash_neon`, aws-lc's GHASH for aarch64 CPUs without PMULL, hashing one block under a secret key, and sends the solver no query, as in the entries above. We took no backtrace, so the cause is suspected: the routine's 24 8-bit `pmull` per block on secret operands, whose terms it may stall building. `gcm_init_neon` on a secret key finishes in 7 s. Seals and opens of 21 bytes under AES-128, -192, and -256 time out, as does a 16-byte AES-128 seal without AAD and `ghash` of one, two, and five secret blocks, so splitting the region does not help.
- **Reproduce:** run the `neon_ghash` harness of [kixel-ai/rind@c83ba96f0](https://github.com/kixel-ai/rind/blob/c83ba96f0/rind/src/test/binsec.rs) (`ct_binsec_ghash_1`) with `admin/ct-binsec --timeout 480` on aarch64 Linux.
- **Workaround:** `admin/ct-binsec` applies the leakage theorem in `Rind/Aarch64/GhashNeonCt.lean` at the NEON GHASH call. BINSEC checks key setup and the AES-GCM caller, including its use of the secret accumulator.
- **Reported:** no.
- **Goes when:** BINSEC can check the original GHASH routine within the scheduled 480-second budget.

## Proofs

### verified-garbage preserves ZF after BTR

- **Breaks:** The pinned `execBtr` follows Intel, but AMD leaves ZF undefined. Rind supports both.
- **Reproduce:** Replay the original BTR rows from [the contributor PR](https://github.com/kixel-ai/rind/pull/1887) with `admin/prove cosim`. HOL Light reports an undefined ZF.
- **Workaround:** `admin/import-vg-models` sets ZF to `none` in the vendored model and removes the taint proof's use of the old ZF.
- **Reported:** No upstream post. Rind owns its vendored model.
- **Goes when:** The pinned model defines only CF after BTR and its proof checks with that change.

### slean refuses external modules with Lake traces

- **Breaks:** [slean](https://github.com/vjeux/slean)'s Lake replaces `LEAN_PATH` when elaborating and rejects stock dependencies with adjacent `.trace` files as stale outputs of the workspace.
- **Reproduce:** With stock Aeneas built, point a package with no targets in the proof-only workspace at its library directory. Building `Rind.Core.Basic` reports that `Aeneas` is from an earlier build.
- **Workaround:** `admin/lean_cache.py` exposes the stock dependencies' module and IR files as links in a package without build rules. slean hashes the imports itself. Stock Lean builds the checkers and replays the proof declarations in a separate environment.
- **Reported:** No. This is [slean's deliberate stale-output check](https://github.com/vjeux/slean/blob/v4.36.0-slean.1.27.0/ports/slean-lake/src/build/nobodys.rs).
- **Goes when:** slean can consume a read-only stock Lake dependency build directly and track changes to its imports.

### slean's builds of one input differ

- **Breaks:** Two slean builds of the same module and imports can write different `.olean` parts, usually only `.olean.server` or `.olean.private`. Of 1,757 modules, 81 differed between azure-x64's build and the shared cache's. Lake hashes a module's imports into its key, so every importer of the other copy misses the cache.
- **Reproduce:** Build the proofs twice with separate empty `LAKE_CACHE_DIR`s and compare the outputs that both caches map from one input.
- **Workaround:** `admin/lake-cache-sync` keeps the first build that was shared and replaces a host's own with it, so hosts of one architecture converge on one copy.
- **Reported:** No.
- **Goes when:** slean writes the same bytes for the same input.

### Lake restores empty artifacts

- **Breaks:** Lake can successfully restore an empty cached `.olean` by hard link. Lean then rejects the import with `invalid header`. Run `admin/test-lean-cache` in the proof shell to reproduce it.
- **Workaround:** On failure, `admin/lean_cache.py` unlinks empty Lean outputs in the checkout and retries once with a private cache. Shared objects and output records stay untouched. The wrapper covers both `proofs/` and the standalone `verified-garbage` Lake workspace.
- **Reported:** No upstream report from rind. [kixel-ai/rind#2199](https://github.com/kixel-ai/rind/issues/2199) tracks the local failure.
- **Goes when:** Lake validates restored artifacts and repairs stale checkout links before reporting success.

### Sail Lean output and tuple assignments

- **Breaks:** Sail 0.20.3's split Lean output aborts with `Invalid_argument("List.combine")` on the pilot. In single-file output, assigning the pair from `AddWithCarry` to local variables translates to a nested `let _ : Unit`, leaving both the result and flags undefined. The same loss affects the masks from `DecodeBitMasks`, the lane and saturation flag from `SignedSatQ`, CCMP’s flags, UMOV’s lane size and MOVI’s operation. Reproduce with `admin/sail-snapshot` by omitting `--lean-single-file` or the binding rewrites in `admin/import-sail`, respectively.
- **Workaround:** generate a single file. Bind each pair with `let` at its sole assignment. Bind the CCMP flags outside the inner block. Bind the UMOV size and MOVI operation to the results of their matches. The original Sail sources stay pinned and unmodified.
- **Reported:** [split output](https://github.com/rems-project/sail/pull/1754) and [tuple assignments](https://github.com/rems-project/sail/pull/1772).
- **Goes when:** the pinned binary release includes each fix and the regenerated slice passes replay.

### Aeneas cannot translate several kinds of Rust

- **Mutable chunk iteration:** A loop over `chunks_mut` generates `chunks_mut_back back` in each result branch. The template expects a `ChunksMut`, but the loop returns a function from `ChunksMut` to `ChunksMut`.
- **x86_64 workaround:** The composed GCM loop indexes `as_chunks_mut::<3072>()` instead. In an indexed CBC decryption experiment, reading bytes in a nested loop after a mutable slice write also reached the [known join failure](https://github.com/AeneasVerif/aeneas/issues/1513) at `InterpMatchCtxs.ml:420`. Passing whole blocks by value avoided that join.
- **RSA:** In `VerifyingKey::to_pkcs1_der`, `?` on `Result<&mut [u8], Error>` translates to a pair pattern on the single result of `Try::branch`. An explicit match preserves the borrow. In `divide_exact_odd`, the inner subtraction loop hits the same loan join at `InterpMatchCtxs.ml:420` as CBC. `sub_masked` gives it a fresh borrow. Aeneas cannot translate `generate_key`'s loop within a loop, so `rsa_priv/generate.rs` searches for each pair of primes in its own function, `pair`.
- **Breaks:** Aeneas cannot translate function pointers, `&dyn` calls, closures that return a borrow of their argument, `'static` and nested borrows, raw-pointer loads, atomics, and some standard-library impls, so the Rust that uses them stays untranslated.
- **Workaround:** `proofs/` models that Rust by hand, quote-checked against the source by `admin/prove`. [Its quest](/quest/m4/aeneas-fn-pointers.md) lists each model, with the Aeneas issue that blocks it where one exists. Where restructuring keeps the speed, the Rust changes instead. Random sources are `&mut impl RandomSource`, a `Digest` holds its `Id` instead of a `&'static Algorithm`, and the signature modules' `Buffer::from_slice` copies written bytes instead of taking a closure that returns them. `asn1::same_any` compares two `Any`s taken by value, since Aeneas cannot translate `Any`'s derived `PartialEq`, which compares the slices both sides borrow through a borrow of each. In the 32-bit P-256 and P-384 backends, fixed loops avoid zipped borrows. Each curve's product and order reduction share a multiply-add loop so the translator sees the same carry step at every word. In `mid/p384.rs`, `public_precomp_w5` copies each row by index because Aeneas cannot join the loop contexts of `as_chunks_mut::<18>().0.iter_mut().zip(r)`. The `State`s behind incremental AES-GCM (`mid/gcm_sealer.rs`) and ChaCha20-Poly1305 (`mid/chacha20poly1305.rs`) take their key by argument at each step, so their proofs need no key borrowed across mutable calls. `rind::aead` avoids five more forms: `?` in a function that returns a `Result` or `Option` of a `&mut`; a slice pattern on `&[&[u8]]`; a match on an `Option<&[u8]>` beside a live mutable borrow; a loop, or an `if` whose branches rejoin, while a `&[&[u8]]` is live (`Could not match the contexts`); and an `Option` of two `&mut [u8]` returned after another function's borrow ends, which prints a term Lean misparses.
- **HKDF-Expand:** In `high/hkdf.rs`, `write_blocks` and `update_parts` recurse because Aeneas translates no loop with a slice of borrows in scope ([AeneasVerif/aeneas#1186](https://github.com/AeneasVerif/aeneas/issues/1186)). In `high/hpke.rs`, `derive_nist` does too, for the borrow nested in its `Labels`. Restore the loops once it does.
- **Reported:** per limitation, in that quest. Posting to Aeneas requires maintainer approval.
- **Goes when:** each limitation lifts, model by model.

### Aeneas cannot translate repeated borrows through an indexed state

- **Breaks:** libcrux-poly1305 0.0.8's HACL\* streaming Poly1305, which the 32-bit portable backend runs, reaches each field of its one-element state slice through a fresh `state[0]`, `&mut (state[0usize]).buf` among them, while `block_state`, borrowed the same way, stays live. Charon extracts `reset` and `update`, but the Aeneas the proofs pin rejects those repeated projections through the indexed borrow, so the proofs could not translate the code rind compiles.
- **Workaround:** rind copies the module, HACL\*'s `Hacl_MAC_Poly1305` as libcrux-poly1305 0.0.8 ships it, into `low/portable/mac_poly1305.rs`, where `reset` and `update` borrow `state[0]` once and reach every field through that borrow, and drops the crate (maintainer, 2026-12-04, on [kixel-ai/rind#1451](https://github.com/kixel-ai/rind/pull/1451)). The copy is otherwise libcrux's text, less its module paths and the `malloc` and `mac` rind does not call, and with the next entry's renamed locals.
- **Reported:** [AeneasVerif/aeneas#1638](https://github.com/AeneasVerif/aeneas/issues/1638).
- **Goes when:** Aeneas translates the repeated projections and the next entry's gap closes; the copy can then take libcrux's text unchanged.

### Aeneas copies local names Lean cannot parse

- **Breaks:** Aeneas names each Lean local after its Rust local, and Lean cannot parse `·` in an identifier, so the translation of libcrux-poly1305 0.0.8's `reset` and `update`, whose key locals are `k·` and `k·1`, does not elaborate.
- **Workaround:** rind's copy in `low/portable/mac_poly1305.rs` names them `k_` and `k_1`.
- **Reported:** [AeneasVerif/aeneas#1639](https://github.com/AeneasVerif/aeneas/issues/1639).
- **Goes when:** Aeneas renames locals Lean cannot parse.

### Aeneas cannot translate an auto trait's built-in impl

- **Breaks:** a trait with `UnwindSafe` or `RefUnwindSafe` among its supertraits needs that auto trait's built-in impl wherever the translation instantiates it at a concrete type, and Aeneas stops there with ``Unhandled `BuiltinOrAuto` for trait``; `Send`, `Sync`, and `Unpin` translate. Charon's `--exclude` and `--remove-unused-clauses` do not remove the clause Aeneas fails on.
- **Reproduce:** add `UnwindSafe` to the supertraits of `mid::mlkem::Params` and run `admin/prove lean Rind.X86_64.MlKem.Funs`.
- **Workaround:** ML-KEM's `Params`, `FixedArray`, and `Vector` and the KEM API's `Plain` leave both out. `high::kem`'s public types implement them explicitly for every algorithm, and a constant beside those impls checks that each algorithm's own types have them, so a generic caller still has both on every key, ciphertext, and secret. ML-DSA's `Params` and `mid::util::ByteArray` leave them out too, and `high::signature::ml_dsa`'s public types do the same as `high::kem`'s. `admin/aeneas-lint` requires a comment to allow those supertraits.
- **Reported:** [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642).
- **Decided:** 2026-12-22 (maintainer, [kixel-ai/aeneas#1](https://github.com/kixel-ai/aeneas/pull/1#issuecomment-7960895184)): run no Aeneas patched by our own agents, which would weaken trust in every proof.
- **Goes when:** an upstream Aeneas release handles both markers and rind pins it. The bounds can then return to the traits.

### Aeneas cannot translate an impl whose methods use the impl

- **Breaks:** a trait impl whose method passes the impl itself to a generic function, as each parameter set's `keygen` calls `DecapKey::<Self>::keygen_mitigated`, is one recursive group of a function and an impl, which Aeneas refuses with `Detected groups of mixed mutually recursive definitions`.
- **Reproduce:** move the methods of `mid::mlkem::Operations` into `Params` and their bodies from `operations!` into each parameter set's `impl Params`. Run `admin/prove lean Rind.X86_64.MlKem.Funs`.
- **Workaround:** `Params` holds a set's constants and types, and `Operations: Params` the methods, whose generic functions need only `Params`. `mid::mldsa` splits its traits the same way.
- **Reported:** [AeneasVerif/aeneas#1264](https://github.com/AeneasVerif/aeneas/issues/1264).
- **Goes when:** Aeneas translates such a group.

### Aeneas mistranslates `ok_or` on a mutable borrow

- **Breaks:** `option.ok_or(error)?` on an `Option<&mut [T]>` translates to a definition whose write-back does not type-check, as in `rsa::KeyPair::sign`.
- **Reproduce:** write that method's `let … else` as `.ok_or(Error::WrongLength)?` and run `admin/prove lean Rind.X86_64.Rsa.Funs`.
- **Workaround:** `let Some(output) = … else { return Err(…) }`.
- **Reported:** not yet: the maintainer approves each report outside rind's organizations.
- **Goes when:** Aeneas translates it.

### Aeneas emits slice inequality only when reached

- **Breaks:** the target translation emits a slice `PartialEq` dictionary with the default `ne` field omitted, while the ML-KEM family reaches the field and emits it explicitly using `impl_def`.
- **Reproduce:** compare `Slice.Insts.CoreCmpPartialEqSlice` in the target and ML-KEM outputs of `admin/prove lean` before the family is installed.
- **Workaround:** the installer checks the exact explicit default and compares the rest of the declaration against the target's. `MlKem/FunsExternal.lean` proves the target's field reduces to that default on both targets.
- **Reported:** no; a feature request, which rind does not file (AGENTS.md).
- **Goes when:** Aeneas always emits the same dictionary.

### Aeneas names a function item's impl after a type parameter

- **Breaks:** passing a tuple struct's constructor or a method as a function makes Aeneas name the function item's `FnOnce` impl `P.Insts.CoreOpsFunctionFnOnce…` after a type parameter `P`, not after the item. Inside a definition generic over `P`, as `.map(Self)` in `high::signature::ml_dsa::PublicKey::new`, `.map(Self::from_parts)` in its `KeyPair::generate`, and `.map(Signature)` in its `KeyPair::sign` did, Lean reads the name as field notation on `P` and fails with `Invalid field notation`. Where `admin/prove` leaves the impl opaque, as it did for `.map(Self)` in `low::aarch64::mlkem768_vg::Encaps::check`, a hand model in `FunsExternal.lean` takes that receiver-only name, which `admin/spec-tests/check-core-models` cannot tell from a standard-library model's.
- **Reproduce:** write `mldsa::PublicKey::from_bytes(bytes).map(Self)` back in `PublicKey::new` and run `admin/prove lean`: `.generated/Rind/Aarch64/MlDsa/Funs.lean` and `.generated/Rind/X86_64/MlDsa/Funs.lean` fail.
- **Workaround:** `PublicKey::new` and `KeyPair::sign` apply the constructor directly, `Ok(Self(…?))`, and ML-DSA's `KeyPair::generate` calls `Self::from_parts` on the value `?` unwraps. `Encaps::check` and `mid::mlkem::Ciphertext::from_slice` apply their constructors directly too, `Some(Self(…?))`, and `check-core-models` refuses a hand model named `P.Insts.CoreOpsFunction…`. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#1636](https://github.com/AeneasVerif/aeneas/issues/1636).
- **Goes when:** Aeneas names the impl after the function item.

### Aeneas cannot translate `<[T]>::first_chunk` passed as a function

- **Breaks:** passing `<[T]>::first_chunk`, which returns an array borrowed inside an `Option`, as a function, as `.and_then(<[u8]>::first_chunk)` in `mid::mldsa::tr_of` did, stops Aeneas with `Unimplemented` building that signature's region hierarchy (`RegionsHierarchy.ml`). A direct call translates, but only with a hand model of `first_chunk`, which `proofs/Rind/Core/` no longer has: `try_into` a slice of `N` elements instead.
- **Reproduce:** write `tr_of` back as `sk.get(2 * SEED_LEN..).and_then(<[u8]>::first_chunk)`, returning `&[u8; TR_LEN]`, and run `admin/prove lean`.
- **Workaround:** `tr_of` copies `tr` into an array it returns, and `mldsa::KeyPair::tr` returns that copy. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#1193](https://github.com/AeneasVerif/aeneas/issues/1193), a trait method passed to `.map` stopping at the same `Unimplemented`.
- **Goes when:** Aeneas translates a borrowing function passed as a value.

### Aeneas names a generic function alike for shared and mutable borrows

- **Breaks:** Aeneas gives a generic standard-library function one Lean name for every type it is called at, but a call that returns a mutable borrow takes a write-back that one returning a shared borrow lacks, so no one model types both. `mid::mldsa::Polys::polys` called `Option::unwrap_or_default` on an `Option<&[Poly]>` and `Polys::polys_mut` on an `Option<&mut [Poly]>`, and Lean rejects one or the other.
- **Reproduce:** write `self.0.as_deref().unwrap_or_default()` back in `Polys::polys` and run `admin/prove lean`: `.generated/Rind/Aarch64/MlDsa/Funs.lean` and `.generated/Rind/X86_64/MlDsa/Funs.lean` fail.
- **Workaround:** `Polys::polys` matches on the `Option`, and `proofs/Rind/Core/Basic.lean` models `unwrap_or_default` of a mutable borrow alone.
- **Reported:** [AeneasVerif/aeneas#1643](https://github.com/AeneasVerif/aeneas/issues/1643), as the mutable call's ill-typed translation.
- **Goes when:** Aeneas names a function's shared and mutable instances apart.

### Aeneas's Lean resolves a Rust item named `Array` to itself

- **Breaks:** Aeneas writes Lean's `Array` unqualified, so inside the namespace of a Rust item named `Array`, such as ML-KEM's trait was in `mid::mlkem`, every array type in that module's declarations names the trait instead, and Lean rejects them.
- **Reproduce:** rename `mid::mlkem::FixedArray` back to `Array` and run `admin/prove lean`: `.generated/Rind/X86_64/MlKem/Types.lean` fails with `Application type mismatch` at `mid.mlkem.Vector`.
- **Workaround:** the trait is named `FixedArray`, and `mid::util`'s byte arrays' trait, which ML-DSA's `Params` brings into the translation, `ByteArray`. Neither is nameable outside rind, so the names cost no API. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#1554](https://github.com/AeneasVerif/aeneas/issues/1554), the same capture for a definition named `ok`.
- **Goes when:** Aeneas qualifies the names it emits, as `Aeneas.Std.Array`.

### Aeneas emits duplicate trait-clause fields

- **Breaks:** Aeneas names a trait's clauses on the same non-generic trait alike: both of `ZeroablePrimitive`'s `Copy` clauses, which `NonZeroU32::get` brings in, `markerCopyInst`, and all three of ML-DSA's `Params` bounds on its encodings, `type PublicKey: ByteArray` and its siblings, `utilByteArrayInst`. `high::kem::Algorithm`'s `Plain` and `Clone` bounds on its associated types repeat too, in the trait and in each impl. Lean refuses the duplicate fields.
- **Reproduce:** `admin/prove lean` without the renames fails in each target's `.generated/Rind/<target>/Kdf/Types.lean`, `MlDsa/Types.lean`, and `MlKem/Types.lean`.
- **Workaround:** `admin/prove` renames the second `markerCopyInst` to `markerCopyInst1`, and each `utilByteArrayInst` after its type, as `utilByteArrayPublicKeyInst`, in `admin/prove_lib/normalize.py`. It renames `Algorithm`'s bounds the same way, in the structure and in each impl, whose fields come in one order, and Lean checks each against its type. The translation still names each ML-DSA bound it reads `utilByteArrayInst`, which `FunsExternal` defines by the array's type (`mid.mldsa.Params.ByteArrayOf`), as Rust picks the bound: the translation takes the types as distinct variables, so each use matches exactly one. Lean must learn an array's type before the translation branches on a value computed after it, or it reports the bound's instance problem stuck, so `mldsa::KeyPair::from_secret_key` builds its public key, and reads `tr` from its private key, before it checks the key.
- **Reported:** [AeneasVerif/aeneas#1051](https://github.com/AeneasVerif/aeneas/issues/1051), also reported as [#1245](https://github.com/AeneasVerif/aeneas/issues/1245); the open [#1142](https://github.com/AeneasVerif/aeneas/pull/1142) would fix both.
- **Goes when:** Aeneas names the clauses apart.

### Aeneas crashes on a checked mutable split

- **Breaks:** the pinned Aeneas crashes translating `high::pkcs1::encode_pss_sig` for x86_64 when the encoder splits its output with `split_at_mut_checked`, as the encoder before kixel-ai/rind#1185 did, so the RSA-PSS signing proof could not be written against it.
- **Reproduce:** write `encode_pss_sig`'s ranges back as `split_at_mut_checked` and run `admin/prove lean`: the x86_64 translation stops inside `encode_pss_sig`.
- **Workaround:** `encode_pss_sig` takes each range with `get_mut` and `checked_sub`, matching on the result, which refuse exactly where the split did. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#1641](https://github.com/AeneasVerif/aeneas/issues/1641).
- **Goes when:** Aeneas translates `split_at_mut_checked`.

### Aeneas writes a `get_mut(start..)` back in the wrong place

- **Breaks:** Aeneas's model of `<[T]>::get_mut` on a `RangeFrom` (`core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut` in its `Std/Slice.lean`) writes the subslice back as the new subslice followed by the old one, `s'.val ++ s.val.drop start`, where Rust leaves `s[..start] ++ s'`; its `index_mut` on a `RangeFrom` writes back with `setSlice!`, as Rust does. A proof of code that writes through `get_mut(start..)` would be about other bytes than the code writes.
- **Reproduce:** read the definition, or write `high::pkcs1::encode_oaep`'s message range back as `out.get_mut(m_start..)` and try to prove `encode_oaep_spec`: the written-back buffer is not the one the RFC encodes.
- **Workaround:** `encode_oaep` and `decode_oaep` take each range with both ends, as `get_mut(start..end)`, whose model writes back with `setSlice!`. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#1534](https://github.com/AeneasVerif/aeneas/issues/1534).
- **Goes when:** Aeneas writes the `RangeFrom` back with `setSlice!`.

### Aeneas types a comparison by its use

- **Breaks:** Aeneas writes a comparison as Lean's `Prop`, which Lean turns into a `Bool` where the argument it fills is one; passed to a generic function, such as `low::ct::into_public`, it stays a `Prop`, and Lean cannot branch on the result: ``failed to synthesize `Decidable b` ``.
- **Reproduce:** write `low::ct::into_public(lo < bound)` in `low::generic::mldsa_poly::rej_eta` and run `admin/prove lean`: `.generated/Rind/Aarch64/MlDsa/Funs.lean` fails.
- **Workaround:** `rej_eta` compares in `below`, which returns a `u32`. `admin/aeneas-lint` refuses the idiom in translated modules.
- **Reported:** [AeneasVerif/aeneas#920](https://github.com/AeneasVerif/aeneas/issues/920).
- **Goes when:** Aeneas writes comparisons as `decide`.

### Aeneas types an infallible trait-default constant as pure

- **Breaks:** Aeneas gives a trait's default constant whose body cannot fail a pure type, but writes its body, which reads the trait's other constants, as a `do` block, which Lean refuses: ``invalid `do` notation``. ML-DSA's `Params::ETA_PACKED`, as `if Self::ETA == 2 { 96 } else { 128 }`, was one.
- **Reproduce:** restore that body and run `admin/prove lean`: `.generated/Rind/Aarch64/MlDsa/Funs.lean` fails at `Params.ETA_PACKED.default`.
- **Workaround:** `ETA_PACKED` multiplies, which can overflow, so Aeneas types it as fallible.
- **Reported:** [AeneasVerif/aeneas#1640](https://github.com/AeneasVerif/aeneas/issues/1640).
- **Goes when:** Aeneas types such a constant as `Result`, or writes its body without `do`.

### dmtcp_command fails a checkpoint that succeeds

- **Breaks:** `dmtcp_command --kcheckpoint` sends a blocking checkpoint and then a checkpoint, which the coordinator refuses once the first has killed the computation, so DMTCP 4.1.1's command prints `Computation was checkpointed and killed.` and exits 2. It prints the same when the computation dies during the checkpoint, having written nothing.
- **Reproduce:** `dmtcp_launch --new-coordinator --port-file port sleep 100 &`, then `dmtcp_command --coord-port "$(<port)" --kcheckpoint; echo $?` prints 2 beside the checkpoint it wrote.
- **Workaround:** `admin/prove_lib/session.py` ignores the exit status and requires the checkpoint file once the computation has exited.
- **Reported:** no; it still fails on DMTCP 4.2.0, and is fixed on DMTCP's `main` (checked at 8678983d67) for its next release.
- **Goes when:** the flake's DMTCP is a release whose `dmtcp_command --kcheckpoint` exits 0 once it has checkpointed and killed the computation.

### DMTCP cannot checkpoint HOL Light on aarch64

- **Breaks:** on aarch64 Linux, DMTCP 4.1.1 kills HOL Light before it finishes the checkpoint, leaving only a `ckpt_*.dmtcp.temp` of about 260 MB.
- **Reproduce:** without the refusal below, `sh/subshell.sh hol-light -- admin/prove session aarch64 /dev/null` on an aarch64 Linux host fails once the base file has loaded ([kixel-ai/rind#3110](https://github.com/kixel-ai/rind/issues/3110)).
- **Workaround:** `admin/prove`'s `session` refuses any host but x86_64 Linux.
- **Reported:** no; it has no reproduction outside HOL Light yet.
- **Goes when:** the flake's DMTCP checkpoints and restores a session on aarch64 Linux.

### Mathlib's cache unpacks a copy into each checkout

- **Breaks:** `lake exe cache get` decompresses all of Mathlib, about 6.7 GB, into each checkout's `proofs/.lake/packages`, and Lake unpacks Aeneas's release archive the same way, neither into Lake's artifact cache, so worktrees share none of it. Reservoir serves no Lake cache outputs for Mathlib's releases that `lake cache get` could fetch instead.
- **Reproduce:** `lake cache get --package=mathlib --repo=leanprover-community/mathlib4` in `proofs/` finds no outputs in 100 revisions.
- **Workaround:** `admin/prove` restores Mathlib and Aeneas from Lake's artifact cache with `lake build --no-build --no-cache` and falls back to Mathlib's cache and Aeneas's archive only when that misses, then puts both in Lake's cache for the next checkout.
- **Reported:** no; a feature request, which rind does not file (AGENTS.md).
- **Goes when:** Mathlib's cache and Lake's release archives unpack through Lake's artifact cache, or Reservoir serves Mathlib's outputs.

### s2n-bignum's ML-DSA pointwise multiplication theorems assume disjoint inputs

- **Breaks:** s2n-bignum's `MLDSA_POINTWISE_ACC_L{4,5,7}_CORRECT` on x86_64 and aarch64 and `MLDSA_POINTWISE_CORRECT` on x86_64 require disjoint inputs. The upstream `_SAFE` theorems keep that hypothesis. Rust's two shared borrows may alias, so the [composition rule](/quest/m2/verified/README.md#composition-rule) precludes relying on those theorems for all calls.
- **Workaround:** rind proves the arithmetic on the emitted blocks in Lean with overlapping inputs. `proofs/Rind/Aarch64/MlDsaAccAsm.lean` covers the three NEON accumulations and `proofs/Rind/X86_64/MlDsaPointAsm.lean` covers the AVX2 product and three accumulations. `proofs/Rind/<Arch>/MlDsaCt.lean` proves the branch and address traces agree for equal public pointers.
- **Reported:** no; the maintainer chose not to post a patch ([kixel-ai/rind#1449](https://github.com/kixel-ai/rind/pull/1449)).
- **Goes when:** the pinned s2n-bignum correctness and trace theorems allow overlapping shared inputs on both targets. The local Lean proofs remain valid independently.

### s2n-bignum's ML-DSA ETA proofs leave `type_invention_error` enabled

- **Breaks:** s2n-bignum's x86_64 `mldsa_rej_uniform_eta2_VARIABLE_TIME.ml` and `mldsa_rej_uniform_eta4_VARIABLE_TIME.ml` set `type_invention_error := true` globally and leave it set. `keccak_spec.ml`, loaded after them in the same session, then fails on its polymorphic shift lemma.
- **Workaround:** `admin/hol-axioms-x86_64.toml` cites both ETA routines last in the default print session, after the Keccak routines.
- **Reported:** no; upstream sets it on purpose for its own one-file proof runs.
- **Goes when:** each cited proof loads in a session of its own, or upstream restores the flag after its proofs.

### s2n-bignum's `curve25519_x25519base_alt` theorems overstate its length

- **Breaks:** s2n-bignum's x86_64 `CURVE25519_X25519BASE_ALT_CORRECT` and `CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT` count the 4-byte `endbr64` twice, so they assume 4 bytes of code past the routine's end. `admin/hol-axioms` accepts that only where the wrapper's register restores fill those bytes.
- **Reproduce:** the subroutine theorem in `thirdparty/s2n-bignum/x86/proofs/curve25519_x25519base_alt.ml` assumes `0x2f51` bytes, and the routine is `0x2f4d` long.
- **Workaround:** `admin/parse-asm/driver.x25519.py` emits the routine as inline `asm!`, whose wrapper restores registers after it.
- **Reported:** no; posting upstream needs the maintainer's approval.
- **Goes when:** the pinned theorems assume the routine's own length, or rind retires its HOL Light X25519.

## Emulators

### cross's i686 Android image cannot run its binaries natively

- **Breaks:** run natively in cross's `i686-linux-android` container, rind's test binaries die of `SIGSYS` before the first test: cross's seccomp profile for 32-bit Android names no architectures, so it admits only the host's x86_64 system calls.
- **Workaround:** cross writes its profile only where none is, so `sh/cross-i686-seccomp.sh`, which `build.yml`'s `android` job runs before the tests, writes `target/i686-linux-android/seccomp.json` first: cross's profile at the revision the job installs, with `SCMP_ARCH_X86_64`, `SCMP_ARCH_X86`, and `SCMP_ARCH_X32` named. `Cross.toml` then runs that target's binaries natively, as x86_64's. A local `cross test --target i686-linux-android` runs the script first.
- **Reported:** [cross-rs/cross#1826](https://github.com/cross-rs/cross/issues/1826).
- **Goes when:** cross's profile names the 32-bit architectures itself, so a native run passes without the script.

### LeakSanitizer deadlocks under Intel SDE

- **Breaks:** at exit, LeakSanitizer clones a thread that ptrace-stops the program's threads to scan them. Under SDE that tracer sometimes waits forever on a futex with the main thread stopped, so a replay that printed libFuzzer's `Done` never exits, and `fuzz.yml`'s SDE replays ran into their 60-minute timeout.
- **Reproduce:** replay any ASan fuzz target's corpus with `sde -dmr -- TARGET -runs=0 CORPUS` in `nix develop .#sde` a few dozen times; about one run in eight hangs, its main thread in `ptrace_stop` and traced by its own clone.
- **Workaround:** `sh/fuzz-replay.sh` sets `ASAN_OPTIONS=detect_leaks=0` for the `x86_64-sde` tiers; the native x86_64 fuzzing and replay still check leaks. Diagnosed in [kixel-ai/rind#743](https://github.com/kixel-ai/rind/pull/743).
- **Reported:** no (Intel SDE has no public tracker; LLVM documents that LeakSanitizer does not work under ptrace).
- **Goes when:** an SDE release runs LeakSanitizer's stop-the-world without hanging. SDE 10.13.1 still hangs: replaying the `aead` corpus on an Intel host hung 6 of 144 runs (9.53.0: 1 of 48), and none of 96 with `detect_leaks=0`.

## Dependencies

### aws-lc-sys targets the SDK's iOS version

- **Breaks:** aws-lc-sys builds its C with cc-rs, which targets the iOS SDK's own deployment target unless told otherwise, and that code then needs symbols missing at rustc's default iOS version, so the device tests fail to link.
- **Workaround:** `build.yml`'s iOS job exports `rustc --print deployment-target` before building.
- **Reported:** [rust-lang/rust#136113](https://github.com/rust-lang/rust/issues/136113), on rustc's and cc-rs's differing default deployment targets.
- **Goes when:** cc-rs, or aws-lc-sys, builds for the deployment target rustc uses.

### bindgen 0.73.2 can pair syn 3 with prettyplease 0.2

- **Breaks:** bindgen 0.73.2, a build dependency of boring-sys in `rind-bench-boring`, accepts `syn >=2,<4` and `prettyplease >=0.2.7,<0.4` independently. Cargo can resolve bindgen 0.73.2 against `syn 3.*` while `prettyplease` stays on `0.2.*` (built on `syn 2`), failing `bindgen` with `E0277` when it passes a `syn 3` `File` to `prettyplease 0.2`.
- **Reproduce:** resolve `bindgen 0.73.2` against `syn 3.0.10` in `Cargo.lock` and run `cargo check -p rind-bench-boring --benches --locked`.
- **Workaround:** `admin/audit` rejects `bindgen 0.73.2` paired with `syn 3.*` in `Cargo.lock` during the `pr`-tier `audit` check.
- **Reported:** [rust-lang/rust-bindgen#3448](https://github.com/rust-lang/rust-bindgen/issues/3448).
- **Goes when:** bindgen ties `prettyplease`'s major version to `syn`'s ([rust-lang/rust-bindgen#3448](https://github.com/rust-lang/rust-bindgen/issues/3448)) and `Cargo.lock` upgrades to that release; then delete `bindgen_syn_errors` from `admin/audit` and `admin/audit-test`.

### boring-sys emits link search paths its build does not create

- **Breaks:** `emit_link_directives` in boring-sys 5.6.1's `build/main.rs` prints `cargo:rustc-link-search=native` for `out/build/lib`, `out/build/crypto`, `out/build/ssl` and `out/build` without checking that each exists (the `.exists()` filter applies only after joining an MSVC subdirectory, and `msvc_lib_subdir` returns `None` off MSVC, so on macOS every path is emitted as is). Its CMake build leaves `libcrypto.a` and `libssl.a` directly in `out/build`. Of the four directories, `out/build` exists, `out/build/ssl` exists (CMake's own `ssl/test` subtree, holding no archive), and `out/build/lib` and `out/build/crypto` do not exist. Checked in the build output of the pinned Rust 1.98.1 macOS build, whose build script printed `cargo:rustc-link-search=native` for those four directories, then `cargo:rustc-link-lib=c++`, `cargo:rustc-link-lib=static=crypto` and `cargo:rustc-link-lib=static=ssl`. Apple's `ld` warns `directory not found for option '-L...'` on the two missing ones, and on Rust 1.98.1 the `linker_messages` lint is on by default, so `CARGO_BUILD_WARNINGS=deny` fails the build of every `rind-bench-boring` bench. GNU `ld` ignores a missing `-L` directory, so Linux does not hit it. boring-sys emits no `cargo:root` metadata, so a bench `build.rs` cannot create the directories, and a build-side fix needs a fork of boring-sys.
- **Reproduce:** on macOS with Rust 1.98.1, remove the `[lints.rust]` table from `rind-bench-boring/Cargo.toml`, then run `CARGO_BUILD_WARNINGS=deny cargo build -p rind-bench-boring --bench sha1 --locked --profile test-fast`. It fails with `warning: linker stderr: ld: directory not found for option` and ``error: warnings are denied by `build.warnings` configuration``. Restore the table afterwards.
- **Workaround:** `rind-bench-boring/Cargo.toml` sets `[lints.rust] linker_messages = "allow"`, which covers every bench target of that unpublished package, on macOS and elsewhere. No published crate or other workspace member sets it, and `CARGO_BUILD_WARNINGS=deny` stays on.
- **Reported:** no. Posting to [cloudflare/boring](https://github.com/cloudflare/boring) needs the maintainer's approval.
- **Goes when:** boring-sys stops emitting search paths its build does not create; then the `[lints.rust]` table goes from `rind-bench-boring/Cargo.toml`.

### dimpl checks CertificateVerify curves only behind `_crypto-common`

- **Breaks:** dimpl 0.9 runs its DTLS 1.3 RFC 8446 §4.4.3 check that a `CertificateVerify` scheme's curve matches the peer's certificate only behind its internal `_crypto-common` feature; a custom `CryptoProvider` cannot enforce it otherwise.
- **Workaround:** `rind-dimpl/Cargo.toml` enables `dimpl`'s `_crypto-common` feature ([kixel-ai/rind#16](https://github.com/kixel-ai/rind/pull/16)).
- **Reported:** [algesten/dimpl#208](https://github.com/algesten/dimpl/issues/208); upstream fix [algesten/dimpl#209](https://github.com/algesten/dimpl/pull/209) adds required `SignatureVerifier::cert_named_group`.
- **Goes when:** dimpl merges [#209](https://github.com/algesten/dimpl/pull/209) and ships a release carrying `cert_named_group`; then `rind-dimpl` implements it (sharing `Verifier::verify_signature`'s curve parse in `rind-dimpl/src/sign.rs`), drops `_crypto-common` from `rind-dimpl/Cargo.toml`, and keeps the mismatched-scheme test.

### fiat-crypto's Rust selects with no value barrier

- **Breaks:** fiat-crypto's printed Rust computes each `cmovznz` mask in the open, and its C printer's `--use-value-barrier` has no Rust counterpart, so LLVM turns the select into a branch on the secret flag where the target has no conditional move: riscv64 without Zicond, s390x before z196, and PowerPC without `isel`. Every NIST curve field operation, and every P-256 and P-384 scalar one, reaches one. Its `subborrowx` borrows are open too, and once a field addition is inlined into its caller, LLVM rebuilds its conditional subtraction of the modulus, with the addition's carry out, as a comparison and branches on it on s390x. As rind's own code, its unwrapped `+`, `-`, and `*` would also branch on secret carries in debug builds.
- **Reproduce:** `admin/ctgrind unit --target "$RIND_QEMU_TARGET" --release -- agreement::tests::agrees` in `nix develop github:kixel-ai/rind/0016e4967#ctgrind-riscv64`, with the `fiat-crypto` 0.3.0 crate in place of `low/generic/fiat/`.
- **Workaround:** `admin/import-fiat` vendors fiat-crypto's `fiat-rust/src` into `rind/src/low/generic/fiat/`, with each mask and each `subborrowx` borrow behind `low::ct::opaque`, and the arithmetic wrapping; `admin/import-fiat --check` undoes the edits to upstream's files.
- **Reported:** no.
- **Goes when:** fiat-crypto's Rust printer emits a value barrier and wrapping arithmetic, and a release carries them.

### HACL\*'s Poly1305 finish selects with no value barrier

- **Breaks:** libcrux-poly1305's `poly1305_finish` reduces the tag with krmllib's `eq_mask` and `gte_mask`, which LLVM reads as comparisons and turns into branches on the tag on s390x and 32-bit PowerPC.
- **Reproduce:** `admin/ctgrind unit --target "$RIND_QEMU_TARGET" --release -- poly1305` in `nix develop github:kixel-ai/rind/0016e4967#ctgrind-s390x`, with `poly1305_finish` in `low/portable/mac_poly1305.rs` calling libcrux-hacl-rs's `fstar::uint64::eq_mask` and `gte_mask` again.
- **Workaround:** `poly1305_finish` in `rind/src/low/portable/mac_poly1305.rs`, rind's copy of libcrux-poly1305 0.0.8's, takes its masks from copies of those two helpers at the end of that file, with their values hidden behind `low::ct::opaque`.
- **Reported:** no.
- **Goes when:** libcrux-poly1305 or libcrux-hacl-rs hides the masks behind a value barrier, and a release carries it. libcrux-hacl-rs 0.0.7 marks both helpers `#[inline(never)]` for this reason, which rests on LLVM's inlining and interprocedural choices rather than hiding the values.

### nixpkgs' Lean cannot read Mathlib's cache

- **Breaks:** nixpkgs' Lean 4.35.0 ships `leantar` 0.1.19, which rejects Mathlib v4.35.0's `.ltar` files with `bad .ltar file`. The new module output descriptors, including `.ir` and `.ir.sig`, need `leantar` 0.1.20, which Lean's own 4.35.0 release bundles. [Decoder change](https://github.com/digama0/leangz/commit/74acae909734f0ba8f27fd0a21c91fe2bbcea857).
- **Reproduce:** Start with a fresh checkout with `proofs/lean-toolchain` at 4.35.0 and set `MATHLIB_CACHE_DIR` to an empty directory. In the `prove` shell, put nixpkgs `9996594bd38077de6a018ec17453ba3d99182787`'s `lean4` ahead of `elan` on `PATH` and run `lake exe cache get` from `proofs/`. On x86_64 Linux and aarch64 macOS, 0.1.19 rejects Mathlib v4.35.0's `70ad837910f65418.ltar` (`Mathlib.Algebra.Polynomial.Monomial`) and 0.1.20 unpacks it.
- **Workaround:** `flake.nix`'s `prove` and `vg` shells take `elan`, which fetches the toolchain `proofs/lean-toolchain` names.
- **Reported:** no; nixpkgs' contributing policy bans LLM-written issues.
- **Goes when:** on Linux and macOS, with nixpkgs' Lean matching `proofs/lean-toolchain`, `lake exe cache get` downloads and unpacks Mathlib's cache in a fresh checkout with an empty `MATHLIB_CACHE_DIR`. Then `lake build Mathlib` reuses those outputs.

### Loom hides its threads' stacks from AddressSanitizer

- **Breaks:** loom 0.7.3 runs each model thread on a stack of generator 0.8.17's, which switches stacks without `__sanitizer_start_switch_fiber`. AddressSanitizer then cannot clear a stack's redzones when a panic unwinds it, as generator does to end a thread, and reports libgcc's next write there as a `stack-buffer-underflow` or `stack-use-after-scope`. Whether a write lands on a stale redzone depends on the frames' layout: nightly 2026-12-24 fails every `rind-loom` test on aarch64 and none on x86_64.
- **Reproduce:** `RUSTFLAGS=-Zsanitizer=address cargo +nightly nextest run --release --target aarch64-unknown-linux-gnu -p rind-loom` warns `ASan is ignoring requested __asan_handle_no_return`, then fails. With generator patched to announce each switch, the same build passes without the warning.
- **Workaround:** `sanitizers.yml` builds `rind-loom` alone with `-Cllvm-args=-asan-stack=0`, which still reports a heap overflow or a use after free on those stacks.
- **Reported:** [tokio-rs/loom#174](https://github.com/tokio-rs/loom/issues/174); none found for generator.
- **Goes when:** generator announces its switches to AddressSanitizer.

## CI tools

### release-plz does not report the uploaded crate digest

- **Breaks:** `release-plz release --output json` reports versions and tags, including git-only releases, with no archive digest or results from a failed partial release.
- **Workaround:** `sh/cargo-publish.sh`, installed as release-plz's `CARGO` and first on its `PATH`, hashes the public `cargo package` artifact, then checks both the crates.io index and canonical archive against that digest after publishing. `sh/release.sh` then checks each crates.io package the JSON report names against those staged archives, and leaves a missing-attestation marker for one without, for a missing or unparseable report, or for a failed run, whose report never comes.
- **Reported:** no; a feature request, which rind does not file (AGENTS.md).
- **Goes when:** release-plz exposes the accepted archive and its digest at each successful publish.

### Dependabot's Cargo lockfile updates skip its cooldown

- **Breaks:** Dependabot pins the crate it bumps to a release older than its cooldown, but not the crates that release newly needs, which `cargo update` resolves to their newest compatible releases, however young. It does not pin a crate declared in `[workspace.dependencies]` either, so any crates.io dependency declared there (such as `ruzstd`) would take its newest release too.
- **Workaround:** REVIEW.md has a Dependabot PR's reviewer run `sh/cooldown.sh`, which lists each release its `Cargo.lock` gains that is younger than the cooldown.
- **Reported:** [dependabot/dependabot-core#16428](https://github.com/dependabot/dependabot-core/issues/16428), for `[workspace.dependencies]`; no, for the crates a release newly needs.
- **Goes when:** Dependabot holds its whole lockfile update to the cooldown.

## CI runner images

### Some GitHub arm64 runners lack AArch32

- **Breaks:** most `ubuntu-24.04-arm` machines execute 32-bit ARM code, but a few have a CPU without AArch32, which GitHub does not document. There an armhf binary fails with `ENOEXEC`, as on image 20261122.193. Other projects have hit the same machines: [viamrobotics/rdk#6575](https://github.com/viamrobotics/rdk/pull/6575) and [sdr-enthusiasts/common-github-workflows#216](https://github.com/sdr-enthusiasts/common-github-workflows/pull/216).
- **Reproduce:** on such a runner, `setarch linux32 true` fails with `Invalid argument`; it succeeds on the rest.
- **Workaround:** `ctgrind.yml`'s `armv6` job makes that check first and fails, since armhf valgrind under qemu-arm faults (see "Valgrind faults in nixpkgs' armhf dynamic loader"); a re-run draws another machine.
- **Reported:** no; GitHub documents no AArch32 support on its arm64 runners either way.
- **Goes when:** every machine behind GitHub's arm64 labels runs AArch32, or a label guarantees it. If such machines become common instead, that job needs a runner that does.

### Ubuntu's AppArmor denies Intel SDE's sandbox

- **Breaks:** the flake's `sde` runs Intel's unmodified binaries in a bubblewrap sandbox, which needs the unprivileged user namespaces Ubuntu's AppArmor denies a program it has no profile for.
- **Workaround:** hosted jobs that run `sde` (`ctgrind.yml`, `fuzz.yml`, `prove.yml`, `x86-cpu.yml`) and `build.yml`'s native Android job first set `kernel.apparmor_restrict_unprivileged_userns=0`, through `.github/actions/userns`. On self-hosted runners, that action probes `nix develop .#sde --command sde -version` without `sudo` and fails with the runner name, the probe output, the sysctl value, and the host fix if the sandbox is denied.
- **Reported:** no; Ubuntu restricts unprivileged user namespaces on purpose.
- **Goes when:** the runner image allows the Nix store's and Ubuntu's bubblewrap a user namespace.
