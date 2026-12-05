# Upstream workarounds

Every upstream rind forks, and every place it works around a bug or gap in a tool or dependency it doesn't own.
Each entry says what breaks, how to see it, the workaround and where it lives, whether it is reported upstream, and what lets the workaround go.
Each workaround's comment names its entry by heading, as [CONTRIBUTING.md](CONTRIBUTING.md#upstream) asks.

rind's own bugs, deliberate choices, and plain version pins are not listed.
"Reported" names an upstream issue rind filed or found; "no" means none is linked yet.

## Forks

Each upstream rind changes, with where its fork is vendored and where the list of rind's changes to it lives, as [CONTRIBUTING.md](CONTRIBUTING.md#upstream) asks.

### s2n-bignum

- **Breaks:** s2n-bignum's HOL Light x86_64 model cannot decode some instructions of aws-lc's ChaCha20-Poly1305 and ChaCha20 routines, or the SHA extensions rind's SHA-256 blocks run, its SHA-256 and SHA-512 specs are in pull requests not yet merged, and it has no AArch32 model, so those routines and armv7's assembly cannot be proven on it.
- **Fork:** `thirdparty/s2n-bignum`, upstream's whole tree at the base its `RIND.md` names (maintainer, 2026-11-13, on [kixel-ai/rind#701](https://github.com/kixel-ai/rind/pull/701)).
- **Changes:** listed in [its `RIND.md`](/thirdparty/s2n-bignum/RIND.md), which `admin/regenerate` checks lists every file that differs from upstream's: the model additions of [awslabs/s2n-bignum#450](https://github.com/awslabs/s2n-bignum/pull/450), the SHA extensions among them, rind's own additions, both cosimulated against the CPU, rind's AArch32 model in `aarch32/`, cosimulated against qemu-arm, rind's ChaCha20-Poly1305 spec, and the specs of [awslabs/s2n-bignum#415](https://github.com/awslabs/s2n-bignum/pull/415) and [#420](https://github.com/awslabs/s2n-bignum/pull/420).
- **Offered:** no. #415, #420, and #450 are upstream's own open pull requests; rind's own changes need the maintainer's approval to post ([kixel-ai/rind#448](https://github.com/kixel-ai/rind/pull/448)), which [upstream-reports](/quest/m2/upstream-reports.md) asks for.
- **Goes when:** s2n-bignum merges each change and the fork's base moves past it.

### blind-rsa-signatures

- **Breaks:** blind-rsa-signatures 0.19.0, the latest release, serializes through `to_bytes_be_padded`, which returns a `BoxedUint`'s whole limbs when they are longer than the length it asks for. For a modulus whose size is not a multiple of 64 bits, such as 2056 bits, a blinded message comes out 264 bytes for a 257-byte modulus, and its own `blind_sign` refuses it with `UnsupportedParameters`; RFC 9474 and rind refuse such values too. The `blind_rsa` fuzz target checks rind against it with a 2056-bit key. Reproduce with `SecretKey::<Sha384, PSS, Randomized>::from_der` on `rind/src/high/rsa/rsa2056.pkcs8.der`, then `blind` and `blind_sign`.
- **Fork:** `thirdparty/blind-rsa-signatures`, upstream's whole tree at the base its `RIND.md` names, which rind, rind-bench, and fuzz take by path. A `[patch.crates-io]` would break pyrind's sdist: maturin keeps the patch but packs only the path dependencies the build reaches.
- **Changes:** listed in [its `RIND.md`](/thirdparty/blind-rsa-signatures/RIND.md).
- **Offered:** no; offering it needs the maintainer's approval, which [upstream-reports](/quest/m2/upstream-reports.md) asks for.
- **Goes when:** a blind-rsa-signatures release pads to the modulus length.

### elliptic-curve

- **Breaks:** Beneficial AI Foundation's elliptic-curve, which the curve25519-dalek specs in `proofs/curve25519-dalek` import whole, fails to build on Mathlib v4.36, which Aeneas pins: Mathlib made `Polynomial` an `AddMonoidAlgebra`, so `Weierstrass/Generic.lean`'s and `Weierstrass/Iso.lean`'s bare `coeff` under `open Polynomial` is an unknown identifier. Its newest revision (2026-12-01) still builds on v4.35.
- **Fork:** `proofs/elliptic-curve`, upstream's whole tree at the base its `RIND.md` names, which `proofs/lakefile.toml` takes by path. Found in [kixel-ai/rind#1298](https://github.com/kixel-ai/rind/pull/1298).
- **Changes:** listed in [its `RIND.md`](/proofs/elliptic-curve/RIND.md).
- **Offered:** no; offering it needs the maintainer's approval, which [upstream-reports](/quest/m2/upstream-reports.md) asks for.
- **Goes when:** upstream builds on the Mathlib Aeneas pins.

## Compilers and linkers

### Clippy flags const thread-local initializers

- **Breaks:** Espressif Rust 1.98.1.0's `missing_const_for_thread_local` flags `DIT_GUARDS` in `rind/src/low/cpu.rs` and `HELD` in `rind/src/low/entry.rs` on `xtensa-esp32s3-espidf`, although both initializers are already `const` blocks.
- **Reproduce:** with that version installed as `esp`, run `cargo +esp clippy -Zbuild-std=std,panic_abort -p rind --lib --locked --target xtensa-esp32s3-espidf -- --deny warnings`.
- **Workaround:** `sh/bare-metal.sh` compiles the ESP-IDF library with `cargo check` in debug and release. Its bare-metal targets still run Clippy.
- **Reported:** [rust-lang/rust-clippy#17566](https://github.com/rust-lang/rust-clippy/issues/17566), the same false positive on targets without native thread-local support.
- **Goes when:** the pinned Espressif toolchain's Clippy accepts those const initializers, so the ESP-IDF row can run Clippy too.

### rust-lld cannot link ELFv1

- **Breaks:** Rust links `powerpc64-unknown-linux-gnu` with its bundled rust-lld, which supports only ELFv2, so every link fails with `ABI version 1 is not supported` on glibc's `Scrt1.o`.
- **Reproduce:** `cargo build --target powerpc64-unknown-linux-gnu` of any binary with Rust 1.98 in `nix develop .#powerpc64`, without the flag below.
- **Workaround:** the `powerpc64` shell in `flake.nix` passes `-C link-arg=-fuse-ld=bfd`, which gcc obeys over rustc's own `-fuse-ld`, so GNU ld links. Found in [kixel-ai/rind#554](https://github.com/kixel-ai/rind/pull/554).
- **Reported:** no (rust-lang/rust, for the target's default linker).
- **Goes when:** Rust's powerpc64 target links with the system linker by default, or lld supports ELFv1.

### lld links BSS-PLT objects into a crashing ppc32 binary

- **Breaks:** nixpkgs' `pkgsCross.ppc32` gcc is built without `--enable-secureplt`, so its objects, its `crtbeginS.o` included, use the BSS PLT. lld supports only the Secure PLT, yet links those objects without error into a binary that crashes. GNU ld detects them and copes.
- **Reproduce:** `int main(void) { return 0; }` built with that gcc and `-fuse-ld=lld` crashes at exit under qemu-ppc, and runs with GNU ld.
- **Workaround:** the `powerpc` shell in `flake.nix` passes `-C link-arg=-fuse-ld=bfd`, as for powerpc64. Diagnosed in [kixel-ai/rind#580](https://github.com/kixel-ai/rind/pull/580).
- **Reported:** no (llvm/llvm-project, for lld to refuse BSS-PLT objects; NixOS/nixpkgs, for a Secure PLT gcc).
- **Goes when:** lld refuses or handles BSS-PLT objects and nixpkgs' ppc32 gcc emits the Secure PLT, or Rust links powerpc with the system linker.

### Build scripts cannot see ARM's `v7` target feature

- **Breaks:** stable Rust leaves the unstable `v7` feature out of `CARGO_CFG_TARGET_FEATURE`, so a build script cannot tell an ARMv7 target from an earlier one by feature.
- **Reproduce:** `rustc --print cfg --target armv7-unknown-linux-gnueabihf` on stable names no `v7`, which is what a build script sees.
- **Workaround:** `rind/build.rs` reads the version from the target triple.
- **Reported:** [rust-lang/rust#150246](https://github.com/rust-lang/rust/issues/150246), the tracking issue for the unstable ARM target features, `v7` among them.
- **Goes when:** the `v7` target feature is stable.

### Build scripts cannot see Zmmul or ARMv4T and ARMv5TE

- **Breaks:** Rust 1.98.1 does not put `zmmul` in `cfg(target_feature)`. It is not a Rust target feature: `-C target-feature=+zmmul` warns and still passes the name to LLVM, and `--print cfg` does not list it. `v5te` is unstable, so stable `--print cfg` omits it for `armv5te-unknown-linux-gnueabi` and for `-C target-feature=+v5te`. `v4t` is not a target feature; an `armv4t` target's cfg lists `soft-float` and not `v4t`. A build script that reads only `CARGO_CFG_TARGET_FEATURE` treats Zmmul as no multiplier and a custom ARMv5TE target as a later core.
- **Reproduce:** `rustc +1.98.1 --print cfg --target riscv32i-unknown-none-elf -C target-feature=+zmmul` warns and lists no `zmmul`. `rustc +1.98.1 --print cfg --target armv5te-unknown-linux-gnueabi` lists no `v5te`. With `RUSTC_BOOTSTRAP=1`, `rustc +1.98.1 -Z unstable-options --print cfg --target` a JSON whose `features` is `+v5te` and whose `llvm-target` is `arm-none-eabi` lists `target_feature="v5te"`. The same for an `armv4t-none-eabi` `llvm-target` lists no `v4t`.
- **Workaround:** `rind/build.rs` reads the triple. For the names stable cfg hides, it also reads `-C target-feature` from `CARGO_ENCODED_RUSTFLAGS` and a custom target JSON's `features` and `llvm-target`. Builtin `armv4t`, `armv5te`, and `arm-linux-androideabi` still come from the triple. Rust's unversioned `arm-unknown-linux-*` triples stay ARMv6.
- **Reported:** no.
- **Goes when:** `zmmul` and `v5te` are stable `target_feature` cfgs, and a custom target's architecture is visible the same way. `v4t` needs a cfg or the `llvm-target` string keeps naming it.

### Rust 1.90's assembler cannot read verified-garbage's `.base64`

- **Breaks:** pyca/verified-garbage prints its x86_64 machine code as `.base64` directives, which LLVM's assembler reads only from LLVM 22 (Rust 1.95); Rust 1.94 (LLVM 21.1) and rind's 1.90 MSRV stop at the first one.
- **Reproduce:** a `naked_asm!` holding `.base64 "uAEAAADD"` builds on Rust 1.95 and fails at the directive on 1.94, as `nix shell --inputs-from . 'rust-overlay#rust_1_94_0'` runs it.
- **Workaround:** `admin/import-vg` writes each `.base64` line as `.byte` lines of the same bytes, so rind's copy assembles to verified-garbage's machine code. Found in [kixel-ai/rind#811](https://github.com/kixel-ai/rind/pull/811).
- **Reported:** no; verified-garbage requires Rust 1.95, so this is rind's MSRV, not its bug.
- **Goes when:** rind's MSRV reaches Rust 1.95.

### No AddressSanitizer runtime for 32-bit ARM Linux

- **Breaks:** rustc accepts `-Zsanitizer=address` for `armv7-unknown-linux-gnueabihf` since [rust-lang/rust#155571](https://github.com/rust-lang/rust/pull/155571), but no `rust-std` for the target ships the ASan runtime, since bootstrap's `supported_sanitizers` lists none for it, so the link fails on the missing `librustc-nightly_rt.asan.a`.
- **Reproduce:** `tar tJf rust-std-nightly-armv7-unknown-linux-gnueabihf.tar.xz | grep _rt.asan` finds nothing; the aarch64 tarball lists `librustc-nightly_rt.asan.a`.
- **Workaround:** `fuzz.yml`'s armv7 build row passes `sanitizer: none`.
- **Reported:** no.
- **Goes when:** the target's `rust-std` ships `librustc-nightly_rt.asan.a`.

### Cargo runs $CARGO_HOME/bin's subcommands before PATH's

- **Breaks:** Cargo looks up an external subcommand such as `cargo-fmt` or `cargo-clippy` in `$CARGO_HOME/bin` before `PATH`, unless that directory is itself on `PATH`. On a host with rustup there, `cargo fmt` and `cargo clippy` inside a dev shell run rustup's default toolchain, not the flake's, while `command -v cargo-fmt` names the flake's. A newer rustfmt then reformats files CI accepts, and a toolchain without a cross target's standard library fails clippy with `can't find crate for core`.
- **Reproduce:** `nix develop --command cargo fmt --version` on a host whose `$CARGO_HOME/bin/cargo-fmt` is a rustup shim and whose `$CARGO_HOME/bin` is not on `PATH` reports rustup's rustfmt. GitHub's ubuntu-24.04 image puts `$HOME/.cargo/bin` on `PATH`, so CI does not hit this.
- **Workaround:** every dev shell's hook appends `$CARGO_HOME/bin` to `PATH` when it is missing, which turns off Cargo's lookup there first and leaves the flake's tools ahead of it.
- **Reported:** [rust-lang/cargo#11020](https://github.com/rust-lang/cargo/issues/11020), closed by [#11023](https://github.com/rust-lang/cargo/pull/11023), which skips `$CARGO_HOME/bin` when it is on `PATH`, the mechanism this workaround uses; [#6507](https://github.com/rust-lang/cargo/issues/6507), to search it last, was closed as not planned.
- **Goes when:** Cargo prefers `PATH`'s subcommands, which it declined in #6507.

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
- **Workaround:** `rind/src/low/mcdt.rs` ignores those two tests in `__ctgrind` builds; plain `cargo test` and x86-cpu.yml's SDE rows still run them.
- **Reported:** no.
- **Goes when:** valgrind keeps MXCSR's other bits.

### Valgrind cannot run x86_64's newest extensions

- **Breaks:** valgrind (through 3.28) decodes no AVX-512, SHA, or 256-bit VAES or VPCLMULQDQ instruction and hides them from `cpuid`, so ctgrind never reaches the code that uses them.
- **Reproduce:** on a Zen 5 (Ryzen 7 255) with valgrind 3.26.0, `cpuid` leaf 7 reports AVX-512F, DQ, IFMA, BW, VL, VBMI, and VBMI2, VAES, VPCLMULQDQ, and SHA natively and none of them under valgrind, and `xgetbv` drops XCR0's AVX-512 state bits (`0x2e7` natively, `0x7` under valgrind). `low::x86_64::cpu::tests::detects_the_expected_cpu` passes with `RIND_TEST_X86_AVX512_AES_GCM`, `RIND_TEST_X86_AVX512_ML_KEM`, `RIND_TEST_X86_AVX512_RSA`, `RIND_TEST_X86_VAES_AES_GCM`, and `RIND_TEST_X86_SHA` set to 1 natively and to 0 under valgrind, so ctgrind on an AVX-512 host checks the AVX2 paths, as on one without AVX-512.
- **Workaround:** `admin/ct-sde` compares Intel SDE traces of those paths for two secrets, through the `ct_sde` tests (`rind/src/low/x86_64/ct_sde.rs`), in `ctgrind.yml`'s `x86_64-sde` job, all but Graviola's AVX-512 ML-KEM sampler, which reads only the public matrix, and verified-garbage's ML-KEM-768, whose leakage is its proven contract and whose Rust `admin/ct-binsec` checks with its routines stubbed. Unlike ctgrind it sees only addresses, not variable-time instructions.
- **Reported:** [KDE bug 383010](https://bugs.kde.org/show_bug.cgi?id=383010) (AVX-512), [KDE bug 398545](https://bugs.kde.org/show_bug.cgi?id=398545) (SHA), and [KDE bug 499561](https://bugs.kde.org/show_bug.cgi?id=499561) (256-bit `vaesenc`); none found for VPCLMULQDQ.
- **Goes when:** valgrind decodes them and reports them in `cpuid`, and ctgrind runs on a host that has them; `admin/ct-sde` then duplicates ctgrind.

### Valgrind hides the ARM crypto extension and SHA3

- **Breaks:** valgrind passes `AT_HWCAP2` only to ppc64 programs (3.22 through 3.28), so the armv7 build never sees its ARMv8 crypto extension; on aarch64 it hides SHA3, which rind's SHA-512 instructions path also requires, and DIT, passing the SHA-512 bit alone. ctgrind never reaches the code that uses them, and so checks aarch64 with DIT clear.
- **Reproduce:** `getauxval(AT_HWCAP2)` is nonzero natively and zero under an armhf valgrind on an arm64 host.
- **Workaround:** `admin/ct-qemu` and `admin/ct-qemu-plugin.c` compare qemu traces of those paths for two secrets, through the `ct_qemu` tests (`rind/src/low/arm/ct_qemu.rs`), in `ctgrind.yml`'s `armv7-qemu` and `aarch64-qemu` jobs; `enables_dit_whenever_the_os_reports_it`, whose child process runs natively and finds the DIT valgrind hides, is ignored under ctgrind.
- **Reported:** the aarch64 SHA3 half is [KDE bug 529084](https://bugs.kde.org/show_bug.cgi?id=529084); valgrind decodes EOR3 since 3.28.0 but not RAX1, XAR, or BCAX. None found for `AT_HWCAP2` on 32-bit ARM or for DIT.
- **Goes when:** valgrind passes `AT_HWCAP2` on ARM and runs SHA3 on aarch64.

### Valgrind hides HWCAP_CPUID from aarch64 programs

- **Breaks:** valgrind on arm64 Linux limits a program's `AT_HWCAP` to the features it lists (`ARM64_SUPPORTED_HWCAP` in `coregrind/m_initimg/initimg-linux.c`: atomics, AES, PMULL, SHA1, SHA2, SHA512, CRC32, FP, ASIMD, ASIMDDP), which leaves out `HWCAP_CPUID`, though VEX can emulate the `MIDR_EL1` read it gates. rind reads `MIDR_EL1` only behind that bit, so under valgrind it sees no part and picks the wide `_alt` schedules even on a Cortex-A72, Cortex-A76, or Neoverse N1, whose native runs take the narrow ones. A pass that leaves the choice to detection checks only `_alt`, and `detects_the_expected_cpu` fails it if `RIND_TEST_ARM_WIDE_MUL=0` is set, as found on a Raspberry Pi 5 with valgrind 3.24.0.
- **Reproduce:** `getauxval(AT_HWCAP) & HWCAP_CPUID` is nonzero natively on aarch64 Linux 4.11 or later and zero under valgrind; the mask is in valgrind's source at 3.24.0 and on its master branch (3.29 in development). A C program that prints `AT_HWCAP` and, when bit 11 is set, `mrs x, midr_el1` shows it: on a Raspberry Pi 5 (Cortex-A76, `MIDR_EL1` `0x414fd0b1`) `AT_HWCAP` is `0x119fff` natively and `0x1001fb` under valgrind 3.24.0, and on a Jetson Orin (Cortex-A78AE, `0x410fd421`) `0xce119fff` and `0x1001fb`. Both lose bit 11, so the read is skipped.
- **Workaround:** `admin/ctgrind` runs aarch64 twice, forcing the wide schedules with `RIND_CPU_FORCE_wide_mul=1` and the narrow ones with `RIND_CPU_DISABLE_wide_mul=1`, each with the matching `RIND_TEST_ARM_WIDE_MUL`, and drops a caller's leftover value otherwise.
- **Reported:** no.
- **Goes when:** valgrind passes `HWCAP_CPUID`, since it already emulates the read.

### cpufeatures reports SHA3 from SHA-512 alone

- **Breaks:** on Linux, cpufeatures (through 0.3.1) reports the `sha3` target feature when `AT_HWCAP` has either `HWCAP_SHA3` or `HWCAP_SHA512`, where Rust's `sha3` needs both. Valgrind passes `HWCAP_SHA512` alone on aarch64, so RustCrypto's Keccak 0.2 runs its EOR3 kernel there, and valgrind stops the oracle's ML-KEM with SIGILL: `high::kem::tests::crosscheck` failed both aarch64 release ctgrind jobs ([run 44919091128](https://github.com/kixel-ai/rind/actions/runs/44919091128)).
- **Reproduce:** at main's 011392a6, on an arm64 Linux host, `admin/ctgrind unit --release -- high::kem::tests::crosscheck` without the workaround.
- **Workaround:** `admin/ctgrind` builds with `--cfg keccak_backend="soft"`, which only the oracle's Keccak reads.
- **Reported:** no; offering it needs the maintainer's approval, which [upstream-reports](/quest/m2/upstream-reports.md) asks for.
- **Goes when:** cpufeatures requires both bits for `sha3`.

### Memcheck blames a public flag on a secret carry

- **Breaks:** on armv7, memcheck flags a branch or predicated instruction that reads only the Z flag of a logical op on public values, such as a `tst` or `ands`, when that op keeps the carry of a secret `adds` before it and a superblock boundary falls between them, which code layout decides. It flags the `beq` at `sha512_block_data_order_nohw+460` in aws-lc's integer SHA-512 without NEON, which tests the public round-constant pointer. It flagged the portable P-384 scalar inverse's `step_by(4).rev()` loop, whose `ands r0, r0, #3` follows the inlined reduction of the secret, and whose `movweq` then poisons the loop counter and the table index. On x86_64, VEX builds `stc`'s flags from the previous op's, so s2n-bignum's `bignum_add_p521`, which begins `stc` then `adc`, returned an undefined sum of two defined inputs right after the generic backend's secret arithmetic in `low::generic::limb64::p521::tests::field_ops`.
- **Reproduce:** the `no-neon` armv7 ctgrind row with `--vex-guest-max-insns=1` flags the SHA-512 branch, along with every branch on a `tst` of a public value. At main's d0e8e97f1, `admin/ctgrind unit --target armv7-unknown-linux-gnueabihf --release -- high::ecdsa::tests::digest_signing_matches_message_signing` flags `fs_pow` at the default 50 instructions per superblock and at 30, and passes at 100. At 0470f9956 (kixel-ai/rind#817's first head), x86_64's `admin/ctgrind unit --release -- low::generic::limb64::p521::tests::field_ops` reports 2313 errors, and main passes it.
- **Workaround:** the `aws-lc-sha512-armv4-nohw-flags` suppression in `admin/ctgrind.supp`; the portable P-256 and P-384 scalar inverses count nibbles with a plain range, whose loop armv7 tests with `cmp`, which sets every flag. The generic backend's tests mark their reference results public before comparing.
- **Reported:** the armv7 half is [KDE bug 270709](https://bugs.kde.org/show_bug.cgi?id=270709); none found for x86_64's `stc`.
- **Goes when:** memcheck tracks the Z flag apart from the carry.

### Valgrind cannot unwind std's frame-pointer entries on armv7

- **Breaks:** valgrind unwinds armv7 code through its `.ARM.exidx` entries, and can rebuild the stack pointer from `r7`, Thumb's frame pointer, but not from `r11`, ARM's (`readexidx.c`, 3.22 through 3.28). Rust's prebuilt std keeps frame pointers, so its entries begin `vsp = r11`. A debug build calls std's shared `<[u8]>::starts_with` rather than inlining it, so a memcheck stack in it stops there, and a suppression that names the caller never matches: rind-dimpl's `pem_signing` reported rustls-pki-types' PEM boundary test, which `rustls-pki-types-pem-line-compare` covers.
- **Reproduce:** at main's d0e8e97f1, on an arm64 host, `cargo test -p rind-dimpl --test ctgrind --features rind/__ctgrind --target armv7-unknown-linux-gnueabihf -- pem_signing` under `admin/ctgrind --run` reports `bcmp` called by `<[u8]>::starts_with` with no frame above it.
- **Workaround:** `admin/ctgrind` passes `--unw-stack-scan-thresh=3`, which recovers `rustls_pki_types::pem::read` from the stack when an unwind stops within three frames. Scanned frames below the first can be stale return addresses.
- **Reported:** probably [KDE bug 489143](https://bugs.kde.org/show_bug.cgi?id=489143), whose Rust armv7 binaries draw the same EXIDX decode failure since std began keeping frame pointers.
- **Goes when:** valgrind's EXIDX reader takes `vsp = r11`.

### Memcheck flags OpenSSL's name map on aarch64

- **Breaks:** nixpkgs' OpenSSL 3.5.9 on aarch64 branches on the bytes past a NUL in its own uninitialised stack buffers while it sets up a library context: `OPENSSL_strlcpy` under `provider_conf_params_internal` when `OSSL_LIB_CTX_load_config` loads the config, and under `OBJ_obj2txt` when `get_legacy_*_names` fills the name map. Those bytes hash into the map's buckets, so `ossl_namemap_name2num` and `namemap_add_name` report on every later lookup. x86_64's build of the same OpenSSL reports nothing. None of it touches a key.
- **Reproduce:** at main's 561555b3f, on an arm64 host, `admin/ctgrind adapters --release` reports 2945 errors from 32 contexts in `rind-openssl`'s `ctgrind` test, all in `libcrypto.so.3`'s setup.
- **Workaround:** the `openssl-*` suppressions in `admin/ctgrind.supp`, each naming libcrypto's setup frames, never the provider's.
- **Reported:** no.
- **Goes when:** nixpkgs' OpenSSL no longer reads those bytes on aarch64, or memcheck tracks them apart.

### Valgrind on ARM does not fault guard pages

- **Breaks:** under valgrind on ARM, reading a `PROT_NONE` guard page does not fault, so `low::guard_pages`'s `planted_over_read_faults` fails.
- **Workaround:** `rind/src/low/mod.rs` leaves the `low::guard_pages` tests out of `__ctgrind` builds; plain `cargo test` still runs them. Added in [kixel-ai/rind#607](https://github.com/kixel-ai/rind/pull/607).
- **Reported:** no.
- **Goes when:** valgrind faults the read on ARM, if the bounds tests are ever wanted under ctgrind.

### BINSEC cannot decode much of what rind runs

- **Breaks:** BINSEC 0.11.3 stops at instructions it cannot decode: on x86_64, AES-NI, VAES, and every EVEX encoding; on aarch64, the crypto extension's AES, PMULL, and SHA instructions, SHA3's, every SVE encoding, such as SVE2's `xar`, and the `msr` that sets DIT; on armv7, the NEON table lookups and the crypto extension. It also cannot decode x86_64's `VSHA512` instructions, which rind does not run.
- **Workaround:** `admin/ct-binsec`'s `UNDECODED` denies those features, leaving their paths to `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-qemu`, and armv7 has no `binsec` row in `ctgrind.yml`.
- **Reported:** no.
- **Goes when:** a BINSEC release decodes each, feature by feature.

### BINSEC cannot decode instructions `admin/ct-binsec` stubs

- **Breaks:** BINSEC 0.11.3 stops with `uninterpreted` at these instructions rind's code or glibc runs: on x86_64, `stc` (`f9`), `clc` (`f8`), `movmskps` and VEX `vmovmskps`, `vinsertf128` (VEX.256 0F3A 18), `vpermpd` (VEX.256.W1 0F3A 01), from a register or memory, `vmovshdup` (VEX F3 0F 16), and at `opt-level = "z"` `vbroadcastf128` (VEX.256 0F38 1A), `vextractps` to memory (VEX.128 0F3A 17), and with fat LTO `vextractf128` to a register (VEX.256 0F3A 19), `stmxcsr` and `ldmxcsr` (0F AE /3 and /2, which Intel's MXCSR mitigation runs on a CPU that needs it), and the `syscall` in glibc's `mprotect`; on aarch64, `mrs xN, tpidr_el0` (glibc's `malloc`), `tbl` with one to four table registers (8B and 16B), `cnt` (8B and 16B), and `fcsel` (s2n-bignum's narrow X25519).
- **Reproduce:** `admin/ct-binsec` with `STUBS` emptied stops at the first one its harnesses reach, such as `stc` in `ct_binsec_ecdh_p521` on x86_64 or `tbl` in `ct_binsec_aes` on aarch64; with `CARGO_PROFILE_RELEASE_OPT_LEVEL=z`, `vpermpd` from memory in `ct_binsec_argon2` and `vbroadcastf128` in `ct_binsec_chacha20`.
- **Workaround:** `admin/ct-binsec`'s `STUBS` gives each its effect in BINSEC's script language, generated per encoding from objdump's disassembly of the test binary and glibc, since `replace opcode` matches exact bytes; `tbl`, a constant-time table lookup, becomes a shift of the whole table, which needs no branch, and `fcsel` becomes a flag mux into the scalar lane with the rest of the Q register zero; `stmxcsr` stores MXCSR's default, and `ldmxcsr` does nothing, since BINSEC models no floating-point state. Its script makes `mprotect` succeed without its system call.
- **Reported:** no.
- **Goes when:** a BINSEC release decodes them, or `replace opcode` matches an encoding by mask, so one stub covers every encoding of an instruction.

### BINSEC cannot decode glibc's string functions

- **Breaks:** glibc picks `memcpy` and friends for the CPU, and BINSEC 0.11.3 cannot decode the `xtest` in its TSX `_rtm` variants, the EVEX encodings of its AVX-512 ones, or aarch64's SVE `memcpy`.
- **Workaround:** `admin/ct-binsec`'s `LIBC` replaces whichever `memcpy`, `memmove`, `memset`, `memcmp`, and `bcmp` glibc picked with byte loops, as valgrind replaces them. Added in [kixel-ai/rind#604](https://github.com/kixel-ai/rind/pull/604).
- **Reported:** no.
- **Goes when:** BINSEC decodes them; the byte loops then only shorten the search.

### gdb dumps a guarded thread stack empty

- **Breaks:** glibc marks a thread stack's guard pages with `MADV_GUARD_INSTALL`, inside the stack's own mapping, so gdb fails to read the mapping and its core dump holds the stack empty.
- **Reproduce:** `generate-core-file` in a thread of any Rust test on a kernel and glibc that install guard regions; BINSEC then finds the stack unmapped.
- **Workaround:** `admin/ct-binsec` calls `madvise(MADV_GUARD_REMOVE)` on the stack's mapping before dumping.
- **Reported:** no.
- **Goes when:** gdb's core dumps skip or read through guard regions.

### BINSEC stalls on s2n-bignum's P-384 arithmetic of a hashed value

- **Breaks:** BINSEC 0.11.3 visits under 20,000 instructions in 480 s once s2n-bignum's x86_64 `bignum_tomont_p384` takes a field element hashed from a secret, as the VOPRF client's hash to the curve does, and likewise `bignum_modsub` on a scalar hashed from secret points. It sends the solver no query: the hash's term is too large to build on.
- **Reproduce:** `admin/ct-binsec --timeout 60 ct_binsec_voprf_client` on x86_64 with the harness's `cfg` removed.
- **Workaround:** the VOPRF server declassifies its proof's challenge, which the proof publishes anyway, before it computes `s`; `ct_binsec_voprf_client` runs only on the portable backend, whose hash to the curve is the same code over fiat-crypto's arithmetic.
- **Reported:** no.
- **Goes when:** BINSEC builds those terms without the stall; the client harness may then run on every backend.

### BINSEC stalls on some ML-KEM ciphertexts

- **Breaks:** `ct_binsec_mlkem*` decapsulates a ciphertext, and for about one in a hundred of them BINSEC 0.11.3 stops making progress inside `kpke_encrypt`'s re-encryption: it sends the solver no query and visits no more than a few hundred thousand instructions in 480 s, where the others finish in under ten seconds. `gdb` shows it inside `Term.sizeof`, building a term. A given ciphertext always stalls, so it is the input, not the runner, and swapping one half of a stalling ciphertext for another's makes it finish.
- **Reproduce:** run `admin/ct-binsec --timeout 60 ct_binsec_mlkem512` on the portable backend a few hundred times with a random `encaps()` message, as the check did before it pinned one.
- **Workaround:** the harness encapsulates a fixed message, so every run explores a ciphertext that finishes on every backend. Which ciphertexts stall moves with the compiled code: [kixel-ai/rind#870](https://github.com/kixel-ai/rind/pull/870)'s counted loops made the pinned `0x5a` message stall ML-KEM-768 on the portable backend, and `0x00` stall ML-KEM-1024, so the harness now pins `0x01`, which finishes every parameter set on x86_64 and portable in under ten seconds. A change that stalls the pinned message picks another, rather than raising the timeout.
- **Reported:** no.
- **Goes when:** BINSEC builds that term without the stall; the harness may then draw random messages again.

### BINSEC stalls on aws-lc's NEON GHASH

- **Breaks:** BINSEC 0.11.3 visits about 1,400 instructions in 480 s of `gcm_ghash_neon`, aws-lc's GHASH for aarch64 CPUs without PMULL, hashing one block under a secret key, and sends the solver no query, as in the entries above. We took no backtrace, so the cause is suspected: the routine's 24 8-bit `pmull` per block on secret operands, whose terms it may stall building. `gcm_init_neon` on a secret key finishes in 7 s. Seals and opens of 21 bytes under AES-128, -192, and -256 time out, as does a 16-byte AES-128 seal without AAD and `ghash` of one, two, and five secret blocks, so splitting the region does not help.
- **Reproduce:** run the `neon_ghash` harness of [kixel-ai/rind@c83ba96f0](https://github.com/kixel-ai/rind/blob/c83ba96f0/rind/src/test/binsec.rs) (`ct_binsec_ghash_1`) with `admin/ct-binsec --timeout 480` on aarch64 Linux.
- **Workaround:** `ct_binsec_aes_gcm` does not run on aarch64; `ct_binsec_ghash_init` checks the key setup, `ct_binsec_aes` the AES and CTR, and ctgrind and `admin/ct-qemu` the whole path.
- **Reported:** no.
- **Goes when:** BINSEC builds those terms without the stall, or a Lean leakage contract for the routine lets `admin/ct-binsec` stub it, as it does verified-garbage's.

## Proofs

### Aeneas cannot translate several kinds of Rust

- **Breaks:** Aeneas cannot translate function pointers, `&dyn` calls, `'static` and nested borrows, raw-pointer loads, atomics, and some standard-library impls, so the Rust that uses them stays untranslated.
- **Workaround:** `proofs/` models that Rust by hand, quote-checked against the source by `admin/prove`. [Its quest](/quest/m4/verified/aeneas-fn-pointers.md) lists each model, with the Aeneas issue that blocks it where one exists.
- **Reported:** per limitation, in that quest.
- **Goes when:** each limitation lifts, model by model.

### Aeneas cannot translate an auto trait's built-in impl

- **Breaks:** a trait with an auto trait (`Send`, `Sync`, `Unpin`, `UnwindSafe`, `RefUnwindSafe`) among its supertraits needs that auto trait's built-in impl wherever the translation instantiates it at a concrete type, and Aeneas stops there with ``Unhandled `BuiltinOrAuto` for trait``. ML-KEM's `Params`, `FixedArray`, and `Vector` require all five, so the translation cannot reach `MlKem768`'s `Params` impl or `[Poly; 3]`'s `Vector` impl.
- **Reproduce:** add `--start-from '{impl crate::mid::mlkem::Params for crate::mid::mlkem::MlKem768}::keygen'` to `admin/prove`'s x86_64 translation.
- **Workaround:** `admin/prove` starts ML-KEM's construction translation from `DecapKey::keygen_mitigated` on aarch64 and from the generic `DecapKey::decaps_mitigated`, `DecapKey::parse_mitigated`, `EncapKey::parse_mitigated`, and `EncapKey::encaps_mitigated` on both assembly targets. These methods take the `Params` instance as an argument.
- **Reported:** no.
- **Goes when:** Aeneas translates built-in auto-trait impls, as unit instances; the proofs may then start from the impls.

### Aeneas's Lean resolves a Rust item named `Array` to itself

- **Breaks:** Aeneas writes Lean's `Array` unqualified, so inside the namespace of a Rust item named `Array`, such as ML-KEM's trait was in `mid::mlkem`, every array type in that module's declarations names the trait instead, and Lean rejects them.
- **Reproduce:** rename `mid::mlkem::FixedArray` back to `Array` and run `admin/prove lean`: `Rind/X86_64/Types.lean` fails with `Application type mismatch` at `mid.mlkem.Vector`.
- **Workaround:** the trait is named `FixedArray`. It is private to rind, so the name costs no API.
- **Reported:** no.
- **Goes when:** Aeneas qualifies the names it emits, as `Aeneas.Std.Array`.

### Aeneas emits a duplicate `markerCopyInst` field

- **Breaks:** Aeneas names both of `ZeroablePrimitive`'s `Copy` clauses, which `NonZeroU32::get` brings in, `markerCopyInst`, and Lean refuses the duplicate field.
- **Reproduce:** `admin/prove lean`'s KDF translation without the rename fails in `Kdf/Types.lean`.
- **Workaround:** `admin/prove` renames the second to `markerCopyInst1` with `sed`.
- **Reported:** [AeneasVerif/aeneas#1051](https://github.com/AeneasVerif/aeneas/issues/1051), also reported as [#1245](https://github.com/AeneasVerif/aeneas/issues/1245); the open [#1142](https://github.com/AeneasVerif/aeneas/pull/1142) would fix both.
- **Goes when:** Aeneas names the clauses apart.

### Lean cannot compile P-384's comb as one literal

- **Breaks:** Lean cannot compile the Aeneas translation of P-384's precomputed comb when it is one array literal.
- **Workaround:** `admin/p384-precomp` emits each table as its own constant, which Aeneas translates to its own Lean definition.
- **Reported:** no.
- **Goes when:** Lean compiles the whole comb as one literal.

### dmtcp_command fails a checkpoint that succeeds

- **Breaks:** `dmtcp_command --kcheckpoint` sends a blocking checkpoint and then a checkpoint, which the coordinator refuses once the first has killed the computation, so DMTCP 4.1.1's command prints `Computation was checkpointed and killed.` and exits 2. It prints the same when the computation dies during the checkpoint, having written nothing.
- **Reproduce:** `dmtcp_launch --new-coordinator --port-file port sleep 100 &`, then `dmtcp_command --coord-port "$(<port)" --kcheckpoint; echo $?` prints 2 beside the checkpoint it wrote.
- **Workaround:** `admin/prove`'s `session_image` ignores the exit status and requires the checkpoint file once the computation has exited.
- **Reported:** no.
- **Goes when:** `dmtcp_command --kcheckpoint` exits 0 once it has checkpointed and killed the computation.

### Mathlib's cache unpacks a copy into each checkout

- **Breaks:** `lake exe cache get` decompresses all of Mathlib, about 6.7 GB, into each checkout's `proofs/.lake/packages`, and Lake unpacks Aeneas's release archive the same way, neither into Lake's artifact cache, so worktrees share none of it. Reservoir serves no Lake cache outputs for Mathlib's releases that `lake cache get` could fetch instead.
- **Reproduce:** `lake cache get --package=mathlib --repo=leanprover-community/mathlib4` in `proofs/` finds no outputs in 100 revisions.
- **Workaround:** `admin/prove` restores Mathlib and Aeneas from Lake's artifact cache with `lake build --no-build --no-cache` and falls back to Mathlib's cache and Aeneas's archive only when that misses, then puts both in Lake's cache for the next checkout.
- **Reported:** no.
- **Goes when:** Mathlib's cache and Lake's release archives unpack through Lake's artifact cache, or Reservoir serves Mathlib's outputs.

### Lean's `.olean` differs between builds of the same inputs

- **Breaks:** two builds of a module whose inputs Lake hashes the same can write `.olean` files that differ, and Lake hashes an importer's inputs over its imports' `.olean` files. So a host that built a module itself matches none of the importers another host's Lake outputs hold for it, and builds them again.
- **Reproduce:** build `proofs/` at one commit on two Linux hosts, each without the other's outputs: the same input hash's `outputs/rind/<hash>.json` in each Lake cache names the same `.ilean`, `.c`, and `.ir`, but another `.olean`.
- **Workaround:** `admin/prove`'s `lake_get` drops this host's mappings for a shared entry's inputs before unstaging it, and the checkout's build, so both take that entry's outputs over their own.
- **Reported:** no; [leanprover/lean4#16811](https://github.com/leanprover/lean4/issues/16811), `.olean` bytes that depend on the checkout's path, may be this, unconfirmed.
- **Goes when:** Lean writes the same `.olean` for the same inputs, or Lake hashes an importer over its imports' inputs.

## Emulators

### cross's i686 Android image cannot run its binaries natively

- **Breaks:** run natively in cross's `i686-linux-android` container, rind's test binaries die of `SIGSYS` before the first test.
- **Workaround:** `Cross.toml` leaves that target on cross's qemu runner, whose Atom N270 model serves the portable backend.
- **Reported:** no.
- **Goes when:** the image runs i686 binaries natively, as its x86_64 one does.

### Flutter's iOS simulator test run hangs when its log stream attaches late

- **Breaks:** `flutter test integration_test -d <simulator>` reads the app's Dart VM service URL from a `log stream` process it starts as it launches the app, and `log stream` drops what was logged before it attached, about two seconds after the launch. When the app logs the URL first, as it did in roughly one `dart-ios` run in four on stable 3.50.0, the tool waits for it forever: silent after `Xcode build done` until the job's timeout.
- **Reproduce:** run `flutter test integration_test -d <simulator> -v` on `rind-dart/integration` on a hosted `macos-latest` runner a few dozen times, with `xcrun simctl spawn <udid> log stream` running beside it. A hung run's verbose log ends at `Waiting for VM Service port to be available...`, and the simulator's log has the app's `The Dart VM service is listening on` line a fraction of a second before the `log` process's `Sending stream request to diagnosticd`; a passing run has them the other way round.
- **Workaround:** `build.yml`'s `dart-ios` job runs Flutter's beta channel, whose 3.51.0-0.1.pre has the fix. Diagnosed in [kixel-ai/rind#810](https://github.com/kixel-ai/rind/pull/810).
- **Reported:** [flutter/flutter#181771](https://github.com/flutter/flutter/issues/181771), fixed by [flutter/flutter#193142](https://github.com/flutter/flutter/pull/193142), which makes the tool wait for `log stream`'s first line before launching the app.
- **Goes when:** a stable Flutter release has that fix, and the job returns to `channel: stable`.

### Flutter's debug JIT crashes under the Android emulator's ARM translation

- **Breaks:** the x86_64 Android emulator runs armv7 apps through its ARM translation, in which Flutter's debug JIT crashes.
- **Workaround:** `rind-dart/integration/android-arm.sh` runs the armv7 integration test as a release build and reads its result from the test reporter's log, since release builds leave out `integration_test`'s plugin.
- **Reported:** no.
- **Goes when:** the debug JIT runs under the translation.

### LeakSanitizer deadlocks under Intel SDE

- **Breaks:** at exit, LeakSanitizer clones a thread that ptrace-stops the program's threads to scan them. Under SDE that tracer sometimes waits forever on a futex with the main thread stopped, so a replay that printed libFuzzer's `Done` never exits, and `fuzz.yml`'s SDE replays ran into their 60-minute timeout.
- **Reproduce:** replay any ASan fuzz target's corpus with `sde -dmr -- TARGET -runs=0 CORPUS` in `nix develop .#sde` a few dozen times; about one run in eight hangs, its main thread in `ptrace_stop` and traced by its own clone.
- **Workaround:** `sh/fuzz-replay.sh` sets `ASAN_OPTIONS=detect_leaks=0` for the `x86_64-sde` tiers; the native x86_64 fuzzing and replay still check leaks. Diagnosed in [kixel-ai/rind#743](https://github.com/kixel-ai/rind/pull/743).
- **Reported:** no (Intel SDE has no public tracker; LLVM documents that LeakSanitizer does not work under ptrace).
- **Goes when:** an SDE release runs LeakSanitizer's stop-the-world without hanging.

### Intel SDE aborts Go's `acvptool`

- **Breaks:** with `x86-cpu.yml`'s Diamond Rapids job running the offline ACVP test under `sde -dmr --` as its cargo runner, SDE followed the test into `acvptool`, a Go binary, and Pin's instrumentation of it aborted it with SIGABRT and no message, twice on GitHub's AMD runners, so the job failed before any set was answered.
- **Reproduce:** on an AMD x86_64 host in `nix develop .#sde`, run `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="sde -dmr --" cargo test -p rind-acvp --features module --release --test offline`. It has not reproduced on an Intel host (Core Ultra 7 270K), where all three CPU masks pass.
- **Workaround:** the job sets `RIND_ACVP_WRAPPER_RUNNER` instead, and `rind-acvp/tests/offline.rs`'s `wrapper` runs only `rind-acvp`, the module, under SDE; the test and `acvptool` run natively. Found in [kixel-ai/rind#789](https://github.com/kixel-ai/rind/pull/789).
- **Reported:** no (Intel SDE has no public tracker).
- **Goes when:** an SDE release after 9.53.0 runs Go binaries on AMD hosts. Keeping it costs no coverage, since only the module needs the emulated CPU.

## Dependencies

### aws-lc cannot deny 32-bit ARM features at run time

- **Breaks:** aws-lc reads `OPENSSL_armcap` to deny CPU features on aarch64, but its 32-bit ARM detection has no such variable.
- **Workaround:** `bench.yml`'s armv7 `no-crypto` row builds aws-lc with `-DOPENSSL_STATIC_ARMCAP -DOPENSSL_STATIC_ARMCAP_NEON`, fixing its capabilities to NEON alone.
- **Reported:** no.
- **Goes when:** aws-lc reads `OPENSSL_armcap` on 32-bit ARM.

### aws-lc-sys targets the SDK's iOS version

- **Breaks:** aws-lc-sys builds its C for the iOS SDK's own deployment target unless told otherwise, and that code then needs symbols missing at rustc's default iOS version, so the device tests fail to link.
- **Workaround:** `build.yml`'s iOS job exports `rustc --print deployment-target` before building.
- **Reported:** no.
- **Goes when:** aws-lc-sys builds for the deployment target rustc uses.

### curve25519-dalek cannot compile without SSE

- **Breaks:** curve25519-dalek compiles its AVX2 backend on every x86_64 target, choosing it or the serial one at run time, and LLVM fails to compile it where SSE is off, as on `x86_64-unknown-none` and `x86_64-unknown-uefi`.
- **Reproduce:** `cargo build -p rind --lib --target x86_64-unknown-none` with `RUSTFLAGS='--cfg getrandom_backend="custom"'`.
- **Workaround:** `sh/dispatch.sh`'s `no_std` builds pass `--cfg curve25519_dalek_backend="serial"` for `x86_64-unknown-none`, and [PLATFORMS.md](PLATFORMS.md) tells callers to do the same.
- **Reported:** [curve25519-dalek#601](https://github.com/dalek-cryptography/curve25519-dalek/issues/601).
- **Goes when:** curve25519-dalek falls back to its serial backend where the target lacks SSE.

### nixpkgs' Lean cannot read Mathlib's cache

- **Breaks:** nixpkgs' Lean 4.35.0 ships `leantar` 0.1.19, which rejects Mathlib v4.35.0's `.ltar` files with `bad .ltar file`. The new module output descriptors, including `.ir` and `.ir.sig`, need `leantar` 0.1.20, which Lean's own 4.35.0 release bundles. [Decoder change](https://github.com/digama0/leangz/commit/74acae909734f0ba8f27fd0a21c91fe2bbcea857).
- **Reproduce:** Start with a fresh checkout with `proofs/lean-toolchain` at 4.35.0 and set `MATHLIB_CACHE_DIR` to an empty directory. In the `prove` shell, put nixpkgs `9996594bd38077de6a018ec17453ba3d99182787`'s `lean4` ahead of `elan` on `PATH` and run `lake exe cache get` from `proofs/`. On x86_64 Linux and aarch64 macOS, 0.1.19 rejects Mathlib v4.35.0's `70ad837910f65418.ltar` (`Mathlib.Algebra.Polynomial.Monomial`) and 0.1.20 unpacks it.
- **Workaround:** `flake.nix`'s `prove` and `vg` shells take `elan`, which fetches the toolchain `proofs/lean-toolchain` names.
- **Reported:** no.
- **Goes when:** on Linux and macOS, with nixpkgs' Lean matching `proofs/lean-toolchain`, `lake exe cache get` downloads and unpacks Mathlib's cache in a fresh checkout with an empty `MATHLIB_CACHE_DIR`. Then `lake build Mathlib` reuses those outputs.

## CI tools

### acvptool sends ML-DSA's externalMu for the external interface

- **Breaks:** NIST's ML-DSA sigGen and sigVer sets give external-interface groups `externalMu: false`, and aws-lc's `acvptool` (through v5.15.0 and its `main`) forwards it to the module wrapper whatever the group's `signatureInterface`. A wrapper, aws-lc's own included, reads a present flag as the internal interface, so it signs and verifies the external interface's tests without their context and domain separation, and answers them wrongly.
- **Reproduce:** run an unpatched `acvptool -json` on `thirdparty/acvp/ML-DSA-sigGen-FIPS204.json` through `rind-acvp`: the external groups' signatures differ from the expected ones.
- **Workaround:** `flake.nix`'s `acvptool` forwards `externalMu` only for `signatureInterface: internal`, the convention aws-lc's module wrapper states. Found in [kixel-ai/rind#789](https://github.com/kixel-ai/rind/pull/789).
- **Reported:** no (aws/aws-lc).
- **Goes when:** an aws-lc release in nixpkgs forwards `externalMu` only for the internal interface.

### Dependabot's Cargo lockfile updates skip its cooldown

- **Breaks:** Dependabot pins the crate it bumps to a release older than its cooldown, but not the crates that release newly needs, which `cargo update` resolves to their newest compatible releases, however young. It does not pin a crate declared in `[workspace.dependencies]` either, so one would take its newest release too; rind declares none.
- **Workaround:** REVIEW.md has a Dependabot PR's reviewer run `sh/cooldown.sh`, which lists each release its `Cargo.lock` gains that is younger than the cooldown.
- **Reported:** [dependabot/dependabot-core#16428](https://github.com/dependabot/dependabot-core/issues/16428), for `[workspace.dependencies]`; no, for the crates a release newly needs.
- **Goes when:** Dependabot holds its whole lockfile update to the cooldown.

## CI runner images

### Some GitHub arm64 runners lack AArch32

- **Breaks:** most `ubuntu-24.04-arm` machines execute 32-bit ARM code, but a few have a CPU without AArch32, which GitHub does not document. There an armhf binary fails with `ENOEXEC`, and run through `env` the shell then reads it as a script: `fuzz.yml`'s "Replay oaep on armv7" failed with `bin/oaep: 1: Syntax error: word unexpected (expecting ")")` on image 20261122.193 while the 29 other armv7 replays in the same run passed. Other projects have hit the same machines: [viamrobotics/rdk#6575](https://github.com/viamrobotics/rdk/pull/6575) and [sdr-enthusiasts/common-github-workflows#216](https://github.com/sdr-enthusiasts/common-github-workflows/pull/216).
- **Reproduce:** on such a runner, `setarch linux32 true` fails with `Invalid argument`; it succeeds on the rest.
- **Workaround:** each armv7 job decides from that check at setup. `sh/armv7-tiers.sh` (`build.yml`'s `armv7`, `coverage.yml`'s `armv7` tier) and `sh/fuzz-replay.sh` (`fuzz.yml`'s `replay-armv7`, which always installs `qemu-user`, since it also runs a tier whose features the CPU's AArch32 lacks under qemu-arm) run the armv7 binaries under qemu-arm. `ctgrind.yml`'s `armv7` jobs fail first thing, since armhf valgrind under qemu-arm would take days, and `bench.yml`'s armv7 rows fail at "Record the CPU", since qemu's times mean nothing; a re-run draws another machine.
- **Reported:** no; GitHub documents no AArch32 support on its arm64 runners either way.
- **Goes when:** every machine behind GitHub's arm64 labels runs AArch32, or a label guarantees it. If such machines become common instead, ctgrind's and bench's armv7 rows need a runner that does.

### Ubuntu's AppArmor denies Intel SDE's sandbox

- **Breaks:** the flake's `sde` runs Intel's unmodified binaries in a bubblewrap sandbox, which needs the unprivileged user namespaces Ubuntu's AppArmor denies a program it has no profile for.
- **Workaround:** each job that runs `sde` (`coverage.yml`, `ctgrind.yml`, `fuzz.yml`, `x86-cpu.yml`) first sets `kernel.apparmor_restrict_unprivileged_userns=0`.
- **Reported:** no.
- **Goes when:** the runner image allows the Nix store's bubblewrap a user namespace.
