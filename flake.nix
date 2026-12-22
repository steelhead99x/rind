{
  description = "rind - fast, formally verified cryptography for MoQ";

  nixConfig = {
    extra-substituters = [ "https://nix.kixel.quest" ];
    extra-trusted-public-keys = [ "nix.kixel.quest-2:VxG5pPqlpBKsAoH+pudaBvTehL5DRBbkMtblKZnK8qY=" ];
  };

  inputs = {
    # quest's nixpkgs, so every repository's dev shell gets the same C compiler and mbx
    # shares build scripts, proc-macros, and the crates built on them across repositories
    # whose shells also set the RUSTUP_TOOLCHAIN mbx-shim does.
    nixpkgs.follows = "quest/nixpkgs";
    flake-utils.url = "github:numtide/flake-utils";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    quest = {
      url = "github:kixel-ai/quest";
      inputs.flake-utils.follows = "flake-utils";
    };
    # swole, which runs rind-bench's benchmarks: it counts the weekly bench's
    # instructions under the Valgrind its own nixpkgs pins, and times the
    # native rows and the benchmark report's hosts. Bumping the rev can move
    # every count, and a new Valgrind starts new series: keep its nixpkgs, not
    # ours. Cargo.toml pins its `swole` harness: move both together.
    swole.url = "github:kixel-ai/swole/123c9e7f25515c13e8a911a6f2648db0c7ef8a64";
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      rust-overlay,
      swole,
      ...
    }:
    flake-utils.lib.eachSystem
      [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ]
      (
        system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ (import rust-overlay) ];
          };

          # Pinned build toolchain so `nix develop` and CI compile against the
          # same rustc. The workspace declares a lower floor (rust-version),
          # which `devShells.msrv` builds with. No rust-toolchain.toml: it
          # would override the nightly jobs' toolchains.
          rust-stable = pkgs.rust-bin.stable."1.98.1";
          # `just ci`'s check of the unstable style options in
          # .rustfmt.unstable.toml, which only a nightly rustfmt reads. Its own
          # name keeps the stable rustfmt the one `cargo fmt` runs.
          rustfmt-unstable = pkgs.writeShellScriptBin "rustfmt-unstable" ''
            exec ${
              pkgs.rust-bin.nightly."2025-02-14".minimal.override { extensions = [ "rustfmt" ]; }
            }/bin/rustfmt "$@"
          '';
          rust-toolchain = rust-stable.minimal.override {
            # `minimal` rather than `default`, which adds offline HTML docs to
            # a closure every CI job downloads.
            extensions = [
              "rustfmt"
              "clippy"
              "rust-src"
              "rust-analyzer"
            ];
            # The gate lints rind's other backends without their C toolchains,
            # the portable one forced on x86_64 and on wasm32.
            targets = [
              "aarch64-unknown-linux-gnu"
              "armv7-unknown-linux-gnueabihf"
              "wasm32-unknown-unknown"
              "wasm32-wasip2"
              "x86_64-unknown-linux-gnu"
              # Targets with no `std`, one per architecture rind has assembly for.
              "aarch64-unknown-none"
              "armv7a-none-eabi"
              "x86_64-unknown-none"
            ];
          };

          # rind itself builds for armv7 without C. Only its tests need this
          # ARM C toolchain, for the aws-lc-rs dev-dependency they check
          # against, so it lives in `devShells.armv7` and nothing rind ships
          # links it.
          armv7-cc = pkgs.pkgsCross.armv7l-hf-multiplatform.stdenv.cc;
          armv7-prefix = "${armv7-cc}/bin/${armv7-cc.targetPrefix}";

          armv7-shell = {
            packages = [
              (rust-stable.minimal.override {
                extensions = [ "clippy" ];
                targets = [
                  "armv7-unknown-linux-gnueabihf"
                  "armv7-linux-androideabi"
                ];
              })
              armv7-cc
              pkgs.qemu-user
              pkgs.cargo-nextest
              # sh/crates.sh lists the crates to test.
              pkgs.jq
            ]
            # sh/armv7.sh asks setarch whether the host runs AArch32 code.
            ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.util-linux ];

            env = {
              CC_armv7_unknown_linux_gnueabihf = "${armv7-prefix}cc";
              CXX_armv7_unknown_linux_gnueabihf = "${armv7-prefix}c++";
              AR_armv7_unknown_linux_gnueabihf = "${armv7-prefix}ar";
              CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_LINKER = "${armv7-prefix}cc";
              # The wrapper links against the store's armhf glibc by absolute
              # path, so qemu needs no sysroot.
              CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER = "qemu-arm";
            };
          };

          # A shell that builds `target`, a target with no rind assembly, and
          # runs its tests under qemu-user, as `just qemu` does, or natively
          # where the host can, as an aarch64 host runs the aarch64 shell's.
          # `cross` is the nixpkgs cross set whose C toolchain the tests'
          # aws-lc-rs dev-dependency builds with; rind itself needs none.
          qemu-shell = args: mkDevShell (qemu-shell-attrs args);
          qemu-shell-attrs =
            { target, cross }:
            let
              cc = cross.stdenv.cc;
              prefix = "${cc}/bin/${cc.targetPrefix}";
              var = pkgs.lib.toUpper (builtins.replaceStrings [ "-" ] [ "_" ] target);
              lower = builtins.replaceStrings [ "-" ] [ "_" ] target;
              native = pkgs.stdenv.hostPlatform.canExecute cross.stdenv.hostPlatform;
            in
            {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "clippy" ];
                  targets = [ target ];
                })
                cc
                pkgs.cargo-nextest
                # sh/crates.sh lists the crates to test.
                pkgs.jq
              ]
              ++ pkgs.lib.optional (!native) pkgs.qemu-user;

              env = {
                RIND_QEMU_TARGET = target;
                "CC_${lower}" = "${prefix}cc";
                "CXX_${lower}" = "${prefix}c++";
                "AR_${lower}" = "${prefix}ar";
                "CARGO_TARGET_${var}_LINKER" = "${prefix}cc";
              }
              # The wrapper links against the store's glibc for the target by
              # absolute path, so neither qemu nor the host needs a sysroot.
              // pkgs.lib.optionalAttrs (!native) {
                "CARGO_TARGET_${var}_RUNNER" = "qemu-${cross.stdenv.hostPlatform.qemuArch}";
              };
            };

          # Toolchains shared by the portable tests and ctgrind.
          portable = {
            s390x = {
              target = "s390x-unknown-linux-gnu";
              cross = pkgs.pkgsCross.s390x;
            };
            i686 = {
              target = "i686-unknown-linux-gnu";
              cross = pkgs.pkgsCross.gnu32;
            };
            riscv64 = {
              target = "riscv64gc-unknown-linux-gnu";
              cross = pkgs.pkgsCross.riscv64;
            };
          };

          # `qemu-shell`'s, with the valgrind `admin/ctgrind` runs the
          # target's tests under: the target's own, run through qemu-user
          # when the host cannot run it, which valgrind's JIT survives.
          # nixpkgs caches no valgrind for these targets, and its own pulls
          # in gdb and perl built for the target, so this one leaves them,
          # and its self-tests, out. s390x's needs z196 instructions, which
          # the cross compiler's default CPU lacks (see UPSTREAM.md, "nixpkgs'
          # valgrind cannot be cross-built for s390x"). Valgrind's header is
          # the same on every architecture, so crabgrind takes the host's
          # rather than its own stub, whose requests do nothing.
          ctgrind-shell =
            args@{ cross, ... }:
            let
              base = qemu-shell-attrs args;
              # qemu-arm cannot run memcheck. The workflow checks that the
              # arm64 runner can execute AArch32 before entering this shell.
              arm = cross.stdenv.hostPlatform.isAarch32;
              native = arm || pkgs.stdenv.hostPlatform.canExecute cross.stdenv.hostPlatform;
              built = (cross.valgrind.override { gdb = null; }).overrideAttrs (
                prev:
                {
                  buildInputs = [ ];
                  doCheck = false;
                  separateDebugInfo = false;
                  outputs = [ "out" ];
                  postInstall = "";
                }
                // pkgs.lib.optionalAttrs arm {
                  # GCC probes below SP before allocating even small frames.
                  # See UPSTREAM.md, "Memcheck flags its own armhf stack probes".
                  hardeningDisable = prev.hardeningDisable ++ [ "stackclashprotection" ];

                  # Rust's ARMv6 compare_exchange emits a predicated DMB.
                  # Keep its predicate visible to memcheck, as for a load.
                  postPatch = ''
                    substituteInPlace VEX/priv/guest_arm_toIR.c --replace-fail \
                      'if (0xEE070FBA == (insn & 0xFFFF0FFF)) {' \
                      'if (INSN_COND != 15 && 0x0E070FBA == (insn & 0x0FFF0FFF)) {
                        if (condT != IRTemp_INVALID)
                           mk_skip_over_A32_if_cond_is_false(condT);'
                  '';
                }
                // pkgs.lib.optionalAttrs cross.stdenv.hostPlatform.isS390x {
                  env.NIX_CFLAGS_COMPILE = "-march=z196";
                }
              );
              # qemu-user cannot follow the launcher's exec of the tool, so
              # this runs memcheck's tool directly, telling it the launcher
              # it would have come from.
              emulated = pkgs.runCommand "valgrind-qemu" { } ''
                tool=$(echo ${built}/libexec/valgrind/memcheck-*-linux)
                mkdir -p $out/bin
                cat >$out/bin/valgrind <<EOF
                #!${pkgs.runtimeShell}
                export VALGRIND_LIB=${built}/libexec/valgrind VALGRIND_LAUNCHER=${built}/bin/valgrind
                exec ${pkgs.qemu-user}/bin/qemu-${cross.stdenv.hostPlatform.qemuArch} $tool --vgdb=no "\$@"
                EOF
                chmod +x $out/bin/valgrind
              '';
            in
            mkDevShell (
              base
              // {
                packages = base.packages ++ [ (if native then built else emulated) ];
                env =
                  base.env
                  // {
                    LIBCLANG_PATH = "${pkgs.llvmPackages.libclang.lib}/lib";
                    VALGRIND_INCLUDE = "${pkgs.valgrind.dev}/include";
                  }
                  # admin/ctgrind's longer hang bound for valgrind under qemu.
                  // pkgs.lib.optionalAttrs (!native) { NEXTEST_PROFILE = "ctgrind-emulated"; };
              }
            );

          # The tracer `admin/ct-qemu` loads into qemu-arm, qemu-aarch64, or
          # qemu-loongarch64, built against the plugin API of the qemu-user its shells run.
          ct-qemu-plugin = pkgs.stdenv.mkDerivation {
            name = "ct-qemu-plugin";
            src = ./admin/ct-qemu-plugin.c;
            dontUnpack = true;
            nativeBuildInputs = [ pkgs.pkg-config ];
            buildInputs = [ pkgs.glib ];
            buildPhase = ''
              $CC -O2 -shared -fPIC -Wall -Werror -I${pkgs.qemu-user}/include \
                $(pkg-config --cflags glib-2.0) -o ct-qemu-plugin.so $src
            '';
            installPhase = "install -D ct-qemu-plugin.so $out/lib/ct-qemu-plugin.so";
          };

          # Intel SDE, which `x86-cpu.yml`, `coverage.yml`, `admin/x86-cpu`,
          # and `admin/ct-sde` run to emulate Intel CPU models. Its license allows use and
          # redistribution only unmodified, so its 64-bit launcher runs as
          # shipped in an FHS sandbox for its /lib64 loader, rather than
          # patched for Nix. The kit's `sde` launcher is 32-bit; `sde64` takes
          # the same arguments.
          # Ubuntu's AppArmor denies the sandbox its user namespace until
          # `kernel.apparmor_restrict_unprivileged_userns=0`, as the workflows set.
          # See UPSTREAM.md, "Ubuntu's AppArmor denies Intel SDE's sandbox".
          # A bump reruns `admin/x86-cpu sde-scan`, regroups its MODELS, and
          # retries the reproductions of UPSTREAM.md's other Intel SDE entries.
          sde = sdeWith "";
          # Ubuntu's AppArmor profile transition into bubblewrap can clear
          # ADDR_NO_RANDOMIZE. Set it inside the sandbox, just before SDE.
          ct-sde = sdeWith "${pkgs.util-linux}/bin/setarch -R ";
          sdeWith =
            prefix:
            pkgs.buildFHSEnv {
              name = "sde";
              runScript = "${prefix}${
                pkgs.fetchzip {
                  url = "https://downloadmirror.intel.com/924984/sde-external-10.13.1-2026-07-28-lin.tar.xz";
                  hash = "sha256-m4mHRhvHIwiJqr2p8MlPlbwYEB15svgsSQnOVPn38Xs=";
                }
              }/sde64";
            };

          # BINSEC, whose checkct plugin `admin/ct-binsec` runs, built from
          # its release with the decoders it takes from unisim-archisec and
          # the Bitwuzla solver it links. nixpkgs packages neither BINSEC nor
          # its `mula` dependency. BINSEC loads its plugins through findlib,
          # so the wrapper points OCAMLPATH at its own, and its library stays
          # in `out`: a split `dev` output would reference `out` and back.
          binsec =
            let
              ocaml = pkgs.ocamlPackages;
              mula = ocaml.buildDunePackage rec {
                pname = "mula";
                version = "0.1.2";
                src = pkgs.fetchurl {
                  url = "https://github.com/ifazk/mula/releases/download/${version}/mula-${version}.tbz";
                  hash = "sha256-Hw7kKspz4zRZeWuqJgY7+C0pDLb0xyPT58mg5Y8eDXI=";
                };
              };
              # nixpkgs has 0.0.13, which cannot decode `vinsertf128`.
              unisim_archisec = ocaml.unisim_archisec.overrideAttrs rec {
                version = "0.0.14";
                src = pkgs.fetchurl {
                  url = "https://github.com/binsec/unisim_archisec/releases/download/${version}/unisim_archisec-${version}.tbz";
                  hash = "sha256-Rhi/V52lAGSksDmItcxdB5bt5nF/duR+GSirJCfZqwQ=";
                };
              };
            in
            ocaml.buildDunePackage rec {
              pname = "binsec";
              version = "0.11.3";
              outputs = [ "out" ];
              src = pkgs.fetchurl {
                url = "https://github.com/binsec/binsec/releases/download/${version}/binsec-${version}.tbz";
                hash = "sha256-k/b+Q51IaxZgYu9t2SxM46oJR7Xhixw6p94vwwA6ptk=";
              };
              nativeBuildInputs = [
                ocaml.menhir
                ocaml.dypgen
                pkgs.makeWrapper
              ];
              # Its parser generator, which is also a library BINSEC links.
              buildInputs = [ ocaml.dypgen ];
              propagatedBuildInputs = [
                ocaml.ocamlgraph
                ocaml.zarith
                ocaml.dune-site
                ocaml.toml
                mula
                unisim_archisec
                ocaml.bitwuzla-cxx
              ];
              postInstall = ''
                wrapProgram $out/bin/binsec \
                  --prefix OCAMLPATH : $out/lib/ocaml/${ocaml.ocaml.version}/site-lib
              '';
            };

          # `admin/parse-asm` calls cpp, as, and objdump by their Debian names,
          # as s2n-bignum's Makefiles do, and `admin/avx-ifma` calls as,
          # objdump, and nm by them. Each maps to the target's tools,
          # native where the host matches, so the disassembly it reads can't
          # change unless nixpkgs does.
          debian-cross-tools =
            let
              link = arch: cross: ''
                ln -s ${cross.stdenv.cc.cc}/bin/${cross.stdenv.cc.targetPrefix}cpp $out/bin/${arch}-linux-gnu-cpp
                for tool in as objdump nm; do
                  ln -s ${cross.stdenv.cc.bintools.bintools}/bin/${cross.stdenv.cc.targetPrefix}$tool $out/bin/${arch}-linux-gnu-$tool
                done
              '';
            in
            pkgs.runCommand "debian-cross-tools" { } ''
              mkdir -p $out/bin
              ${link "x86_64" pkgs.pkgsCross.gnu64}
              ${link "aarch64" pkgs.pkgsCross.aarch64-multiplatform}
            '';

          # The armv7 C compiler and qemu-arm that build and run the AArch32
          # model's cosimulation executor, linked without the cross
          # compiler's setup hooks, as debian-cross-tools are.
          armv7-cosim-tools = pkgs.runCommand "armv7-cosim-tools" { } ''
            mkdir -p $out/bin
            ln -s ${armv7-prefix}gcc $out/bin/armv7-linux-gnueabihf-gcc
            ln -s ${pkgs.qemu-user}/bin/qemu-arm $out/bin/qemu-arm
          '';

          # Otherwise cargo exports the host's OpenSSL CA paths, which on
          # Ubuntu lie under the /usr the SDE sandbox replaces, and the tests
          # that load the system's roots find none. A shell hook, since `nix
          # develop` keeps the caller's SSL_CERT_FILE over `env`.
          # Charon and Aeneas, which `admin/prove` runs to translate rind's
          # Rust to Lean, from Aeneas's nightly release, which ships the two
          # built together. Bump the tag, all three hashes, `rust-charon`, and
          # `aeneas-windows-hash` with `proofs/lakefile.toml`'s Aeneas revision.
          aeneas-release = "nightly-2026.11.29-b434e6e";
          # On Windows, where nix does not run, `admin/windows-shell` takes the
          # pair from kixel-ai/aeneas's release `rind-<tag>` instead: upstream's
          # tag with rind's Windows patches, built by that fork's `rind-windows`
          # workflow, as UPSTREAM.md's "Charon and Aeneas" describes. This is its
          # `aeneas-windows-x86_64.tar.gz`'s hash.
          aeneas-windows-hash = "sha256-IGXpf/A/CErFTVMkibvo13hcUa5YvRSy31eYLqsW490=";
          # `target` is the release asset's `aeneas-<target>.tar.gz`.
          aeneas-tarball = {
            x86_64-linux = {
              target = "linux-x86_64";
              hash = "sha256-E6ZF4Sfo22l14MilhXiAwsnTRNNQIHckpPujfy9JHSo=";
            };
            aarch64-linux = {
              target = "linux-aarch64";
              hash = "sha256-AnW4Wav1RS4LZaxwDlcC6Ux2/wpVgigvGMM0Y3WAVmU=";
            };
            aarch64-darwin = {
              target = "macos-aarch64";
              hash = "sha256-KCQkOqAojyxiu18jZxg9pgUQ9iPZUuBmrPj79h95yL4=";
            };
          };
          isDarwin = pkgs.stdenv.hostPlatform.isDarwin;

          # The nightly Charon's driver links, from its `rust-toolchain`.
          rust-charon = pkgs.rust-bin.nightly."2026-11-25".minimal.override {
            extensions = [
              "rustc-dev"
              "rust-src"
              "llvm-tools"
              "miri"
            ];
            targets = [
              "x86_64-unknown-linux-gnu"
              "aarch64-unknown-linux-gnu"
              "armv7-unknown-linux-gnueabihf"
              "armv7a-none-eabi"
            ];
          };

          # The standard library with full MIR, which Charon reads, for the
          # targets `admin/prove` translates; as Charon's own flake builds it.
          charon-sysroots = pkgs.runCommand "charon-sysroots" { nativeBuildInputs = [ rust-charon ]; } ''
            export HOME=$NIX_BUILD_TOP/home CARGO_HOME=$NIX_BUILD_TOP/cargo CARGO_NET_OFFLINE=true
            mkdir -p $HOME $CARGO_HOME
            cat > $CARGO_HOME/config.toml <<END
            [source.crates-io]
            replace-with = "vendored-sources"
            [source.vendored-sources]
            directory = "$(rustc --print sysroot)/lib/rustlib/src/rust/library/vendor"
            END
            for target in x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu armv7-unknown-linux-gnueabihf armv7a-none-eabi; do
              sysroot=$(cargo miri setup --target=$target --print-sysroot)
            done
            mkdir -p $out
            cp -a $sysroot/. $out/
          '';

          # macOS: Charon's driver links `librustc_driver` and `libLLVM` by bare
          # name, so Charon's wrapper adds their directory to the loader's
          # fallback path. Not `DYLD_LIBRARY_PATH`, which also reaches the
          # build scripts' linker and makes it load Rust's `libLLVM`, which
          # aborts.
          darwin-install = ''
            cp -r libs $out/bin/libs
            wrapProgram $out/bin/charon --set DYLD_FALLBACK_LIBRARY_PATH ${rust-charon}/lib
          '';

          # The Linux release is patched to Nix's loader; the macOS one needs
          # no patching, only its `libgmp` in `libs/` beside `aeneas`, where
          # its binary looks, and Charon's loader path.
          aeneas-linux = pkgs.stdenv.mkDerivation {
            pname = "aeneas";
            version = aeneas-release;
            src = pkgs.fetchurl {
              url = "https://github.com/AeneasVerif/aeneas/releases/download/${aeneas-release}/aeneas-${
                aeneas-tarball.${system}.target
              }.tar.gz";
              inherit (aeneas-tarball.${system}) hash;
            };
            sourceRoot = ".";
            unpackCmd = "tar xzf $curSrc aeneas charon charon-driver";
            nativeBuildInputs = [
              pkgs.autoPatchelfHook
              pkgs.makeWrapper
            ];
            buildInputs = [
              rust-charon
              pkgs.stdenv.cc.cc.lib
            ];
            installPhase = ''
              install -Dm755 -t $out/bin aeneas charon charon-driver
              wrapProgram $out/bin/charon \
                --set CHARON_TOOLCHAIN_IS_IN_PATH 1 \
                --set CHARON_MIRI_SYSROOTS ${charon-sysroots} \
                --prefix PATH : ${rust-charon}/bin
            '';
          };
          aeneas =
            if isDarwin then
              aeneas-linux.overrideAttrs (old: {
                unpackCmd = old.unpackCmd + " libs";
                nativeBuildInputs = [ pkgs.makeWrapper ];
                buildInputs = [ ];
                # Stripping would invalidate the release's signatures.
                dontStrip = true;
                installPhase = old.installPhase + darwin-install;
              })
            else
              aeneas-linux;

          # The ESP32-S3 toolchain the board image builds with, which
          # `devShells.esp32s3` holds for admin/esp32s3-poly1305: esp-rs's
          # rustc 1.97.0.0 (8ea53bcd7) with its cargo, host std, and the
          # rust-src `-Z build-std` compiles core from, and Espressif's
          # xtensa-esp-elf binutils and gcc. Both ship x86_64 Linux binaries,
          # patched here to Nix's loader. Bump the versions and the three
          # hashes together.
          esp-rust-version = "1.97.0.0";
          esp-rust = pkgs.stdenv.mkDerivation {
            pname = "esp-rust";
            version = esp-rust-version;
            srcs = [
              (pkgs.fetchurl {
                url = "https://github.com/esp-rs/rust-build/releases/download/v${esp-rust-version}/rust-${esp-rust-version}-x86_64-unknown-linux-gnu.tar.xz";
                hash = "sha256-qZv+5pIh6f9thjiPaBHuaIzUBeagQAo80XhOjUY+nZk=";
              })
              (pkgs.fetchurl {
                url = "https://github.com/esp-rs/rust-build/releases/download/v${esp-rust-version}/rust-src-${esp-rust-version}.tar.xz";
                hash = "sha256-Vo1oi5+PMy7E0EZXVE+tI+mc4R6ebPWDWXnmiijGi3M=";
              })
            ];
            sourceRoot = ".";
            nativeBuildInputs = [ pkgs.autoPatchelfHook ];
            buildInputs = [
              pkgs.stdenv.cc.cc.lib
              pkgs.zlib
            ];
            # Stripping would rewrite the std rlibs' objects.
            dontStrip = true;
            # The installer's layout, merged: rustc's sysroot is the
            # directory above its binary, so std and rust-src go beside it.
            installPhase = ''
              mkdir -p $out/lib/rustlib/src
              for component in rustc cargo rust-std-x86_64-unknown-linux-gnu; do
                cp -r rust-nightly-x86_64-unknown-linux-gnu/$component/. $out/
              done
              rm $out/manifest.in
              cp -r rust-src-nightly/rust-src/lib/rustlib/src/rust $out/lib/rustlib/src/
            '';
          };
          esp-xtensa = pkgs.stdenv.mkDerivation rec {
            pname = "xtensa-esp-elf";
            version = "16.1.0_20260609";
            src = pkgs.fetchurl {
              url = "https://github.com/espressif/crosstool-NG/releases/download/esp-${version}/xtensa-esp-elf-${version}-x86_64-linux-gnu.tar.xz";
              hash = "sha256-9wh1Lrs1yrIfGEsldBFO0Rh2GdsO24pLqRPAbKL6Z14=";
            };
            nativeBuildInputs = [ pkgs.autoPatchelfHook ];
            buildInputs = [
              pkgs.stdenv.cc.cc.lib
              pkgs.zlib
            ];
            # The host's strip would damage the Xtensa libraries.
            dontStrip = true;
            installPhase = "cp -r . $out";
          };

          # Kani's release bundle, which `devShells.kani` holds for sh/kani.sh:
          # kani-driver, kani-compiler, CBMC and its goto tools, built against
          # the nightly the bundle's `rust-toolchain-version` names, which
          # `rust-kani` pins and the install checks. The driver finds the
          # bundle from its own path and the toolchain at `toolchain/` in it.
          # Bump the version, the nightly, and the hash together.
          kani-version = "0.67.0";
          rust-kani = pkgs.rust-bin.nightly."2025-11-21".minimal.override {
            extensions = [
              "rustc-dev"
              "rust-src"
              "llvm-tools"
            ];
          };
          kani = pkgs.stdenv.mkDerivation {
            pname = "kani";
            version = kani-version;
            src = pkgs.fetchurl {
              url = "https://github.com/model-checking/kani/releases/download/kani-${kani-version}/kani-${kani-version}-x86_64-unknown-linux-gnu.tar.gz";
              hash = "sha256-O196/TtRYD7nINt7wbxP5GtaT1022q2ZOcS0xli1GsA=";
            };
            nativeBuildInputs = [
              pkgs.autoPatchelfHook
              pkgs.makeWrapper
            ];
            buildInputs = [
              rust-kani
              pkgs.stdenv.cc.cc.lib
              pkgs.zlib
            ];
            # Stripping would rewrite the bundle's prebuilt Kani library rlibs.
            dontStrip = true;
            installPhase = ''
              test "$(cat rust-toolchain-version)" = nightly-2025-11-21-x86_64-unknown-linux-gnu
              mkdir -p $out/libexec $out/bin
              cp -r . $out/libexec/kani
              ln -s ${rust-kani} $out/libexec/kani/toolchain
              makeWrapper $out/libexec/kani/bin/kani-driver $out/bin/cargo-kani \
                --argv0 cargo-kani \
                --prefix PATH : $out/libexec/kani/bin:${rust-kani}/bin
            '';
          };

          # HOL Light at the commit s2n-bignum's CI checks the fork's base
          # with, `HOLLIGHT_COMMIT` in its `tools/hol-light-version.env`: the
          # fork's GHASH and POLYVAL specs need the algebra libraries it
          # revamped, `Library/finite_fields.ml` among them, which nixpkgs'
          # older commit lacks.
          hol-light-pkg = pkgs.hol_light.overrideAttrs (old: {
            version = "0-unstable-2026-12-07";
            src = pkgs.fetchFromGitHub {
              owner = "jrh13";
              repo = "hol-light";
              rev = "a4e3638841f84c246c7fd58f092f1f2734a0514d";
              hash = "sha256-P7ThTzCd1OEepVKP8vcr1trfuhUOCqyABLVXAuwo8Rk=";
            };
            # nixpkgs' patch, which links findlib into the toplevel, as an
            # edit: the Makefile's lines moved since its commit.
            patches = [ ];
            postPatch = (old.postPatch or "") + ''
              substituteInPlace Makefile --replace-fail \
                "ocamlfind ocamlmktop -package zarith -o ocaml-hol" \
                "ocamlfind ocamlmktop -package zarith,findlib -o ocaml-hol"
            '';
          });

          # `admin/prove hol-light` and `admin/prove bytes` run in it: HOL
          # Light, the OCaml it compiles the proofs with, as s2n-bignum's
          # `tools/build-proof.sh` does, the Rust whose build emits the object
          # code they are of, for Apple's targets too, which `admin/apple-bytes`
          # compares with Linux's, with llvm-objdump to read it, the Python that
          # compares that code with the code upstream's proofs check, the
          # cross tools that assemble Vale's and aws-lc's, and flock, which
          # keeps runs in one worktree from rewriting each other's files. On
          # Linux, `admin/prove session` checkpoints and restores HOL Light
          # with DMTCP, and the AArch32 model's cosimulation runs under
          # qemu-arm; qemu-user builds only on Linux.
          hol-light = mkDevShell {
            packages = [
              (rust-stable.minimal.override {
                extensions = [ "llvm-tools" ];
                targets = [
                  "x86_64-unknown-linux-gnu"
                  "aarch64-unknown-linux-gnu"
                  "armv7-unknown-linux-gnueabihf"
                  "x86_64-apple-darwin"
                  "aarch64-apple-darwin"
                ];
              })
              hol-light-pkg
              pkgs.ocamlPackages.ocaml
              pkgs.ocamlPackages.findlib
              pkgs.ocamlPackages.camlp5
              pkgs.elan
              pkgs.git
              pkgs.python3
              debian-cross-tools
              pkgs.flock
            ]
            ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [
              pkgs.dmtcp
              armv7-cosim-tools
            ];
          };

          # Cargo runs an external subcommand from $CARGO_HOME/bin before
          # PATH unless that directory is on PATH, so a host rustup's
          # cargo-fmt and cargo-clippy there would shadow this shell's.
          # Appending it keeps host `cargo install` tools reachable behind
          # the shell's own. See UPSTREAM.md, "Cargo runs $CARGO_HOME/bin's
          # subcommands before PATH's".
          dev-cargo-path = ''
            # Cargo resolves a relative CARGO_HOME against each run's working
            # directory, so pin it to the one the shell starts in.
            case ''${CARGO_HOME-} in "" | /*) ;; *) export CARGO_HOME=$PWD/$CARGO_HOME ;; esac
            cargo_bin=''${CARGO_HOME:-$HOME/.cargo}/bin
            case ":$PATH:" in
              *":$cargo_bin:"*) ;;
              *) export PATH="$PATH:$cargo_bin" ;;
            esac
            unset cargo_bin
          '';

          # Puts mbx's Cargo shim ahead of the shell's toolchain on any host
          # that set one up, so Cargo builds through mbx's shared compile
          # cache and managed target, the merge queue's included. A nested
          # `nix develop .#<shell>` prepends its own toolchain, so the shim's
          # directory moves back to the front rather than staying where an
          # outer shell put it. `setup --status` names the shim on its first
          # line even when it is missing, and its exit code also fails over
          # unrelated setup, so only the shim existing decides.
          #
          # RUSTUP_TOOLCHAIN, which mbx keys every compilation on and a Nix
          # toolchain ignores, says whether this shell's has rust-src, which
          # changes the crate hashes rustc writes. See UPSTREAM.md, "mbx
          # shares proc macros between toolchains with and without rust-src".
          mbx-shim = ''
            if command -v mbx >/dev/null; then
              shim=$(mbx setup --status 2>/dev/null | sed -n '1s/.*: //p' || true)
              if [ -x "$shim" ]; then
                shim_dir=''${shim%/*}
                PATH=":$PATH:"
                PATH=''${PATH//":$shim_dir:"/:}
                PATH=''${PATH#:}
                export PATH="$shim_dir:''${PATH%:}"
                unset shim_dir
              fi
              unset shim
              case $(command -v rustc) in
                /nix/store/*)
                  if [ -d "$(rustc --print sysroot)/lib/rustlib/src/rust/library" ]; then
                    export RUSTUP_TOOLCHAIN=nix-with-rust-src
                  else
                    export RUSTUP_TOOLCHAIN=nix-without-rust-src
                  fi
                  ;;
              esac
            fi
          '';

          mkDevShell =
            args:
            pkgs.mkShell (
              args
              // {
                # `nix develop` sets $out inside the checkout, where these shells install nothing.
                NIX_NO_SELF_RPATH = "1";
                # The shim last, so nothing a shell's own hook adds goes ahead of it.
                shellHook = dev-cargo-path + (args.shellHook or "") + mbx-shim;
              }
            );

          sde-certs = ''
            export SSL_CERT_FILE=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt
          '';

          # `msrv-<version>`, with `.` as `_`, for each rust-version a workspace
          # member declares itself. `just ci` checks each published member
          # there. Read from the manifests, so a new adapter with its own
          # rust-version needs no edit here. Nix evaluates a shell only when
          # it is entered, so an unpublished member's version costs nothing.
          msrv-shells =
            let
              workspace = builtins.fromTOML (builtins.readFile ./Cargo.toml);
              declared = map (
                member:
                (builtins.fromTOML (builtins.readFile (./. + "/${member}/Cargo.toml"))).package.rust-version or null
              ) workspace.workspace.members;
              versions = pkgs.lib.unique (
                builtins.filter (
                  version: builtins.isString version && version != workspace.workspace.package.rust-version
                ) declared
              );
            in
            builtins.listToAttrs (
              map (version: {
                name = "msrv-${builtins.replaceStrings [ "." ] [ "_" ] version}";
                value = mkDevShell {
                  packages = [
                    (pkgs.rust-bin.fromRustupToolchain {
                      channel = version;
                      profile = "minimal";
                    })
                  ];
                };
              }) versions
            );

          # nanoda 0.4.33 plus rind's change, the head of the `rind/<base>`
          # branch of rind's fork, whose `RIND.md` lists the change. The Lean
          # toolchain `proofs/lean-toolchain` names ships 0.4.17, whose
          # checking workers use Rust's default stack and which unfolds proofs
          # of different propositions. See UPSTREAM.md, "nanoda". Bump the
          # revision and both hashes together. Built with the same Rust as the
          # prove shell, since a nixpkgs `cargo` can be older than the
          # lockfile's crates. The weekly job builds `packages.nanoda`
          # on demand so entering the prove shell needs no external kernel.
          nanoda =
            let
              rustPlatform = pkgs.makeRustPlatform {
                cargo = rust-stable.minimal;
                rustc = rust-stable.minimal;
              };
            in
            rustPlatform.buildRustPackage {
              pname = "nanoda";
              version = "0.4.33";
              src = pkgs.fetchFromGitHub {
                owner = "kixel-ai";
                repo = "nanoda";
                # `rind/7aa17cf`.
                rev = "8924643fb2739354ed3bbf9b0cf9774d22a2bf20";
                hash = "sha256-bE2qRZ/3BtzVQ/Vo0xZMSvfFMaqrGgurQNKhMUye+k4=";
              };
              cargoHash = "sha256-CMH2WOvzBCl3nNLiwlZoO5ISkhE0c7EXHYS+civFlo8=";
              # Upstream's CI runs its tests.
              doCheck = false;
              meta = {
                description = "Independent Lean 4 type checker, rind's fork of nanoda";
                license = pkgs.lib.licenses.asl20;
              };
            };

          # cake_lpr, the LRAT and LPR proof checker that CakeML's verified
          # compiler built from a checker proved sound in HOL4, which
          # `admin/check-bv-lrat` runs on each `bv_decide` certificate. The
          # repository ships the compiler's x86_64 and ARMv8 assembly with
          # CakeML's C FFI shim, and its Makefile assembles the host's and
          # links it with the shim, so this needs no HOL4 or CakeML; the C
          # compiler, assembler, linker and `basis_ffi.c` join what the check
          # trusts. Linux only, which the shells and packages below guard.
          cake-lpr = pkgs.stdenv.mkDerivation {
            pname = "cake_lpr";
            version = "0-unstable-2026-12-15";
            src = pkgs.fetchFromGitHub {
              owner = "tanyongkiam";
              repo = "cake_lpr";
              rev = "2f20b1486c7c22d9e78417c6e956004b3f0bf1f2";
              hash = "sha256-Jf7pEWpANxXIGo1NwhHCVqYbTSTF5Dz0k80VQHNpod0=";
            };
            # The default target also builds cake_lsr, which takes only binary
            # proofs; `admin/check-bv-lrat` writes textual LRAT.
            buildFlags = [ "cake_lpr" ];
            installPhase = ''
              runHook preInstall
              install -Dm755 cake_lpr "$out/bin/cake_lpr"
              runHook postInstall
            '';
            meta = {
              description = "CakeML-verified LRAT and LPR proof checker";
              license = pkgs.lib.licenses.bsd3;
              platforms = [
                "x86_64-linux"
                "aarch64-linux"
              ];
            };
          };

        in
        {
          devShells = {
            inherit hol-light;

            default = mkDevShell {
              packages =
                with pkgs;
                [
                  rust-toolchain
                  just
                  git
                  jq
                  zstd
                  python3
                  # aws-lc-rs (dev-dependency, the differential-test oracle),
                  # libfuzzer-sys and both SSL benchmarks build C/C++.
                  rustPlatform.bindgenHook
                  cmake
                  pkg-config
                  openssl
                  # admin/build-cost's vendored OpenSSL configures with it. A
                  # host's own can lack core modules, as Fedora's lacks FindBin;
                  # git already brings this one.
                  perl
                  cargo-deny
                  # Audits of rind's own dependencies (supply-chain/).
                  cargo-vet
                  # `just powerset` and the quality lints workflow.
                  cargo-hack
                  cargo-nextest
                  cargo-semver-checks
                  # Linters used by `just check` and `just fix`, which skip a
                  # module whose tools aren't on $PATH; `just ci`'s tasks fail
                  # instead (see sh/dispatch.sh).
                  shellcheck
                  actionlint
                  # sh/alert.sh reads the workflows.
                  yq-go
                  nixfmt
                  cargo-modules
                  rustfmt-unstable
                  release-plz
                  # admin/translation-cache-test, which the ledger module runs,
                  # locks as admin/prove does.
                  flock
                ]
                ++ pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isDarwin) [
                  # admin/ctgrind's constant-time checks.
                  valgrind
                ];

              env = {
                # What sh/dispatch.sh checks before a scoped `just check` or
                # `just fix`. IN_NIX_SHELL would also pass inside another
                # project's shell.
                IN_RIND_DEV_SHELL = "1";
              };
            };

            # The Marvin toolkit's RSA ciphertexts, timed by rind-timing and
            # analysed by tlsfuzzer.
            timing = mkDevShell {
              packages = [
                rust-stable.minimal
                # admin/timing finds the binary cargo built.
                pkgs.jq
                (
                  (pkgs.python3.override {
                    packageOverrides = _: super: {
                      # nixpkgs marks python-ecdsa insecure for CVE-2024-23342,
                      # a timing leak in its own signing. tlsfuzzer and
                      # tlslite-ng only parse with it here.
                      ecdsa = super.ecdsa.overridePythonAttrs (old: {
                        meta = old.meta // {
                          knownVulnerabilities = [ ];
                        };
                      });
                      # The tlsfuzzer below needs this release's ML-DSA names.
                      tlslite-ng = super.tlslite-ng.overridePythonAttrs {
                        version = "0.9.0b2";
                        src = pkgs.fetchPypi {
                          pname = "tlslite_ng";
                          version = "0.9.0b2";
                          sha256 = "ff971e02061f17c43b46b41817c4627ba2765cc319e032e33bc4182c4d7091fb";
                        };
                      };
                    };
                  }).withPackages
                    (
                      p: with p; [
                        # tlsfuzzer's requirements-timing.txt, and what its
                        # extract.py and the toolkit's step2.py import.
                        numpy
                        scipy
                        pandas
                        matplotlib
                        ecdsa
                        dpkt
                        tlslite-ng
                      ]
                    )
                )
                # The Marvin keys and certificates.
                pkgs.openssl
              ]
              # taskset pins the test to one core.
              ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.util-linux ];

              env = {
                MARVIN_TOOLKIT = pkgs.fetchFromGitHub {
                  owner = "tomato42";
                  repo = "marvin-toolkit";
                  rev = "7d264ab2b6611b25b95d5dd6bd1590a761c47048";
                  hash = "sha256-Y1SvbRTXyyixVOys2ookmqimLm/gdiTl1oFE1slyi1g=";
                };
                TLSFUZZER = pkgs.fetchFromGitHub {
                  owner = "tlsfuzzer";
                  repo = "tlsfuzzer";
                  rev = "5eebc4464e5197a7f7392fb9acda99cfc32441f7";
                  hash = "sha256-+8Lf1sbuu8D7fiWt6iyNgY5RZv3bKXbwuEZARj2NXPQ=";
                };
              };
            };

            # The nightly MSRV job builds in it. The workspace's rust-version
            # names a minor release, which resolves to its latest patch, as
            # rustup does. The extra targets let it check rind's other
            # backends and 32-bit x86, which `check` does without a C toolchain.
            msrv = mkDevShell {
              packages = [
                (pkgs.rust-bin.fromRustupToolchain {
                  channel = (builtins.fromTOML (builtins.readFile ./Cargo.toml)).workspace.package.rust-version;
                  profile = "minimal";
                  targets = [
                    "aarch64-unknown-linux-gnu"
                    "armv7-unknown-linux-gnueabihf"
                    "i686-unknown-linux-gnu"
                  ];
                })
              ];
            };

            # `coverage.yml` runs `admin/coverage` in it. On x86_64 Linux it
            # adds `sde`, for the pass that covers the AVX-512 paths, and on
            # Linux the armv7 shell's toolchain, for the armv7 tier.
            coverage = mkDevShell {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "llvm-tools" ];
                  targets = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [
                    "armv7-unknown-linux-gnueabihf"
                  ];
                })
                pkgs.cargo-llvm-cov
                # aws-lc-rs builds C.
                pkgs.cmake
                pkgs.pkg-config
                pkgs.git
                pkgs.python3
                pkgs.jq
              ]
              # The armv7 compiler stays off PATH, where its setup hook would
              # make it every build's `cc`; the armv7 shell's variables name it
              # by path.
              ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [
                pkgs.qemu-user
                pkgs.util-linux
              ]
              ++ pkgs.lib.optionals (system == "x86_64-linux") [ sde ];

              env = pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux armv7-shell.env;

              shellHook = pkgs.lib.optionalString (system == "x86_64-linux") sde-certs;
            };

            # `just ci` builds and checks the landing page with Bun.
            site =
              assert pkgs.lib.assertMsg
                (
                  (builtins.fromJSON (builtins.readFile ./site/package.json)).packageManager
                  == "bun@${pkgs.bun.version}"
                )
                "Bun pins disagree: site/package.json's packageManager must be bun@${pkgs.bun.version}, the Bun in the pinned nixpkgs, which CI's site job also reads. Update them together.";
              mkDevShell {
                packages = [
                  pkgs.bun
                  pkgs.git
                ];
              };

            # `admin/prove` and the prove workflow run in it. Lake fetches the
            # Lean toolchain that `proofs/lean-toolchain` names, whose bundled
            # `leantar` reads Mathlib's cache, which nixpkgs' Lean could not.
            # See UPSTREAM.md, "nixpkgs' Lean cannot read Mathlib's cache".
            # On macOS it translates and builds the Lean proofs but runs no
            # HOL Light, `vg`, cosimulation, or cake_lpr; `admin/prove` provides GNU
            # tools there, since it uses their `sed -i`, `realpath -e`, and
            # `sha256sum`.
            prove = mkDevShell {
              inputsFrom = [ hol-light ];
              packages = [
                aeneas
                pkgs.git
                pkgs.curl
              ]
              ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ cake-lpr ]
              ++ pkgs.lib.optionals isDarwin [
                pkgs.bash
                pkgs.coreutils
                pkgs.findutils
                pkgs.gawk
                pkgs.gnugrep
                pkgs.gnused
                pkgs.gnutar
              ];
            };

            # `just ci` runs `admin/ct-vartime` in it: llvm-objdump, and the
            # standard library of each target it builds rind's rlib for.
            ct-vartime = mkDevShell {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "llvm-tools" ];
                  # The triple of each target admin/ct-vartime-targets.txt lists,
                  # without its `+backend` suffix, each once.
                  targets =
                    let
                      lines = pkgs.lib.splitString "\n" (builtins.readFile ./admin/ct-vartime-targets.txt);
                      entries = map pkgs.lib.trim (
                        builtins.filter (line: line != "" && !(pkgs.lib.hasPrefix "#" line)) (map pkgs.lib.trim lines)
                      );
                    in
                    pkgs.lib.unique (map (entry: builtins.head (pkgs.lib.splitString "+" entry)) entries);
                })
                pkgs.python3
              ];
            };
          }
          # Linux only, since valgrind and qemu-user need a Linux host.
          // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
            # `admin/prove vg` and the prove workflow's `vg` jobs run in it:
            # the Rust that compiles VG's naked functions and rind's, with the
            # targets the bytes check reads; nixpkgs' LLVM, whose `llvm-mc`
            # assembles VG's text with an assembler other than rustc's; elan,
            # for the Lean that `proofs/lean-toolchain` names, which builds
            # VG's models; and the emulator that runs the instructions this
            # CPU lacks: Intel SDE on x86_64, qemu-aarch64 on aarch64; and
            # cake_lpr, for the pilot's `bv_decide` certificates.
            # On x86_64 GNU time reports peak RSS for the VG job.
            vg = mkDevShell {
              packages = [
                cake-lpr
                (rust-stable.minimal.override {
                  extensions = [ "llvm-tools" ];
                  targets = [
                    "x86_64-unknown-linux-gnu"
                    "aarch64-unknown-linux-gnu"
                  ];
                })
                pkgs.llvmPackages_21.llvm
                pkgs.elan
                pkgs.git
                pkgs.curl
                pkgs.python3
                pkgs.flock
              ]
              ++ pkgs.lib.optionals (system == "x86_64-linux") [
                sde
                pkgs.time
              ]
              ++ pkgs.lib.optionals (system == "aarch64-linux") [ pkgs.qemu-user ];

              shellHook = pkgs.lib.optionalString (system == "x86_64-linux") sde-certs;
            };

            # `admin/ctgrind` and the ctgrind workflow run in it. A separate
            # shell keeps Valgrind's headers on the ctgrind path.
            ctgrind = mkDevShell {
              packages = [
                rust-stable.minimal
                pkgs.valgrind
                pkgs.cargo-nextest
                # crabgrind finds valgrind's headers through it.
                pkgs.pkg-config
              ];

              env.LIBCLANG_PATH = "${pkgs.llvmPackages.libclang.lib}/lib";
            };

            # `just wasm` runs the portable backend's tests on wasm32-wasip2
            # in it, under wasmtime. The toolchain is the default shell's,
            # which already carries the target.
            # `just wasm` runs in it: wasmtime for WASI, and for the browser's
            # target wasm-bindgen's test runner in Node. The runner must be
            # the one wasm-bindgen release Cargo.lock pins.
            wasm =
              let
                lock = builtins.fromTOML (builtins.readFile ./Cargo.lock);
                pinned = builtins.filter (p: p.name == "wasm-bindgen") lock.package;
                wasm-bindgen =
                  if builtins.length pinned == 1 then
                    builtins.head pinned
                  else
                    throw "Cargo.lock pins ${toString (builtins.length pinned)} wasm-bindgen releases; the wasm shell's test runner must match exactly one";
              in
              mkDevShell {
                packages = [
                  rust-toolchain
                  pkgs.wasmtime
                  pkgs."wasm-bindgen-cli_${builtins.replaceStrings [ "." ] [ "_" ] wasm-bindgen.version}"
                  pkgs.nodejs
                  pkgs.cargo-nextest
                  # sh/wasm.sh reads the wasm adapters from sh/crates.sh, which uses jq.
                  pkgs.jq
                ];
              };

            # `just miri` and the miri workflow run in it: Charon's nightly,
            # which already carries Miri, rather than a second nightly.
            miri = mkDevShell {
              packages = [
                rust-charon
                pkgs.cargo-nextest
              ];
            };

            # `admin/regenerate` and the regenerate workflow run in it. A
            # separate shell because the aarch64 cross compiler, for its cpp,
            # adds about 500 MB.
            regenerate = mkDevShell {
              packages = [
                (rust-stable.minimal.override { extensions = [ "rustfmt" ]; })
                pkgs.git
                pkgs.python3
                # OpenSSL's perlasm.
                pkgs.perl
                debian-cross-tools
              ];
            };

            # `just armv7` enters it to lint and test the armv7 build under
            # qemu. A separate shell because the ARM C toolchain, qemu-user,
            # and the armv7 standard libraries add about 700 MB, which every
            # other CI job would download.
            armv7 = mkDevShell armv7-shell;

            # `just qemu aarch64` tests the aarch64 build under qemu in it, and
            # `just ci`'s cross module lints rind's tests for aarch64 in it,
            # where the aws-lc-rs dev-dependency needs an aarch64 C compiler.
            aarch64 = qemu-shell {
              target = "aarch64-unknown-linux-gnu";
              cross = pkgs.pkgsCross.aarch64-multiplatform;
            };

            # `just qemu s390x` tests the portable backend on big-endian
            # s390x in it.
            s390x = qemu-shell portable.s390x;
            ctgrind-s390x = ctgrind-shell portable.s390x;

            ctgrind-armv6 = ctgrind-shell {
              target = "arm-unknown-linux-gnueabihf";
              cross = pkgs.pkgsCross.armv7l-hf-multiplatform;
            };
            ctgrind-i686 = ctgrind-shell portable.i686;

            # `just qemu riscv64` tests the portable backend on riscv64gc
            # Linux in it.
            riscv64 = qemu-shell portable.riscv64;
            ctgrind-riscv64 = ctgrind-shell portable.riscv64;

            # `admin/ct-binsec` runs in it: the release tests under gdb, which
            # dumps each at its region, and BINSEC on the dump.
            binsec = mkDevShell {
              packages = [
                rust-stable.minimal
                binsec
                pkgs.gdb
                pkgs.python3
              ];
            };

            # `admin/ct-qemu` traces the armv7 tests in it, through the qemu
            # plugin it adds to the `armv7` shell.
            ct-qemu = mkDevShell (
              armv7-shell
              // {
                packages = armv7-shell.packages ++ [ pkgs.python3 ];
                env = armv7-shell.env // {
                  RIND_CT_QEMU_PLUGIN = "${ct-qemu-plugin}/lib/ct-qemu-plugin.so";
                };
              }
            );

            # `admin/ct-qemu --target aarch64-unknown-linux-gnu` traces the
            # aarch64 tests in it on an aarch64 host, which builds them
            # natively, so it needs none of the armv7 toolchain.
            ct-qemu-aarch64 = mkDevShell {
              packages = [
                rust-stable.minimal
                pkgs.qemu-user
                pkgs.python3
              ];
              env.RIND_CT_QEMU_PLUGIN = "${ct-qemu-plugin}/lib/ct-qemu-plugin.so";
            };

            # `admin/ct-qemu --target loongarch64-unknown-linux-gnu` traces
            # the portable backend's tests in it, under qemu-loongarch64:
            # valgrind has no LoongArch port (UPSTREAM.md, "Valgrind has no
            # LoongArch port").
            ct-qemu-loongarch64 =
              let
                base = qemu-shell-attrs {
                  target = "loongarch64-unknown-linux-gnu";
                  cross = pkgs.pkgsCross.loongarch64-linux;
                };
              in
              mkDevShell (
                base
                // {
                  packages = base.packages ++ [
                    pkgs.qemu-user
                    pkgs.python3
                    # admin/ct-qemu runs qemu under setarch.
                    pkgs.util-linux
                  ];
                  env = base.env // {
                    RIND_CT_QEMU_PLUGIN = "${ct-qemu-plugin}/lib/ct-qemu-plugin.so";
                  };
                }
              );
          }
          # `x86-cpu.yml` and `admin/x86-cpu sde-scan` run the tests and
          # `rind-cpuid` under `sde` in it, and `admin/ct-sde` traces them.
          # SDE runs only on x86_64.
          // pkgs.lib.optionalAttrs (system == "x86_64-linux") {
            # The ESP toolchain ships x86_64 Linux binaries. The dispatcher
            # skips quest.toml's `esp32s3-poly1305` on other hosts. The x86_64
            # merge-queue Build job and weekly esp32s3-poly1305 workflow use
            # this shell for the pinned toolchain and Python.
            esp32s3 = mkDevShell {
              packages = [ pkgs.python3 ];
              # admin/esp32s3-poly1305 finds the toolchain by these variables.
              env = {
                RIND_ESP_RUSTC = "${esp-rust}/bin/rustc";
                RIND_ESP_CARGO = "${esp-rust}/bin/cargo";
                RIND_XTENSA_BIN = "${esp-xtensa}/bin";
              };
            };

            # The daily kani workflow uses the x86_64 Linux release bundle.
            # `cargo kani` needs the bundle's nightly Cargo on PATH before
            # the `cargo-kani` wrapper adds it.
            kani = mkDevShell {
              packages = [
                rust-kani
                kani
              ];
            };

            sde = mkDevShell {
              packages = with pkgs; [
                rust-stable.minimal
                # aws-lc-rs and the OpenSSL benchmarks build C.
                cmake
                pkg-config
                openssl
                python3
                sde
              ];
              env.RIND_CT_SDE = "${ct-sde}/bin/sde";

              shellHook = sde-certs;
            };

            # The bench workflow's instruction counts, `swole sim` and
            # `swole sim <base>`, which build rind-bench with its C
            # baselines. swole counts on x86_64 Linux only.
            bench = mkDevShell {
              packages = [
                rust-stable.minimal
                swole.packages.${system}.default
                # sh/bench-select.sh lists the bench targets with it.
                pkgs.jq
                # `admin/bench-report names` lists the benchmarks to count.
                pkgs.python3
                pkgs.cmake
                pkgs.pkg-config
                pkgs.openssl
              ];
              # Valgrind hides ADX, which every CPU since Broadwell has, so
              # rind takes its ADX routines anyway, as under `admin/ctgrind`.
              # See UPSTREAM.md, "Valgrind hides ADX from `cpuid`".
              env.VALGRIND_BUG_494162 = "1";
              # swole lists the benchmarks natively, where that forced
              # ADX would fault on a CPU without it, such as Haswell.
              shellHook = ''
                if ! grep -qw adx /proc/cpuinfo; then
                  echo "the bench shell needs a CPU with ADX (Broadwell or later)" >&2
                  exit 1
                fi
              '';
            };
          }
          // msrv-shells;

          packages = {
            # Built on demand for the weekly check and published in the Linux cache.
            nanoda = nanoda;

            # Build with the proof shell's elan toolchain, matching leanexport.
            con-leche-src = pkgs.fetchFromGitHub {
              owner = "leanprover";
              repo = "con-leche";
              rev = "442df7edad19516790536bd8b7d495c2ad08b884";
              hash = "sha256-ZC5f9dI+Ep48QAKdveeXaKZPLffDDYW3G1sPT/SHO9g=";
            };

            # The swole the bench shell counts with, which times anywhere: the
            # weekly bench's native rows and `admin/bench-report` build it.
            swole = swole.packages.${system}.default;
          }
          # In the prove shell, so the Linux cache publishes it with that shell.
          // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
            inherit cake-lpr;
          };

          formatter = pkgs.nixfmt-tree;
        }
      );
}
