{
  description = "rind - fast, formally verified cryptography for MoQ";

  nixConfig = {
    extra-substituters = [ "https://nix.kixel.quest" ];
    extra-trusted-public-keys = [ "nix.kixel.quest-2:VxG5pPqlpBKsAoH+pudaBvTehL5DRBbkMtblKZnK8qY=" ];
  };

  inputs = {
    # quest's nixpkgs, so every repository's dev shell gets the same C compiler and mbx
    # shares build scripts, proc-macros, and the crates built on them across repositories.
    nixpkgs.follows = "quest/nixpkgs";
    flake-utils.url = "github:numtide/flake-utils";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # The quest CLI, which also serves the quest guide and skills the stubs in
    # .claude/skills call. Bump the rev to upgrade them.
    quest = {
      url = "github:kixel-ai/quest";
      inputs.flake-utils.follows = "flake-utils";
    };
    # swole, which runs rind-bench's benchmarks: it counts the weekly bench's
    # instructions under the Valgrind its own nixpkgs pins, and times the
    # native rows and the benchmark report's hosts. Bumping the rev can move
    # every count, and a new Valgrind starts new series: keep its nixpkgs, not
    # ours. rind-bench/Cargo.toml pins its `swole` harness: move both together.
    swole.url = "github:kixel-ai/swole/123c9e7f25515c13e8a911a6f2648db0c7ef8a64";
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      rust-overlay,
      quest,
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
              "aarch64-unknown-none-softfloat"
              "armv7a-none-eabi"
              "armv7r-none-eabihf"
              "x86_64-unknown-none"
              # Microcontrollers: M-profile (Thumb only), two without compare-and-swap.
              "riscv32imc-unknown-none-elf"
              "thumbv6m-none-eabi"
              "thumbv7em-none-eabihf"
            ];
          };

          quest-cli = quest.packages.${system}.default;

          # admin/ scripts, and `sh/python.sh test`, which `admin/coverage`
          # also runs.
          python-shell = {
            packages = [
              # pyrind's tests and benchmarks check it against
              # pyca/cryptography, and its type stubs with mypy's stubtest.
              # pytest runs pyjwt's and joserfc's suites against
              # pyrind-cryptography.
              (pkgs.python3.withPackages (ps: [
                ps.cryptography
                ps.mypy
                ps.pytest
              ]))
              # Builds pyrind (rind-python).
              pkgs.maturin
              pkgs.jq
            ];
            # The releases whose test suites `sh/python.sh test` runs against
            # pyrind-cryptography, pinned with nixpkgs.
            env = {
              PYJWT_SRC = pkgs.python3Packages.pyjwt.src;
              JOSERFC_SRC = pkgs.python3Packages.joserfc.src;
            };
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
          # where the host can, as x86_64 runs i686. `cross` is the nixpkgs
          # cross set whose C toolchain the tests' aws-lc-rs dev-dependency
          # builds with; rind itself needs none. `cpu`, if set, is the core
          # qemu emulates, so it traps any newer instruction. `rustflags`, if
          # set, is passed to every build for `target`, its doctests included.
          qemu-shell =
            {
              target,
              cross,
              cpu ? null,
              rustflags ? null,
            }:
            let
              cc = cross.stdenv.cc;
              prefix = "${cc}/bin/${cc.targetPrefix}";
              var = pkgs.lib.toUpper (builtins.replaceStrings [ "-" ] [ "_" ] target);
              lower = builtins.replaceStrings [ "-" ] [ "_" ] target;
              native = pkgs.stdenv.hostPlatform.canExecute cross.stdenv.hostPlatform;
            in
            mkDevShell {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "clippy" ];
                  targets = [ target ];
                })
                cc
                pkgs.cargo-nextest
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
              }
              // pkgs.lib.optionalAttrs (cpu != null) { QEMU_CPU = cpu; }
              // pkgs.lib.optionalAttrs (rustflags != null) {
                "CARGO_TARGET_${var}_RUSTFLAGS" = rustflags;
                # Cargo hands rustdoc, which links the doctests, only these.
                RUSTDOCFLAGS = rustflags;
              };
            };

          # aws-lc's ACVP client, of the aws-lc release nixpkgs pins. Its
          # `-json` mode answers vector sets offline through a module wrapper,
          # as `rind-acvp`'s tests run it on rind's FIPS module.
          acvptool = pkgs.buildGoModule {
            pname = "acvptool";
            inherit (pkgs.aws-lc) version src;
            subPackages = [ "util/fipstools/acvp/acvptool" ];
            vendorHash = "sha256-495bUr3Cuo7kuhuNLMVhrVg9NXTAXyFmnXRmBrCHovA=";
            # It forwards ML-DSA's `externalMu` from external-interface groups
            # too, which a wrapper then reads as the internal interface.
            # See UPSTREAM.md, "acvptool sends ML-DSA's externalMu for the
            # external interface".
            postPatch = ''
              file=util/fipstools/acvp/acvptool/subprocess/ml_dsa.go
              substituteInPlace $file --replace-fail \
                'boolToBytes(group.ExternalMu))' \
                'boolToBytes(internalOnly(group.SignatureInterface, group.ExternalMu)))'
              cat >>$file <<'EOF'

              // internalOnly is externalMu for the internal interface, the only
              // one it applies to, and absent for the external one.
              func internalOnly(signatureInterface string, externalMu *bool) *bool {
              	if !strings.EqualFold(signatureInterface, "internal") {
              		return nil
              	}
              	return externalMu
              }
              EOF
            '';
          };

          # The tracer `admin/ct-qemu` loads into qemu-arm or qemu-aarch64,
          # built against the plugin API of the qemu-user its shells run.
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

          # The plugin `admin/dit-qemu` loads into qemu-aarch64 to read
          # PSTATE.DIT at every instruction, built like the tracer above.
          dit-qemu-plugin = pkgs.stdenv.mkDerivation {
            name = "dit-qemu-plugin";
            src = ./admin/dit-qemu-plugin.c;
            dontUnpack = true;
            nativeBuildInputs = [ pkgs.pkg-config ];
            buildInputs = [ pkgs.glib ];
            buildPhase = ''
              $CC -O2 -shared -fPIC -Wall -Werror -I${pkgs.qemu-user}/include \
                $(pkg-config --cflags glib-2.0) -o dit-qemu-plugin.so $src
            '';
            installPhase = "install -D dit-qemu-plugin.so $out/lib/dit-qemu-plugin.so";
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
          sde = pkgs.buildFHSEnv {
            name = "sde";
            runScript = "${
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

          # The nightly a Charon's driver links against, given its
          # `rust-toolchain`'s date.
          mk-rust-charon =
            date:
            pkgs.rust-bin.nightly.${date}.minimal.override {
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
          rust-charon = mk-rust-charon "2026-11-25";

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
          darwin-install = rust: ''
            cp -r libs $out/bin/libs
            wrapProgram $out/bin/charon --set DYLD_FALLBACK_LIBRARY_PATH ${rust}/lib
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
                installPhase = old.installPhase + darwin-install rust-charon;
              })
            else
              aeneas-linux;

          # The ESP32-S3 toolchain the board image builds with, which
          # `devShells.esp32s3` holds for admin/esp32s3-poly1305 and
          # admin/esp32s3-sha256-layout: esp-rs's rustc 1.97.0.0 (8ea53bcd7)
          # with its cargo, host std, and the rust-src `-Z build-std` compiles
          # core from, and Espressif's xtensa-esp-elf binutils and gcc. Both
          # ship x86_64 Linux binaries, patched here to Nix's loader. Bump
          # the versions and the three hashes together.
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

          # HOL Light at the commit s2n-bignum's CI checks the fork's base
          # with, `HOLLIGHT_COMMIT` in its
          # `.github/actions/setup-hol-light/action.yml`: the
          # fork's GHASH and POLYVAL specs need the algebra libraries it
          # revamped, `Library/finite_fields.ml` among them, which nixpkgs'
          # older commit lacks.
          hol-light-pkg = pkgs.hol_light.overrideAttrs (old: {
            version = "0-unstable-2026-11-24";
            src = pkgs.fetchFromGitHub {
              owner = "jrh13";
              repo = "hol-light";
              rev = "096417cac706ff0818f739bbc19f2ed499e43283";
              hash = "sha256-IWcFxgQPeoPd5nr+u+KNYA0RMlKm3aVjy9HmOYh6IT0=";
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

          # The Charon and Aeneas that Beneficial AI Foundation's Lean proofs
          # of curve25519-dalek translate it with, the tag their
          # `curve25519-dalek/lean/AENEAS_VERSION.txt` names at
          # `admin/import-dalek`'s REV, with the nightly its Charon's
          # `rust-toolchain` names. `admin/prove dalek` runs them, from
          # `$DALEK_AENEAS`, to check that the dalek rind builds translates
          # to the code those proofs are about. Bump it with
          # `aeneas-dalek-windows-hash`, from kixel-ai/aeneas's Windows release
          # of the new tag.
          aeneas-dalek-release = "nightly-2026.11.10-0d21a9e";
          # Windows' build of it, as `aeneas-windows-hash` describes.
          aeneas-dalek-windows-hash = "sha256-bXBc3k0ncmUqzKWhLdVN51s0zXyMClP1Ix57H3SLn4U=";
          rust-charon-dalek = mk-rust-charon "2026-09-17";
          aeneas-dalek = aeneas.overrideAttrs (old: {
            version = aeneas-dalek-release;
            src = pkgs.fetchurl {
              url = "https://github.com/AeneasVerif/aeneas/releases/download/${aeneas-dalek-release}/aeneas-${
                aeneas-tarball.${system}.target
              }.tar.gz";
              hash =
                {
                  x86_64-linux = "sha256-n5v1/VJwy4NAdAcrJGiukKTFptUDx2IpOkGakowt9Zs=";
                  aarch64-linux = "sha256-EgRADVVDMHQzbaicKb404sha+A9ukeSiZ6skiJcAoAI=";
                  aarch64-darwin = "sha256-4eH+c3qB6VT5ikslnin49OczZXkRJkg4dODHbGGxUio=";
                }
                .${system};
            };
            buildInputs = pkgs.lib.optionals (!isDarwin) [
              rust-charon-dalek
              pkgs.stdenv.cc.cc.lib
            ];
            # BAIF's translation builds `core` and `alloc` for its own target
            # specs, so it needs no sysroot of rind's.
            installPhase = ''
              install -Dm755 -t $out/bin aeneas charon charon-driver
              wrapProgram $out/bin/charon \
                --set CHARON_TOOLCHAIN_IS_IN_PATH 1 \
                --prefix PATH : ${rust-charon-dalek}/bin
            ''
            + pkgs.lib.optionalString isDarwin (darwin-install rust-charon-dalek);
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
          # member declares itself rather than inheriting rind's, such as
          # rind-openmls's 1.91: `just ci`'s msrv module checks a published
          # one there. Read from the manifests, so a new adapter with its own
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
                  # aws-lc-rs (dev-dependency, the differential-test oracle),
                  # libfuzzer-sys, and the OpenSSL benchmarks build C.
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
                  quest-cli
                  release-plz
                  # rind-acvp's tests answer ACVP's vector sets through it.
                  acvptool
                  # admin/translation-cache-test, which the ledger module runs,
                  # locks as admin/prove does.
                  flock
                ]
                ++ python-shell.packages
                ++ pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isDarwin) [
                  # admin/ctgrind's constant-time checks.
                  valgrind
                ];

              env = python-shell.env // {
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

            # `just ci`'s msrv module builds in it. The workspace's
            # rust-version names a minor release, which resolves to its latest
            # patch, as rustup does. The extra targets let it check rind's other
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
              ]
              ++ python-shell.packages
              # The armv7 compiler stays off PATH, where its setup hook would
              # make it every build's `cc`; the armv7 shell's variables name it
              # by path.
              ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [
                pkgs.qemu-user
                pkgs.util-linux
              ]
              ++ pkgs.lib.optionals (system == "x86_64-linux") [ sde ];

              env = python-shell.env // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux armv7-shell.env;

              shellHook = pkgs.lib.optionalString (system == "x86_64-linux") sde-certs;
            };

            # `just ci` runs `sh/site.sh` in it, which builds site/, the
            # landing page, with Bun, and loads it in headless Chromium. Its own
            # shell, since Chromium would add hundreds of MB to the closure
            # every CI job downloads.
            site =
              assert pkgs.lib.assertMsg
                (
                  (builtins.fromJSON (builtins.readFile ./site/package.json)).packageManager
                  == "bun@${pkgs.bun.version}"
                )
                "Bun pins disagree: site/package.json's packageManager must be bun@${pkgs.bun.version}, the Bun in the pinned nixpkgs, which CI's site job also reads. Update them together.";
              mkDevShell {
                packages = [ pkgs.bun ];
                # Bun.WebView takes this browser over any on $PATH. nixpkgs has
                # no Chromium for Darwin, where Bun finds an installed Chrome.
                env = pkgs.lib.optionalAttrs (!pkgs.stdenv.hostPlatform.isDarwin) {
                  BUN_CHROME_PATH = pkgs.lib.getExe pkgs.chromium;
                };
              };

            # `admin/dit-disasm` runs in it: llvm-objdump, and the standard
            # library of the aarch64 targets whose barrier after setting DIT
            # it reads, Apple's and one that is not.
            dit-disasm = pkgs.mkShell {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "llvm-tools" ];
                  targets = [
                    "aarch64-unknown-linux-gnu"
                    "aarch64-apple-darwin"
                  ];
                })
                pkgs.python3
              ];
            };
            # `admin/prove` and the prove workflow run in it. Lake fetches the
            # Lean toolchain that `proofs/lean-toolchain` names, whose bundled
            # `leantar` reads Mathlib's cache, which nixpkgs' Lean could not.
            # See UPSTREAM.md, "nixpkgs' Lean cannot read Mathlib's cache".
            # On macOS it translates and builds the Lean proofs but runs no
            # HOL Light, `vg`, or cosimulation; `admin/prove` provides GNU
            # tools there, since it uses their `sed -i`, `realpath -e`, and
            # `sha256sum`.
            prove = mkDevShell {
              inputsFrom = [ hol-light ];
              packages = [
                aeneas
                pkgs.elan
                pkgs.git
                pkgs.curl
              ]
              ++ pkgs.lib.optionals isDarwin [
                pkgs.bash
                pkgs.coreutils
                pkgs.findutils
                pkgs.gawk
                pkgs.gnugrep
                pkgs.gnused
                pkgs.gnutar
              ];
              DALEK_AENEAS = "${aeneas-dalek}/bin";
            };

            # `just ci` runs `admin/ct-vartime` in it: llvm-objdump, and the
            # standard library of each target it builds rind's rlib for.
            ct-vartime = mkDevShell {
              packages = [
                (rust-stable.minimal.override {
                  extensions = [ "llvm-tools" ];
                  targets = [
                    "x86_64-unknown-linux-gnu"
                    "aarch64-unknown-linux-gnu"
                    "armv7-unknown-linux-gnueabihf"
                    "arm-unknown-linux-gnueabihf"
                    "thumbv6m-none-eabi"
                    "thumbv7m-none-eabi"
                    "thumbv8m.base-none-eabi"
                    "armv5te-unknown-linux-gnueabi"
                    "riscv32i-unknown-none-elf"
                    "riscv32imac-unknown-none-elf"
                    "riscv64imac-unknown-none-elf"
                    "i686-unknown-linux-gnu"
                    "loongarch64-unknown-linux-gnu"
                    "powerpc-unknown-linux-gnu"
                    "powerpc64-unknown-linux-gnu"
                    "powerpc64le-unknown-linux-gnu"
                    "riscv64gc-unknown-linux-gnu"
                    "s390x-unknown-linux-gnu"
                  ];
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
            # CPU lacks: Intel SDE on x86_64, qemu-aarch64 on aarch64.
            vg = mkDevShell {
              packages = [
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
              ++ pkgs.lib.optionals (system == "x86_64-linux") [ sde ]
              ++ pkgs.lib.optionals (system == "aarch64-linux") [ pkgs.qemu-user ];

              shellHook = pkgs.lib.optionalString (system == "x86_64-linux") sde-certs;
            };

            # `admin/ctgrind` and the ctgrind workflow run in it. A separate
            # shell because crabgrind's bindgen needs libclang, which no other
            # job does.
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

            # build.yml's nightly ACVP job answers ACVP's sets in it, with
            # the large-data hash tests, on x86_64 and aarch64.
            acvp = mkDevShell {
              packages = [
                rust-stable.minimal
                acvptool
                pkgs.cargo-nextest
                # The aws-lc-rs dev-dependency builds C.
                pkgs.cmake
              ];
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

            # `admin/dit-qemu` runs the aarch64 tests in it under qemu's `max`
            # CPU, which has FEAT_DIT, and the plugin that reads PSTATE.DIT at
            # every instruction.
            dit-qemu =
              (qemu-shell {
                target = "aarch64-unknown-linux-gnu";
                cross = pkgs.pkgsCross.aarch64-multiplatform;
                cpu = "max";
              }).overrideAttrs
                (old: {
                  nativeBuildInputs = old.nativeBuildInputs ++ [
                    pkgs.python3
                    pkgs.qemu-user
                  ];
                  RIND_DIT_QEMU_PLUGIN = "${dit-qemu-plugin}/lib/dit-qemu-plugin.so";
                });

            # `just qemu s390x` tests the portable backend on big-endian
            # s390x in it.
            s390x = qemu-shell {
              target = "s390x-unknown-linux-gnu";
              cross = pkgs.pkgsCross.s390x;
            };

            # `just qemu i686` tests the portable backend on 32-bit x86 in it,
            # natively on an x86_64 host.
            i686 = qemu-shell {
              target = "i686-unknown-linux-gnu";
              cross = pkgs.pkgsCross.gnu32;
            };

            # `just qemu riscv64` and `just qemu riscv64-musl` test the
            # portable backend on riscv64gc Linux, glibc and musl, in them.
            riscv64 = qemu-shell {
              target = "riscv64gc-unknown-linux-gnu";
              cross = pkgs.pkgsCross.riscv64;
            };
            riscv64-musl = qemu-shell {
              target = "riscv64gc-unknown-linux-musl";
              cross = pkgs.pkgsCross.riscv64-musl;
            };

            # `just qemu loongarch64` tests the portable backend on
            # loongarch64 Linux in it.
            loongarch64 = qemu-shell {
              target = "loongarch64-unknown-linux-gnu";
              cross = pkgs.pkgsCross.loongarch64-linux;
            };

            # `just qemu armv6` and `just qemu armv6-softfloat` test the
            # portable backend on the ARM1176 of the Raspberry Pi 1 and Zero.
            # Rust builds `arm-unknown-linux-gnueabi` for ARMv6 too, and the
            # ARMv5TE glibc it links against runs there.
            armv6 = qemu-shell {
              target = "arm-unknown-linux-gnueabihf";
              cross = pkgs.pkgsCross.raspberryPi;
              cpu = "arm1176";
            };
            armv6-softfloat = qemu-shell {
              target = "arm-unknown-linux-gnueabi";
              cross = pkgs.pkgsCross.armv5tel-multiplatform;
              cpu = "arm1176";
            };

            # `just qemu powerpc64le`, `just qemu powerpc64`, and `just qemu
            # powerpc` test the portable backend on PowerPC Linux in them,
            # the last two big-endian. Rust's powerpc64 target uses the ELFv1
            # ABI, unlike nixpkgs' default `ppc64`. Rust links both big-endian
            # targets with its own lld, which refuses ELFv1 objects, and on
            # 32-bit PowerPC supports only the Secure PLT: nixpkgs' ppc32 gcc
            # is built without `--enable-secureplt`, so its objects, its
            # `crtbeginS.o` included, use the BSS PLT, which lld links without
            # error into a binary that crashes. GNU ld handles both. gcc obeys
            # the last `-fuse-ld`, so a trailing one picks GNU ld.
            # See UPSTREAM.md, "rust-lld cannot link ELFv1" and "lld links
            # BSS-PLT objects into a crashing ppc32 binary".
            powerpc64le = qemu-shell {
              target = "powerpc64le-unknown-linux-gnu";
              cross = pkgs.pkgsCross.powernv;
            };
            powerpc64 = qemu-shell {
              target = "powerpc64-unknown-linux-gnu";
              cross = pkgs.pkgsCross.ppc64-elfv1;
              rustflags = "-C link-arg=-fuse-ld=bfd";
            };
            powerpc = qemu-shell {
              target = "powerpc-unknown-linux-gnu";
              cross = pkgs.pkgsCross.ppc32;
              rustflags = "-C link-arg=-fuse-ld=bfd";
            };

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
          }
          # `x86-cpu.yml` and `admin/x86-cpu sde-scan` run the tests and
          # `rind-cpuid` under `sde` in it, and `admin/ct-sde` traces them.
          # SDE runs only on x86_64.
          // pkgs.lib.optionalAttrs (system == "x86_64-linux") {
            # admin/esp32s3-poly1305 and admin/esp32s3-sha256-layout run in
            # it, in quest.toml's `esp32s3-poly1305` and the weekly
            # esp32s3-sha256-layout workflow: the esp toolchain above, which
            # they find by these variables, and the Python they run. Its
            # releases are x86_64 Linux builds, so the shell is too.
            esp32s3 = mkDevShell {
              packages = [ pkgs.python3 ];
              env = {
                RIND_ESP_RUSTC = "${esp-rust}/bin/rustc";
                RIND_ESP_CARGO = "${esp-rust}/bin/cargo";
                RIND_XTENSA_BIN = "${esp-xtensa}/bin";
              };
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
                # x86-cpu.yml answers ACVP's sets on Diamond Rapids with it.
                acvptool
                cargo-nextest
                # `admin/ct-sde` runs SDE without ASLR by its `setarch`.
                util-linux
              ];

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

          # The swole the bench shell counts with, which times anywhere: the
          # weekly bench's native rows and `admin/bench-report` build it.
          packages.swole = swole.packages.${system}.default;

          formatter = pkgs.nixfmt-tree;
        }
      );
}
