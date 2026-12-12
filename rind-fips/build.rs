// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Builds the FIPS module, `librind_fips_module.so`, from `module/` with
//! pinned flags, writes its integrity value into it, and links it.
//!
//! The module is a shared library because a Rust library cannot be a
//! boundary: generics and inlining would put the module's code in its
//! caller's. Its flags are pinned so the module is the same whatever builds
//! `rind-fips`: release, `panic = "abort"`, and fat LTO within the module
//! only. The one exception is a plain dev or test build, which only iterates
//! on the module's behavior: it builds the module without LTO, in parallel
//! (see [`Build`]).
//!
//! After linking, this script plays aws-lc's `inject_hash.go`: it finds the
//! module's relocation tables, writes where they are into the module's
//! read-only data, hashes the module as the load-time integrity test will
//! (`module/src/image.rs`), and writes the HMAC into its writable data,
//! which the hash leaves out.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "build/hmac.rs"]
mod hmac;
#[path = "module/src/image.rs"]
#[allow(dead_code)]
mod image;

use image::{Arch, EXPECTED_PLACEHOLDER, Image, LAYOUT_MAGIC, Layout, Rela, Segment};

const MODULE: &str = "librind_fips_module.so";

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let target = env::var("TARGET").unwrap();

    // The module's tested environments are glibc Linux on x86_64 and
    // aarch64, and its boundary is a little-endian ELF64 shared library.
    // Elsewhere, x32 and big-endian aarch64 included, the crate builds empty,
    // so a workspace build or test passes on every host.
    println!("cargo::rustc-check-cfg=cfg(rind_fips_module)");
    let cfg = |name: &str| env::var(format!("CARGO_CFG_TARGET_{name}")).unwrap();
    let arch = match (
        cfg("ARCH").as_str(),
        cfg("OS").as_str(),
        cfg("ENV").as_str(),
        cfg("ENDIAN").as_str(),
        cfg("POINTER_WIDTH").as_str(),
    ) {
        ("x86_64", "linux", "gnu", "little", "64") => Arch::X86_64,
        ("aarch64", "linux", "gnu", "little", "64") => Arch::Aarch64,
        _ => {
            println!(
                "cargo::warning=rind-fips builds its module only for glibc Linux on x86_64 and aarch64, so for {target} it is empty"
            );
            return;
        }
    };
    println!("cargo::rustc-cfg=rind_fips_module");

    // The module's own sources come from its build's dep-info, below; these
    // are what that leaves out: the registry dependencies' versions and the
    // workspace's profiles and lints.
    for path in ["build.rs", "../Cargo.lock", "../Cargo.toml"] {
        println!("cargo::rerun-if-changed={}", manifest.join(path).display());
    }
    // rind reads it at compile time; see `admin/ctgrind`.
    println!("cargo::rerun-if-env-changed=VALGRIND_BUG_494162");
    println!("cargo::rerun-if-env-changed=RIND_FIPS_RELEASE_MODULE");

    let built = build(&manifest, &out, &target);
    watch_sources(&built);
    let mut library = fs::read(&built).unwrap();
    if let Err(error) = inject(&mut library, arch) {
        panic!(
            "cannot write the module's integrity value into {}: {error}",
            built.display()
        );
    }

    let lib = out.join("lib");
    fs::create_dir_all(&lib).unwrap();
    let module = lib.join(MODULE);
    fs::write(&module, &library).unwrap();

    println!("cargo::rustc-link-search=native={}", lib.display());
    println!("cargo::rustc-link-lib=dylib=rind_fips_module");
    // A dependent's build script reads it as `DEP_RIND_FIPS_MODULE_LIB`, as
    // `rind-acvp`'s does to find the module outside cargo.
    println!("cargo::metadata=lib={}", lib.display());
    // Tests find the module to tamper with a copy of it.
    println!("cargo::rustc-env=RIND_FIPS_MODULE={}", module.display());
}

/// How the module's code is optimized.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Build {
    /// The shipped module's flags: `opt-level = 3`, fat LTO, one codegen
    /// unit. A single-threaded link of all of rind, it takes most of half a
    /// minute.
    Shipped,
    /// `opt-level = 1`, no LTO, 16 codegen units, for a plain dev or test
    /// build of `rind-fips` or `rind-acvp`, which checks what the module
    /// does, not the code it ships.
    Fast,
}

impl Build {
    /// The shipped flags under `--release`, for the break build, whose stack
    /// bounds (`module/src/scrub.rs`) measure the shipped code, for
    /// `admin/ctgrind`, which checks the shipped code's timing, and wherever
    /// `RIND_FIPS_RELEASE_MODULE=1`, as in the nightly `just ci --all`.
    fn select(ctgrind: bool) -> Self {
        let release = env::var("PROFILE").unwrap() == "release";
        let breaks = env::var_os("CARGO_FEATURE___BREAK_TESTS").is_some();
        let forced = match env::var("RIND_FIPS_RELEASE_MODULE").as_deref() {
            Ok("1") => true,
            Ok("" | "0") | Err(env::VarError::NotPresent) => false,
            Ok(other) => panic!("RIND_FIPS_RELEASE_MODULE is 0 or 1, not {other:?}"),
            Err(env::VarError::NotUnicode(_)) => panic!("RIND_FIPS_RELEASE_MODULE is 0 or 1"),
        };
        if release || breaks || ctgrind || forced {
            Self::Shipped
        } else {
            Self::Fast
        }
    }
}

/// Builds the module with a cargo of its own, returning the library's path.
fn build(manifest: &Path, out: &Path, target: &str) -> PathBuf {
    let target_dir = out.join("target");
    let mut flags = vec!["--cfg", "rind_fips", "--cfg", "rind_cpu_disable"];
    if env::var_os("CARGO_FEATURE___BREAK_TESTS").is_some() {
        flags.extend(["--cfg", "rind_fips_break"]);
    }
    flags.push(concat!("-Clink-arg=-Wl,-soname,", "librind_fips_module.so"));
    // Under valgrind the module keeps line tables, so ctgrind's suppressions
    // match inlined frames.
    let ctgrind = env::var_os("CARGO_FEATURE___CTGRIND").is_some();
    let debug = if ctgrind { "line-tables-only" } else { "false" };
    // A sanitizer the caller runs, as `sanitizers.yml` does, checks inside
    // the module too. Under cargo fuzz, which sets `--cfg fuzzing`, the module
    // also takes the fuzzer's coverage and checks flags, so
    // `fuzz/fuzzer/fips.rs` sees inside it as it does inside rind.
    let caller = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let caller: Vec<&str> = caller.split('\x1f').collect();
    let fuzzing = caller.windows(2).any(|pair| pair == ["--cfg", "fuzzing"]);
    let forwarded: &[&str] = if fuzzing {
        &[
            "-Zsanitizer",
            "-Cpasses=sancov",
            "-Cllvm-args=-sanitizer-coverage",
            "-Cdebug-assertions",
            "-Coverflow",
        ]
    } else {
        &["-Zsanitizer"]
    };
    // The integrity test reads the module's whole loaded image, globals'
    // redzones included, and AddressSanitizer would register a fuzzer's
    // coverage counters as globals with relocations a shared library cannot
    // take, so it leaves the module's globals unchecked; their heap and stack
    // it still checks.
    if caller.contains(&"-Zsanitizer=address") {
        flags.push("-Cllvm-args=-asan-globals=0");
    }
    flags.extend(
        caller
            .iter()
            .filter(|flag| forwarded.iter().any(|prefix| flag.starts_with(prefix))),
    );
    let mut features = Vec::new();
    if ctgrind {
        features.push("rind/__ctgrind");
    }
    // `rind-acvp`'s build: the deterministic forms of the randomized
    // services, for testing only.
    if env::var_os("CARGO_FEATURE___ACVP").is_some() {
        features.push("acvp");
    }

    let (opt_level, lto, codegen_units) = match Build::select(ctgrind) {
        Build::Shipped => ("3", "fat", "1"),
        Build::Fast => ("1", "off", "16"),
    };

    let mut command = Command::new(env::var_os("CARGO").unwrap());
    command
        .args([
            "build",
            "--release",
            "--locked",
            "--offline",
            "--target",
            target,
        ])
        .arg("--manifest-path")
        .arg(manifest.join("module/Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        // These flags replace any the caller set, which would otherwise
        // reach the module through the environment.
        .env("CARGO_ENCODED_RUSTFLAGS", flags.join("\x1f"))
        .env("CARGO_PROFILE_RELEASE_OPT_LEVEL", opt_level)
        .env("CARGO_PROFILE_RELEASE_PANIC", "abort")
        .env("CARGO_PROFILE_RELEASE_LTO", lto)
        .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", codegen_units)
        .env("CARGO_PROFILE_RELEASE_DEBUG", debug)
        .env("CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS", "false")
        .env("CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS", "false")
        .env("CARGO_PROFILE_RELEASE_INCREMENTAL", "false")
        .env("CARGO_PROFILE_RELEASE_STRIP", "false")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_BUILD_TARGET");
    if !features.is_empty() {
        command.args(["--features", &features.join(",")]);
    }
    // Cargo sets these for this script from the caller's cfgs and features,
    // and sets them again for each nested build script only where they hold
    // there, so one the caller's flags set, such as `rind_portable`, would
    // otherwise reach rind's build script and pick its backend.
    for (name, _) in env::vars_os() {
        let name_str = name.to_string_lossy();
        if name_str.starts_with("CARGO_CFG_") || name_str.starts_with("CARGO_FEATURE_") {
            command.env_remove(&name);
        }
    }
    let status = command
        .status()
        .expect("cannot run cargo to build the module");
    assert!(status.success(), "building the FIPS module failed");
    target_dir.join(target).join("release").join(MODULE)
}

/// Reruns this script when any file the module's build read changes, from
/// the dep-info cargo wrote beside `built`, and when the manifest of any
/// package holding one does. That covers every path dependency, rind's
/// build script and `include_bytes!` inputs among them, with no list to
/// keep in step with the workspace.
fn watch_sources(built: &Path) {
    let dep_info = built.with_extension("d");
    let text = fs::read_to_string(&dep_info)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", dep_info.display()));
    let (_, inputs) = text
        .split_once(": ")
        .unwrap_or_else(|| panic!("{} names no inputs", dep_info.display()));
    let mut manifests = std::collections::BTreeSet::new();
    // Make escapes a space in a path as `\ `; no path holds a NUL.
    let inputs = inputs.trim_end().replace("\\ ", "\0");
    for input in inputs.split([' ', '\n']).filter(|input| !input.is_empty()) {
        let input = PathBuf::from(input.replace('\0', " "));
        println!("cargo::rerun-if-changed={}", input.display());
        if let Some(manifest) = input
            .ancestors()
            .skip(1)
            .map(|dir| dir.join("Cargo.toml"))
            .find(|manifest| manifest.is_file())
        {
            manifests.insert(manifest);
        }
    }
    for manifest in manifests {
        println!("cargo::rerun-if-changed={}", manifest.display());
    }
}

/// The library's program headers, little-endian ELF64 only.
fn segments(file: &[u8]) -> Result<Vec<(Segment, u64)>, &'static str> {
    if file.get(..6) != Some(b"\x7fELF\x02\x01") {
        return Err("not a little-endian ELF64 file");
    }
    let phoff = u64_at(file, 0x20)? as usize;
    let phentsize = u16_at(file, 0x36)? as usize;
    let phnum = u16_at(file, 0x38)? as usize;
    (0..phnum)
        .map(|i| {
            let at = phoff + i * phentsize;
            Ok((
                Segment {
                    kind: u32_at(file, at)?,
                    flags: u32_at(file, at + 4)?,
                    vaddr: u64_at(file, at + 16)?,
                    filesz: u64_at(file, at + 32)?,
                },
                u64_at(file, at + 8)?,
            ))
        })
        .collect()
}

struct File<'a> {
    bytes: &'a [u8],
    segments: &'a [(Segment, u64)],
}

impl File<'_> {
    /// The file offset of virtual address `vaddr`, within a loaded segment's
    /// file bytes.
    fn offset(&self, vaddr: u64) -> Option<usize> {
        self.segments
            .iter()
            .find(|(s, _)| {
                s.kind == image::PT_LOAD && vaddr >= s.vaddr && vaddr - s.vaddr < s.filesz
            })
            .map(|(s, offset)| (offset + vaddr - s.vaddr) as usize)
    }

    /// The loaded segment holding file offset `offset`.
    fn segment_at(&self, offset: usize) -> Option<&Segment> {
        self.segments
            .iter()
            .find(|(s, o)| {
                s.kind == image::PT_LOAD && offset as u64 >= *o && offset as u64 - o < s.filesz
            })
            .map(|(s, _)| s)
    }
}

impl Image for File<'_> {
    fn bytes(&self, vaddr: u64, len: u64) -> &[u8] {
        let at = self
            .offset(vaddr)
            .expect("hashing outside the loaded segments");
        &self.bytes[at..at + len as usize]
    }

    fn relative(&self, rela: &Rela) -> u64 {
        rela.addend as u64
    }
}

/// Writes the layout, then the expected HMAC, into the linked `library`.
fn inject(library: &mut [u8], arch: Arch) -> Result<(), String> {
    let segments = segments(library)?;
    let file = File {
        bytes: library,
        segments: &segments,
    };

    // The dynamic section names the relocation tables.
    let (dynamic, _) = segments
        .iter()
        .find(|(s, _)| s.kind == image::PT_DYNAMIC)
        .ok_or("no dynamic section")?;
    let dynamic_at = file
        .offset(dynamic.vaddr)
        .ok_or("the dynamic section is not loaded")?;
    let mut layout = Layout::default();
    let (mut rela_size, mut jmprel_size) = (0, 0);
    for entry in library[dynamic_at..dynamic_at + dynamic.filesz as usize]
        .as_chunks::<16>()
        .0
    {
        let (tag, value) = (u64_at(entry, 0)?, u64_at(entry, 8)?);
        match tag {
            0 => break,
            // DT_RELA, DT_RELASZ, DT_JMPREL, DT_PLTRELSZ
            7 => layout.rela = value,
            8 => rela_size = value,
            23 => layout.jmprel = value,
            2 => jmprel_size = value,
            // DT_RELAENT
            9 if value != 24 => return Err("relocations are not Elf64_Rela".into()),
            // DT_PLTREL must name DT_RELA.
            20 if value != 7 => return Err("PLT relocations are not Elf64_Rela".into()),
            // DT_REL, DT_RELR: tables the hash does not read.
            17 | 36 => return Err("relocations in a table other than RELA".into()),
            // DT_TEXTREL, or DT_FLAGS with DF_TEXTREL.
            22 => return Err("text relocations".into()),
            30 if value & 4 != 0 => return Err("text relocations".into()),
            _ => {}
        }
    }
    layout.rela_count = rela_size / 24;
    layout.jmprel_count = jmprel_size / 24;

    let mut relas = Vec::new();
    for (table, count) in [
        (layout.rela, layout.rela_count),
        (layout.jmprel, layout.jmprel_count),
    ] {
        for i in 0..count {
            let at = file
                .offset(table + i * 24)
                .ok_or("a relocation table is not loaded")?;
            let rela = Rela {
                offset: u64_at(library, at)?,
                info: u64_at(library, at + 8)?,
                addend: u64_at(library, at + 16)? as i64,
            };
            if image::kind(arch, rela.kind()).is_none() {
                return Err(format!("unexpected relocation type {}", rela.kind()));
            }
            relas.push(rela);
        }
    }

    // The layout goes where the hash covers it, the expected value where it
    // does not.
    let layout_at = find_once(library, &LAYOUT_MAGIC)?;
    let expected_at = find_once(library, &EXPECTED_PLACEHOLDER)?;
    let writable = |at: usize| file.segment_at(at).map(|s| s.flags & image::PF_W != 0);
    if writable(layout_at) != Some(false) {
        return Err("the layout is not in a read-only segment".into());
    }
    if writable(expected_at) != Some(true) {
        return Err("the expected value is not in a writable segment".into());
    }
    let relro = segments
        .iter()
        .find(|(s, _)| s.kind == image::PT_GNU_RELRO)
        .ok_or("no RELRO segment")?;
    if expected_at as u64 >= relro.1 && (expected_at as u64) - relro.1 < relro.0.filesz {
        return Err("the expected value is in the RELRO segment, which is hashed".into());
    }

    let at = layout_at + LAYOUT_MAGIC.len();
    for (i, value) in [
        layout.rela,
        layout.rela_count,
        layout.jmprel,
        layout.jmprel_count,
    ]
    .into_iter()
    .enumerate()
    {
        library[at + 8 * i..at + 8 * (i + 1)].copy_from_slice(&value.to_le_bytes());
    }

    let file = File {
        bytes: library,
        segments: &segments,
    };
    let only_segments: Vec<Segment> = segments.iter().map(|(s, _)| *s).collect();
    let mut context = hmac::HmacSha256::new(&image::HMAC_KEY);
    image::hash(&file, arch, &only_segments, &mut relas, |bytes| {
        context.update(bytes)
    })?;
    let tag = context.finish();
    library[expected_at..expected_at + 32].copy_from_slice(&tag);
    Ok(())
}

/// The offset of `needle`'s only occurrence in `haystack`.
fn find_once(haystack: &[u8], needle: &[u8]) -> Result<usize, String> {
    let mut found = haystack
        .windows(needle.len())
        .enumerate()
        .filter(|(_, w)| *w == needle)
        .map(|(i, _)| i);
    let first = found
        .next()
        .ok_or_else(|| format!("{:?} is missing", String::from_utf8_lossy(needle)))?;
    if found.next().is_some() {
        return Err(format!(
            "{:?} appears twice",
            String::from_utf8_lossy(needle)
        ));
    }
    Ok(first)
}

fn u16_at(bytes: &[u8], at: usize) -> Result<u16, &'static str> {
    Ok(u16::from_le_bytes(
        bytes
            .get(at..at + 2)
            .ok_or("truncated ELF")?
            .try_into()
            .unwrap(),
    ))
}

fn u32_at(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    Ok(u32::from_le_bytes(
        bytes
            .get(at..at + 4)
            .ok_or("truncated ELF")?
            .try_into()
            .unwrap(),
    ))
}

fn u64_at(bytes: &[u8], at: usize) -> Result<u64, &'static str> {
    Ok(u64::from_le_bytes(
        bytes
            .get(at..at + 8)
            .ok_or("truncated ELF")?
            .try_into()
            .unwrap(),
    ))
}
