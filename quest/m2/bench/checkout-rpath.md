# [S] Benchmark binaries embed no checkout path

## Goal

rind's benchmark binaries embed no checkout path, so two checkouts at different paths count the same benchmark with identical `swole sim` counts and labels.

## Plan

Decided 2026-11-29 (maintainer, /quest-plan from kixel-ai/swole's /quest-run): ✅ plan it (rejected: accepting per-checkout counts in rind).

Found while landing [kixel-ai/swole#54](https://github.com/kixel-ai/swole/pull/54), the follow-up to [kixel-ai/swole#52](https://github.com/kixel-ai/swole/pull/52), which unified swole's build flags and remaps the workspace path. rind's counts still move with the checkout path after it, because the bench shell links each benchmark with an RPATH under the checkout. This dev shell setup predates swole; no single PR caused it.

How it gets there: `nix develop` sets `$out` to `<checkout>/outputs/out`, and nixpkgs' stdenv then prepends it to the cc wrapper's link flags in `$stdenv/setup`:

```sh
_addRpathPrefix() {
    if [ "${NIX_NO_SELF_RPATH:-0}" != 1 ]; then
        export NIX_LDFLAGS="-rpath $1/lib ${NIX_LDFLAGS-}"
```

In the `bench` shell (`flake.nix`, `bench = mkDevShell {`) that gives `NIX_LDFLAGS=-rpath <checkout>/outputs/out/lib ...`. A binary linked there carries `RUNPATH [<checkout>/outputs/out/lib:/nix/store/...-glibc-.../lib:...]` (checked 2026-11-29). The string's length moves the binary's layout, and the dynamic loader searches that directory, so Valgrind's counts move with the path.

The fix: set `NIX_NO_SELF_RPATH = "1"` in `mkDevShell`, so every dev shell gets it and nothing is left to configure. No shell installs anything into `outputs/out`, so the self-RPATH points at a directory that never exists. Setting it on the bench shell dropped the checkout entry and kept the store ones (checked 2026-11-29). This beats unsetting `out`/`outputs`, which other stdenv hooks read, and beats stripping the RPATH after linking, which would mean a step after every cargo build.

The RPATH is not the only path in a benchmark binary. `rind-bench/benches/rustls.rs` builds its key fixtures' directory from `env!("CARGO_MANIFEST_DIR")`, an absolute string literal that swole's path remapping leaves alone. Embed the fixtures with `include_bytes!` instead, so the binary holds their contents and no path. Do the same for any other compile-time absolute path the scan below finds.

Verify the change both ways:

- No benchmark executable that `swole sim` builds in the bench shell contains the checkout path (a plain `cargo bench --no-run` skips swole's path remapping, so its DWARF still names the checkout): `grep -c` over each one finds none, and `readelf -d` shows no RUNPATH entry outside `/nix/store`.
- Build and count the same benchmark, such as `nix develop .#bench --command swole sim -- -p rind-bench --bench sha2`, from two checkouts at paths of different lengths. Record in the PR that the counts and labels match exactly.

Count `rustls` the same way, without the rows the weekly bench leaves uncounted (`UNCOUNTED` in `.github/workflows/bench.yml`): its threaded rows count what the scheduler decides, so they differ between any two runs. If they still differ, find what else embeds the path before landing.
