# [XS] Plain cargo vet passes, so imported audits can be refreshed

## Goal

Plain `cargo vet`, which fetches the imported audits and new publishers into `supply-chain/imports.lock`, passes on main, because `supply-chain/config.toml` gives every non-crates.io package whose name is published on crates.io the `audit-as-crates-io` entry vet asks for. Today only `cargo vet --locked` passes, so the refresh CONTRIBUTING.md describes for a dependency bump no audit covers is blocked. Non-goals: moving rind-bench's git dependencies to their crates.io releases, and a CI guard against the next such package.

## Plan

Found by [kixel-ai/rind#1290](https://github.com/kixel-ai/rind/pull/1290) (its `## Follow-ups`), which named four crates. No single PR caused it: vet asks once a crates.io release takes a name that rind builds from a path or git, and `--locked` (`just ci`'s mode) never queries crates.io, so it cannot see the clash. Each clash began with a crates.io release, not a commit (first releases: rind-rcgen 2026-10-31, verified-garbage's crates 2026-11-28, rind-openmls 2026-11-29, swole's 2026-11-30).

Checked on main at `7404e3a9` with `nix develop --command cargo vet` (exit 255): vet asks for twelve packages, not four.

- rind-openmls 0.6.0 and rind-rcgen 0.14.4: rind's own workspace adapters, published from this repository by `kixelated`. Each already has a `[policy.*]` table; add `audit-as-crates-io = false`, as rind-rustls, rind-ring and the other published adapters have.
- swole and swole-macros (git `b031d30e`, kixel-ai/swole): crates.io has 0.1.0 from `kixelated`.
- verified-garbage, verified-garbage-cpu, and verified-garbage-asm-{aarch64,arm,powerpc64le,riscv64,x86,x86_64} (git `0aa40d6c`, pyca/verified-garbage): crates.io has 0.1.0 of each from pyca's maintainers, tagged `v/0.1.0` at `d5c36f88`, 1159 commits past the pin.

`false` is right for all twelve: none is the crates.io release vet matched it to. The adapters are the workspace code itself. The git packages are 0.0.0 builds of other commits, used only by rind-bench, whose policy sets `criteria = []`, so `true` would demand audits of 0.0.0 versions that describe no published code, for a crate that ships nowhere. The other git dependencies have no crates.io namesake, so vet doesn't ask about them.

Add a new `[policy.<name>]` table with only `audit-as-crates-io = false` for each git package, by bare name: a trial on `7404e3a9` with these twelve entries passed (`Vetting Succeeded (601 fully audited, 6 partially audited, 33 exempted)`) and left `imports.lock` unchanged, so version- or revision-qualified keys aren't needed and the entries survive [vg-repin](/quest/m2/vg-repin.md)'s re-pin and any swole bump. Run `cargo vet fmt` so the tables stay sorted, then confirm `cargo vet` and `cargo vet --locked` both pass. vet rewrites `config.toml` without its comments, so no comment there can explain these tables. In the same change, fix `rind-bench/Cargo.toml`'s verified-garbage comment, which says it "is not on crates.io": it is pinned by commit because it must match `admin/import-vg`'s `REV`. That comment and swole's are what explain the entries.

No guard against recurrence: the next newly published adapter or newly published git dependency name trips plain `cargo vet` with an error that names each package, and the fix is one line; a `just ci` check would cost more than it saves.

Moving swole (whose rind-bench comment says it stays on git "until its first release") or verified-garbage to crates.io means deleting their entries in the same change, but each pin moves with other pins (the runner flake.lock, `admin/import-vg`'s `REV`), so that work belongs to those pins' owners, not here.

## Related

- [upstream-updates](/quest/m2/upstream-updates.md) - its crate bumps refresh imports with plain `cargo vet`
- [vg-repin](/quest/m2/vg-repin.md) - moves the verified-garbage pin; bare-name entries survive it
