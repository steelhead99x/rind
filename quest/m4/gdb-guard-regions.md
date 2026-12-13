# [XS] admin/ct-binsec stops lifting thread stacks' guard regions

## Goal

`admin/ct-binsec` dumps its core with the flake's gdb and no `madvise(MADV_GUARD_REMOVE)` call, and BINSEC still finds every thread stack mapped. The `UPSTREAM.md` entry "gdb dumps a guarded thread stack empty" goes.

## Plan

gdb 18.1 fixes it ([sourceware bug 33855](https://sourceware.org/bugzilla/show_bug.cgi?id=33855)). Once the flake's nixpkgs has gdb 18.1 or later, drop the call and its comment in `admin/ct-binsec`, and run one `admin/ct-binsec` harness that runs in a thread on a kernel and glibc that install guard regions to confirm the stack is dumped.

## Waiting

- nixpkgs: gdb 18.1 or later in the flake's nixpkgs (check: `nix eval --raw --inputs-from . nixpkgs#gdb.version` prints 18.1 or later; it was 17.2 on 2026-12-09).
