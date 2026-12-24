## HOL Light proofs

`hol-light/<arch>/` holds rind's own [HOL Light](https://hol-light.github.io/)
proofs of the `asm!` blocks it runs, for routines whose published proofs do
not cover them, on [s2n-bignum](https://github.com/awslabs/s2n-bignum)'s
instruction models, tactics, and specs in rind's fork of it,
`thirdparty/s2n-bignum`, the revision rind's transliteration pins with rind's
changes, which [its `RIND.md`](/thirdparty/s2n-bignum/RIND.md) lists.
Each proof's object code is the block's bytes as rind's release build emits
them, which `admin/prove` extracts as `hol-light/objects.txt` lists, so no
transliteration is trusted: the proof lists the bytes and fails unless the
build's are the same. An axiom in
`Rind/<Arch>/` that restates one of these theorems names the file, whose
revision is rind's commit. `sh/subshell.sh hol-light -- admin/prove
hol-light` checks them, and the s2n-bignum proofs the fork's `RIND.md` lists
as changed, in nixpkgs' HOL Light, each target's base loaded once and its
proofs in parallel, one per CPU. Each proof runs in a directory holding only
the files `objects.txt` says it reads. `admin/prove hol-light <arch>
<proof>...`, such as `admin/prove hol-light armv7 ct_compare_16`, checks only
those proofs and the proofs that load them, and `admin/prove --fast hol-light
<arch>` skips each proof that passed under its current key before. A session,
below, holds every object file, so check a new read with `admin/prove
hol-light` too.

### Replayed upstream proofs

`admin/prove hol-light` also runs the s2n-bignum proof of every upstream
theorem a ✓ in `benchmarks/verified.toml` reaches, so none rests on
upstream's CI alone. `admin/hol_replays.py` finds them through the axioms each
theorem's `#print axioms` guard or `#bv_axioms` pin in
`Rind/<Arch>/Axioms.lean` lists. Each
proof file is one more proof of its target, `upstream_<file>`, over the fork's
files and the objects assembled from its sources. The run translates the
theorem it proved to Lean and fails unless that is the committed axiom.

`benchmarks/hol-replays.json` records each pass, by a digest of the files the
proof read and one of the axiom it proved. `admin/bench-report` refuses a ✓
that reaches an axiom without a record, or whose record the checkout no longer
matches. After adding such a ✓ or changing what its proof reads, run

```sh
sh/subshell.sh hol-light -- admin/prove hol-light aarch64 upstream_bignum_eq
```

which `admin/bench-report` names for each missing record, then copy
`.tmp/prove/hol-light/hol-replays.json` to `benchmarks/`. The record is a
claim until main's `prove` run repeats the proof, which it does whenever a
file the proof reads or the dev shell changes. Only the fork's proofs can run
this way, so a ✓ that reached one of mlkem-native's, as none does, would be
refused.

### Developing a proof

To develop one of rind's, `sh/subshell.sh hol-light -- admin/prove session
<arch> [<file>]` starts a HOL Light session, on Linux, in which a proof
loads as `admin/prove hol-light` compiles it: s2n-bignum's `base.ml` for
`x86_64`, `aarch64`, or `armv7` (the AArch32 model's) loaded, on the same
load path, in the directory
holding the object code the proofs read. Given a file, such as
`proofs/hol-light/armv7/ct_compare_16.ml`, it loads it and exits, failing if
any of it fails; otherwise it reads OCaml from stdin. Loading `base.ml`
takes minutes, so the first session on a set of inputs (HOL Light, DMTCP,
the kernel, and the fork's files) checkpoints it with DMTCP into an image of
about 400 MB in `~/.cache/rind/hol-light/`, which every later session on
those inputs, in any worktree, restores in under a second.

The fork adds what these proofs need to s2n-bignum: specs from s2n-bignum
pull requests not yet merged, rind's own RFC 8439 spec of ChaCha20,
Poly1305, and ChaCha20-Poly1305, `common/chacha20poly1305.ml`, whose
known-answer tests `admin/prove hol-light` runs, the SHA extensions and
other instructions an s2n-bignum pull request adds to the x86 model, rind's
own additions to it, which `x86/proofs/rind_cosim.ml` checks against the CPU
with the pull request's, and `aarch32/`, an AArch32 model of the A32
instructions armv7's assembly runs, which `aarch32/proofs/simulator.ml`
checks against qemu-arm.
`sh/subshell.sh hol-light -- admin/prove cosim` runs both
CPU cosimulations and the Lean-to-HOL comparison below, on an x86_64 CPU with AVX2.
