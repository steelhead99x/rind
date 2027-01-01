# HOL Light proofs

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
<proof>...`, such as `admin/prove hol-light x86_64 sha256_compress_blocks_shaext`, checks only
those proofs and the proofs that load them, and `admin/prove --fast hol-light
<arch>` skips each proof that passed under its current key before. A session,
below, holds every object file, so check a new read with `admin/prove
hol-light` too.

## Axioms generated from HOL Light

`admin/hol-axioms` restates each HOL Light theorem about a routine as a Lean
axiom about its Rust wrapper, in `Rind/<Arch>/Generated/`. Its docstring gives
the rules. `admin/prove bytes`
fails if a committed axiom differs. What this trusts:

- For unmodified upstream s2n-bignum and mlkem-native proofs, the generator
  reads each statement from the pinned upstream proof checked by upstream's CI;
  for Rind's own and forked HOL Light proofs (footnote `⁵`), `admin/prove hol-light`
  replays the proof directly against emitted object bytes.
- The generator reads the theorem and the Rust correctly. The TOML files give its
  vocabulary and it fails on a constant they lack.
- `DROPPED` lists the machine conditions it leaves out, each with its reason. The
  linker and Rust's calling convention must meet them.
- An axiom keeps as a hypothesis any premise the wrapper does not guarantee. Two
  shared `&` arguments may alias, so their separation is one.

`proofs/hol-light/<arch>/statements.json` holds the statements of rind's own
proofs. To refresh it, run `admin/prove hol-light <arch>` for every cited proof,
then copy `.tmp/prove/hol-light/<arch>-statements.json` over it.

## Developing a proof

To develop one of rind's, `sh/subshell.sh hol-light -- admin/prove session
<arch> [<file>]` starts a HOL Light session, on x86_64 Linux, in which a
proof loads as `admin/prove hol-light` compiles it: s2n-bignum's `base.ml` for
`x86_64` or `aarch64` loaded, on the same
load path, in the directory
holding the object code the proofs read. Given a file, such as
`proofs/hol-light/x86_64/sha256_compress_blocks_shaext.ml`, it loads it and exits, failing if
any of it fails; otherwise it reads OCaml from stdin. Loading `base.ml`
takes minutes, so the first session on a set of inputs (HOL Light, DMTCP,
the kernel, and the fork's files) checkpoints it with DMTCP into an image of
about 400 MB in `~/.cache/rind/hol-light/`, which every later session on
those inputs, in any worktree, restores in under a second.

The fork adds what these proofs need to s2n-bignum: specs from s2n-bignum
pull requests not yet merged, the SHA extensions and other instructions an
s2n-bignum pull request adds to the x86 model, rind's own additions to it,
which `x86/proofs/rind_cosim.ml` checks against the CPU with the pull
request's.
`sh/subshell.sh hol-light -- admin/prove cosim` runs that
CPU cosimulation and the Lean-to-HOL comparison below, on an x86_64 CPU with AVX2.
