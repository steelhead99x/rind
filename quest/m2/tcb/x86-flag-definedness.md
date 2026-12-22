# [L] Check x86_64 flag definedness against upstream HOL Light

## Goal

Fail `admin/prove cosim` if Lean defines a flag that upstream s2n-bignum's
HOL Light x86 model leaves undefined or gives a different value. Hardware
cosimulation alone can agree with a particular CPU's choice of an undefined
flag. Split from [x86_64 directed cosimulation](https://github.com/kixel-ai/rind/pull/1868).

## Plan

Decided 2026-12-12 (maintainer, /quest-run): Split the HOL flag check from
directed CPU cosimulation. The CPU check shares one fixed matrix across
VG and rind, crossing pairwise GPR boundaries with all 16 flag inputs
and varying vectors, masks and memory placements on existing encodings.
It tries unaligned addresses even for aligned forms, skips and counts
model faults once and requires runnable cases in every block. It caps
images for the stream size and 90-minute job, without synthetic aliases,
exhaustive masking modes or per-instruction reports.

For HOL, compare register forms of mnemonics in both the Lean models
(VG plus rind) and upstream HOL Light. Derive the upstream list from
`admin/upstream s2n-bignum` to exclude rind's fork additions.

- Have `vg-cosim` write a small fixed set per shared mnemonic and width,
  including shifts by 0, 1 and more than 1, `imul` and `mul` with and without
  overflow, and zero and nonzero inputs to bit scans such as `bsf`.
- Replay the same inputs and encodings with a HOL driver in the `cosim` job
  under a time cap. Check every flag Lean defines for both definedness and
  equality in HOL. Fail on missing cases, mismatches or timeout.
- Record the scope of the check in the instruction-model ledger.
