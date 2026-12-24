# Deeper TCB hardening, Rust panic freedom, and spec grounding

## Goal

Finish machine-checking hostile-input Rust panic-freedom across public parsers and translated clippy panic-expects (backing Rind's `✓` functional-correctness + Rust panic-freedom guarantee) and prove Rind-authored specs equal to publicly maintained upstream specs with named human reviewers ([spec-grounding](/quest/m2/tcb/spec-grounding/README.md)), continuing from [m1/foundations](/quest/m1/foundations/README.md).

## Plan

Split out of [verified](/quest/m2/verified/README.md) on 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ keep deeper TCB hardening in its own sibling epic (originally `m4/tcb`, moved to `m2/tcb` on 2026-12-11) so [correctness-announcement](/quest/m2/correctness-announcement.md) gates on hot-tier proof completeness and public hostile-input panic-freedom ([parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md)) rather than multi-`[XL]` TCB research or external upstream waits (rejected: keeping all TCB epics inside `verified/`). Drop-glue binary verification was retargeted off unaudited `RindIsa` onto audited Sail/Kraken and moved to [m4/drop-glue-sail-kraken](/quest/m4/drop-glue-sail-kraken.md) on 2026-12-22.
