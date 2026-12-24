# [M] Generate readable per-✓ audit pages on the website

## Goal

Every `✓` entry on `rind.kixel.me` has a dedicated, auto-generated audit page linked directly from its `/verified` cell and `/rigor` that lets a skeptical reader verify the entire trust boundary in one place: the plain-English claim (e.g., RFC 7748 X25519 or FIPS 202 SHA-3, without leaking internal `cpuX25519Base` / AVX-512 IFMA dispatch options), the exact target theorem statement (fixing broken `proofs/Rind/X86_64/` links for `sed`-generated aarch64/portable proofs), the full verbatim Lean text of every `HUMAN_REVIEWED_FOUNDATIONS` item it rests on across all seven categories (generated HOL axioms, transliterated specs, `Core.lean`/dispatch shims, tiny specs, API policies, routine contracts, and minimal ABI rules—with LOC count, reviewer, review date, content hash, and upstream pin link), the upstream foundations it trusts, and the last passing full-replay commit SHA.

Non-goals: hand-maintaining audit pages (everything must be generated from `admin/bench-report --site`, `HUMAN_REVIEWED_FOUNDATIONS`, and compiled Lean evidence), or publishing pages for `?` / `◐` entries.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ generate a dedicated readable audit page per `✓` entry showing verbatim reviewed declarations, plain claims, exact target theorems, and passing replay SHA instead of linking only an opaque JSON axiom name list or `X86_64` template files (rejected: showing reviewed axioms only in one shared `/rigor#axioms` list).

- **Export per-`✓` audit data from `admin/bench-report render --site`:**
  - For each `status = "full"` rind entry, emit:
    - Plain-English claim (what standard/property is proved and what is out of scope, explicitly noting functional correctness + Rust panic-freedom).
    - Exact target theorem signature(s) as checked by Lean on that architecture (avoiding misleading links to `proofs/Rind/X86_64/` template files when the proof is a `sed`-generated `Aarch64` or `Portable` module; add clean wrapper theorem statements where needed so e.g. aarch64 X25519 states RFC 7748 directly without `CurveIfma` / `cpuX25519Base` noise).
    - Full verbatim Lean source text of every `HUMAN_REVIEWED_FOUNDATIONS` item in the entry's transitive statement/axiom closure, with category, LOC count, reviewer (`@kixelated`), review date, content hash, and pinned upstream URL.
    - Exact list of upstream foundations used (with owner, pin, and review evidence) and the last passing full-replay commit SHA + HOL Light replay status.
- **Render per-`✓` pages in `site/`:**
  - Add an Astro route (e.g., `/verified/<slug>` and its `.md` twin via `site/src/pages/[...twin].md.ts`) rendering one clean, scannable audit page per `✓` entry, and link every `✓` cell on `/verified` directly to its audit page.
  - Summarize the total human-reviewed LOC per `✓` at the top of the page so readers can immediately see how tiny the human-reviewed TCB is.
  - Add site tests in `site/src/lib/verified.test.ts` verifying every `✓` entry renders its verbatim reviewed declarations, non-empty reviewer/hash metadata, and target-accurate theorem link (rejecting `X86_64/` links on non-x86_64 `✓` entries).

## Required

- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - supplies the replay commit SHA and stale/demotion metadata shown on each page

## Related

- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - populates the first signed entries displayed on these pages
