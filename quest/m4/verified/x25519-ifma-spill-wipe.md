# [L] The AVX-IFMA X25519 ladder drops its stack-spill wipe

## Goal

The converted AVX-IFMA X25519 ladder no longer zeroes its 96-byte spill frame after the loop, and its proof still holds. AGENTS.md's rule to wipe no stack temporaries then has no exception here.

## Plan

Planned with the maintainer on 2026-12-04 (`/quest-run`, on [kixel-ai/rind#1305](https://github.com/kixel-ai/rind/pull/1305)): ✅ #1305 keeps the wipe its proof depends on, and this quest removes it later (rejected: dropping the wipe in #1305).

- The converter in #1305 zeroes the ladder's 96-byte spill frame after the loop with one `vpxor` and three ymm stores per X25519 call. All three of #1305's reviewers flagged the wipe as contrary to AGENTS.md. The stores cost nothing measurable, so removing them is about the rule, not about speed.
- The proof needs the wipe because `lea 96(%rsp), %rsp` frees the frame right after the loop, and `AvxIfma/Sim.lean`'s `Rel.leave` then requires both machines' memory to agree (`Rel.wiped_zero`), after which the `invert` call and the exchange's closing scrub run on that same stack. Dropping the wipe means the freed frame stays a region where the two machines disagree. Extend the simulation so the proof shows every later instruction and callee, starting with `invert`, writes those bytes before reading them (VG's theorems over arbitrary memory below `rsp` may give this), rather than weakening the invariant only at `ret`.
- Scope: `admin/avx-ifma/convert.py` (the wipe and its "both machines' stacks equal" comment), the generated `proofs/verified-garbage/AvxIfma/Plan.lean` (`planWipe`), `Progs.lean`'s wipe block, `Check.lean`'s `wiped`, `Rel.lean`'s `Mode.post`, and `Sim.lean`, then the regenerated assembly.
- If the proof extension costs more than it is worth, end the quest by recording a narrow exception in AGENTS.md for a wipe a rind proof needs, or by deleting the quest, as the maintainer picks.

## Waiting

- kixel-ai/rind#1305: lands the AVX-IFMA converter and the proof this quest changes, then deletes its quest, so this quest links no blocker; delete this item once `gh pr view 1305` shows it merged
