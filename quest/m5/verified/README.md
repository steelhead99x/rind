# Every cold tier is proven

## Goal

Every operation rind exports earns `benchmarks/verified.toml`'s strict ✓ on the tiers few machines run: armv7, the legacy hashes, and x86_64 and aarch64 without AES or SHA hardware.

## Plan

Moved from [the m4 verified epic](/quest/m4/verified/README.md) with the maintainer on 2026-11-09, so the hot tiers' proofs rank ahead of these. That epic's rules hold here: prove the code rind runs under [the m4 epic's composition rule](/quest/m4/verified/README.md#composition-rule). New assembly proofs go in Lean on pyca/verified-garbage's models (maintainer, 2026-11-18; the trial, [kixel-ai/rind#912](https://github.com/kixel-ai/rind/pull/912), kept no routine in HOL Light), and rind's existing HOL Light proofs [are ported](/quest/m5/verified/hol-light-to-lean.md).

Under `AGENTS.md`'s speed rule (maintainer, 2026-11-09: ✅ the fastest source, then its proof; rejected: verified code within about 10% on cold tiers, or everywhere), these tiers run their fastest source unproven until a quest here proves it. A verified source replaces one only where it measures as fast at every size.

Decided 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ unlink `m5/verified/` from requiring [m5/verified-armv7](/quest/m5/verified-armv7/README.md) so non-armv7 cold-tier proofs and x86_64/aarch64 HOL Light porting are not blocked behind armv7 HOL Light work (rejected: keep `m5/verified/` blocked behind `verified-armv7`). The two portable Curve25519 quests keep their direct `Required` links to `baif-dalek-proofs.md`.

## Related

- [armv7 is proven](/quest/m5/verified-armv7/README.md) - armv7's assembly, curves, and Rust proofs
