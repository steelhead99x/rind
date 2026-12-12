# m1: MoQ coverage

## Goal

rind carries everything [MoQ](https://github.com/moq-dev/moq) needs to take
all its cryptography from rind, on every target MoQ releases, and MoQ switched
in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250).
Its last open question, which AES-GCM tier Zen 2 runs, waits on an outside
measurement in [m3](/quest/m3/quic-path.md) (maintainer, 2026-11-09: ✅ m3;
rejected: keep it here, where it held m1 open).
The Bun half was dropped on 2026-11-11 (maintainer, /quest-unblock): rind
files no upstream PRs to get itself adopted.
m1 also holds the agent hosts' smaller costs that slow every proof task
(maintainer, 2026-11-12).
m1 also holds the post-quantum hybrid KEMs and their proofs, so key exchange
stays secure if 256-bit elliptic curves fall, as
[the NSA's advisory](https://words.filippo.io/nsa-advisory/) suggests they may
(maintainer, 2026-12-02), and [cnsa2-announce](/quest/m1/cnsa2-announce.md)
(moved from `m4/pq` once its ML-KEM-1024 and ML-DSA-87 proof prerequisites
landed; maintainer, 2026-12-06, `/quest-import`). MLKEM768-P256 and
MLKEM1024-P384 have landed.
Quests a claim holds cannot move, and an m1 quest cannot require an m4 one,
so `m4/verified/`'s `xwing-tiers` stays in m4 until its two remaining claimed
blockers (`xwing-aarch64` and `mlkem-portable`; this fork finished `mlkem-vg`)
merge
([move-pq-hybrids-to-m1](/quest/m1/move-pq-hybrids-to-m1.md)).
