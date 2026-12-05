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
(maintainer, 2026-12-02). Quests a claim holds cannot move, and an m1 quest
cannot require an m4 one, so these stay in m4 until their blockers merge
([kixel-ai/rind#1475](https://github.com/kixel-ai/rind/issues/1475)):
`m4/protocols/hpke-pq` and then `m4/pq/cfrg-hybrids`; `m4/verified/`'s
`mlkem-construction`, `mlkem1024-sampler-8x`, and `avx-ifma-curve25519`, and
then `xwing-aarch64`, `mlkem-portable`, `mlkem-vg`, `mlkem-512-1024`, and
`xwing-tiers`. Each moves once nothing it requires remains in m4.
