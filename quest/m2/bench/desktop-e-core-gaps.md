# [S] Decide the E-core gaps desktop's next benchmark run shows

## Goal

`benchmarks/data/desktop.json` holds a collection that timed both of `desktop`'s core types, and `benchmarks/gaps.toml` holds a decision for every gap it shows on the E-cores, so the next report refresh renders instead of failing on them.

## Plan

[kixel-ai/rind#1234](https://github.com/kixel-ai/rind/pull/1234) made `collect` time `desktop`'s last two P-cores and last two E-cores, a pass each. Its collection of commit `30e717951` (2026-11-29, both passes quiet, 605 rows each) is not imported, since `render` refuses a gap without a decision.

- Run `admin/bench-report collect --host desktop`, then `admin/bench-report render --from DIR`, which names each gap without a decision. That collection's E-core gaps with none were: AES-256-GCM seal and open at 1350 B (1.13 and 1.14× aws-lc-rs), ChaCha20-Poly1305 at 32 B (1.22× verified-garbage), P-521 ECDH, ECDSA sign, and verify (1.28 to 1.32×, OpenSSL and verified-garbage), RSA-2048 PKCS#1 and PSS signing (1.40 and 1.44× OpenSSL), and the rustls bulk AES-128-GCM and AES-256-GCM rows (1.22 and 1.23× aws-lc-rs). Triage each into a speed quest or a recorded reason, as [kixel-ai/rind#1217](https://github.com/kixel-ai/rind/pull/1217) did for the weekly run's gaps.
- An entry that names `desktop` now covers both core types, so each existing `desktop` entry also covers the E-core gaps it never examined: the AES-GCM 16 KB entry covers 1.22 to 1.36× on the E-cores, where rind and ring trail aws-lc-rs, the P-384 signing entry 1.16×, and the SHA-512 entry 1.93 to 1.98× at 1350 B and 16 KB. Check that each reason still holds there, or narrow it to `desktop P-cores`.
- The same collection reproduced [kixel-ai/rind#1166](https://github.com/kixel-ai/rind/pull/1166)'s hand-pinned measurement: verified-garbage's ChaCha20-Poly1305 at 16 KB took 0.89 of aws-lc-rs's time on the P-cores and 1.07 on the E-cores.
- The two reserved E-cores, 22 and 23, share an L2 cache with CPUs 20 and 21, which other work may keep busy. The collection's reserved E-cores read 0.02 other busy CPUs, but whether the neighbours' L2 traffic moves a time is unmeasured: compare a second collection's E-core rows with the first's before trusting a gap near 1.10×.
