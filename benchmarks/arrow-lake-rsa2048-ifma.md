# RSA-2048 signing with AVX-IFMA on Arrow Lake

OpenSSL 3.5.9's AVX-IFMA path explains its RSA-2048 signing lead on
`desktop`'s E-cores. On its P-cores, disabling AVX-IFMA makes OpenSSL faster.
The same OpenSSL build selected the same two paths on both core types.

## Timings

Each time is the median of the retained pair medians, in µs per signature.
For each padding, the rind column first averages the A and B medians
within each pair. The ratio is the median of the within-pair B/A ratios,
with their full range.

| Cores | Padding | OpenSSL A | OpenSSL B | rind | B/A (range) |
|---|---|---:|---:|---:|---:|
| P | PKCS#1 v1.5 | 389.79 | 351.35 | 348.02 | 0.902 (0.898–0.919) |
| P | PSS | 406.14 | 352.54 | 348.10 | 0.869 (0.831–0.870) |
| E | PKCS#1 v1.5 | 453.83 | 843.36 | 630.56 | 1.859 (1.851–1.860) |
| E | PSS | 455.14 | 843.36 | 630.99 | 1.853 (1.848–1.859) |

Native OpenSSL took about 72% of rind's time on E-cores. Masked OpenSSL
took about 134% of rind's time there. Masking improved OpenSSL signing
latency in every retained P-core pair. OpenSSL's dual CRT kernel therefore
fails the P-core neutrality condition for pursuing an RSA tier.

Three P-core pairs (6–8) and four E-core pairs (2, 3, 7, 8) passed the
controls. P-core pairs 1–2 exceeded the reserved CPU load limit, and pairs
2–5 had moving rind controls. E-core pairs 1 and 4–6 had moving controls.
The retained rind controls moved by up to 0.27% on P-cores and 0.64% on
E-cores. Each core type retained both arm orders and measurements on
both reserved CPUs.

CPU use below is the range of per-arm averages for other work, after
subtracting the benchmark processes' CPU time from the kernel counters.
The host has 24 logical CPUs, and each pass reserved two for timing.
E-cores 22–23 share L2 with CPUs 20–21, which remained available to other work.

| Cores | Other busy CPUs, whole host | Other busy CPUs, reserved pair |
|---|---:|---:|
| P | 6.043–19.033 | 0.004–0.089 |
| E | 11.773–19.809 | 0.001–0.031 |

## Measurement

On 2026-12-03, `desktop` ran Linux 7.0.0-44-generic on an Intel Core Ultra 7
270K Plus. The benchmark used [rind 8f6489ef](https://github.com/kixel-ai/rind/commit/8f6489efbcf7093c9fcdcdaa8ea22cceaac12ada)
and OpenSSL 3.5.9 (`libcrypto.so.3` build ID
`00490c54df124159ff56680d154e741ffe9b584f`).

Build `rind-bench` in the pinned Nix shell, with the same timing flags as
`admin/bench-report`:

```sh
quest gate nix develop --command env \
    'RUSTFLAGS=--cfg=codspeed -Cdebuginfo=limited -Cstrip=none' \
    cargo bench --locked -p rind-bench --features __bench_openssl --bench rsa_priv --no-run
```

Hold `admin/bench-report`'s reservation lock and reserve P-cores 6–7 and
E-cores 22–23 together. Launch the timing passes through `quest gate` and
`run_reserved()`, with each pair pinned to one logical CPU throughout.
Each pass alternated A/B and B/A over eight pairs. The benchmark used the
existing `rsa2048_{pkcs1,pss}_sha256_sign::{openssl,rind}` rows, which share a
checked-in RSA-2048 key and a 20-byte message. For each row and arm, run the
benchmark executable in a fresh process with `SWOLE_BENCH` set to the row's
full name, for example
`rind-bench/benches/rsa_priv.rs::rsa2048_pkcs1_sha256_sign::openssl`,
and `SWOLE_TIME=1`. Pass 32 lines of `128` on stdin, discard the
first eight samples as warmup, and take the median time per signature of
the remaining 24.

Each arm ran one row per library and padding, in the order rind PKCS#1,
OpenSSL PKCS#1, OpenSSL PSS, rind PSS. The padding order reversed every two
pairs. Both rind rows always ran with the native environment. Discard a
pair if either rind row's A and B intervals are disjoint, using the
distribution-free 95% order statistic intervals over medians of adjacent
two-sample blocks. Also discard a pair if other work used more than 0.2 of
the two reserved CPUs during either arm, following the benchmark report's
limit.

## Capability mask and dispatch

Arm A left `OPENSSL_ia32cap` unset. Arm B used these masks:

- P-cores: `~0x0:~0x0:~0x0080000000000000:~0x0:~0x0`
- E-cores: `~0x10000000:~0x0:~0x0080000000000000:~0x0:~0x0`

On each CPU, `openssl info -cpusettings` verified the effective vectors.
The E-core mask explicitly preserves OpenSSL's native cleared
cache-sharing bit in LV0. In both cases, the only effective change was
LV2 bit 55 (AVX-IFMA). LV1, including ADX, BMI2 and AVX2, was unchanged.
The clearing form also lets the benchmark binary's linked aws-lc parse
its first two mask words without forcing feature bits. [OpenSSL capability documentation](https://github.com/openssl/openssl/blob/openssl-3.5.9/doc/man3/OPENSSL_ia32cap.pod)

| Cores | Arm | Effective OpenSSL capabilities (LV0–LV4) |
|---|---|---|
| P | A | `0x7ffaf3ffffebffff:0x994027bc239ca7eb:0x44c009d7fc18c430:0x0000000100040430:0x0000000000000000` |
| P | B | `0x7ffaf3ffffebffff:0x994027bc239ca7eb:0x444009d7fc18c430:0x0000000100040430:0x0000000000000000` |
| E | A | `0x7ffaf3ffefebffff:0x994027bc239ca7eb:0x44c009d7fc18c430:0x0000000100040430:0x0000000000000000` |
| E | B | `0x7ffaf3ffefebffff:0x994027bc239ca7eb:0x444009d7fc18c430:0x0000000100040430:0x0000000000000000` |

Untimed GDB traces of both paddings on CPUs 7 and 23 verified that
`rsa_ossl_mod_exp` calls `BN_mod_exp_mont_consttime_x2` in both arms.
In A this calls `ossl_rsaz_mod_exp_avx512_x2`, whose 1024-bit VEX
AVX-IFMA kernel was `ossl_rsaz_amm52x20_x2_avxifma256`.
In B it uses two sequential `BN_mod_exp_mont_consttime` calls through
`bn_mod_exp_mont_fixed_top`, with `bn_mul_mont_gather5` and `bn_power5`.
Disassembly shows `bn_power5` jumps to `bn_powerx5+3` with BMI1, BMI2
and ADX enabled. These are OpenSSL's five-bit Montgomery paths.
rind uses its BMI2+ADX Karatsuba Montgomery path in both runs. [OpenSSL exponentiation source](https://github.com/openssl/openssl/blob/openssl-3.5.9/crypto/bn/bn_exp.c)
