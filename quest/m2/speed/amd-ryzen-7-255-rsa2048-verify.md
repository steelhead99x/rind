# [M] RSA-2048 verify on Ryzen 7 255 closes the official-host gap against verified-garbage

## Goal

On `amd-ryzen-7-255` (AMD Ryzen 7 255, official host JSON at rind `958b6dd92fbb118ac6c25df42d1c0052dd1771e1`), `rsa2048-pkcs1-sha256-verify` and `rsa2048-pss-sha256-verify` take no more than 1.1× pyca/verified-garbage's time, so the `benchmarks/gaps.toml` entry for this host can be removed. Do not regress the other RSA-2048 rows on this host, or RSA verify on the other official hosts.

## Plan

The 2026-11-29 quiet three-round `admin/bench-report` run at upstream `958b6dd9`, reduced with the same median-of-run-estimates rule as `cargo xtask host-report`, is the official `benchmarks/data/amd-ryzen-7-255.json`. `admin/bench-report`'s gap gate (SLOWER=1.1, every library except rind and rind variants as a rival) listed only:

- `rsa2048-pkcs1-sha256-verify` 1.133× vs verified-garbage (rind 6843.5 ns, verified-garbage 6038.3 ns)
- `rsa2048-pss-sha256-verify` 1.105× vs verified-garbage (rind 7231.5 ns, verified-garbage 6546.2 ns)

`aes128-gcm/1350B` reached 1.101× in run 2 only; the median was at or under 1.1×, and the gate did not list it, so it has no entry.

This host's `rind_cpu` records AVX-512 and IFMA (`avx512f`, `avx512ifma`). The existing one-shot verify-glue work in [RSA private-key loading and one-shot IFMA verify glue](/quest/m2/speed/rsa-key-load-and-verify-glue.md) targets a larger 1.28–1.33× PKCS#1 verify gap on AVX-512. Start by measuring whether that same glue (the extra `PosInt`/bytes/`pre` round-trips and unused `n0` on the IFMA path in `mid/rsa_pub.rs`) accounts for this host's 1.133× and 1.105× margins. If it does, land the glue fix with this host in the recheck set and drop this entry. If it does not, profile the remaining PKCS#1 and PSS verify steps on this CPU and plan the next cut here. Do not start that code in this planning quest.

## Hosts

- linux - the official host is an Oracle Linux Ryzen 7 255

## Related

- [RSA private-key loading and one-shot IFMA verify glue](/quest/m2/speed/rsa-key-load-and-verify-glue.md) - may already close this gap if the IFMA one-shot glue is the remaining cost
