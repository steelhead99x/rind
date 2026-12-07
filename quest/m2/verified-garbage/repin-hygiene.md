# [XS] Tighten VG verification checks left from the 7768cb5e re-pin

## Goal

NEON `ct_qemu_chacha20poly1305` covers every basic block of the `7768cb5e` NEON routines, `admin/vg-binding` rejects sorry-carrying or out-of-tree imports outside `VerifiedGarbage.*`, and `admin/vg-bytes` narrows its `kxorw k1, k1, k1` grouping to instructions that actually emit it.

Non-goals: SVE2 `ct_qemu` cases already slated for retirement by [leakage-contracts](/quest/m2/verified-garbage/leakage-contracts.md), or benchmark-hardware dispatch rechecks (split into [vg-7768cb5e-dispatch](/quest/m2/speed/vg-7768cb5e-dispatch.md)).

## Plan

Split from [kixel-ai/rind#1527](https://github.com/kixel-ai/rind/issues/1527) (follow-up to [kixel-ai/rind#1253](https://github.com/kixel-ai/rind/pull/1253)) so the static script and test hygiene lands independently without waiting on SVE2/AVX-512 benchmark hardware.

- **NEON `ct_qemu_chacha20poly1305` lengths (`rind/src/low/aarch64/chacha20poly1305.rs:351-386`):** Re-sample basic-block coverage on `7768cb5e`'s NEON routines (which `leakage-contracts.md:10` keeps after retiring SVE2) and update the `(aad, msg)` pair list and comment if any block is missed.
- **`admin/vg-binding` import scan (`admin/vg-binding:349-355`):** Extend the sorry/axiom scan to verify every `import` inside `VerifiedGarbage/*.lean` stays within the scanned `VerifiedGarbage.*` namespace (or standard Lean/Std/Mathlib libraries) so an imported helper outside `VerifiedGarbage/` cannot silently hide a `sorry` or custom axiom.
- **`admin/vg-bytes` `kxorw` grouping (`admin/vg-bytes:505-511`):** Restrict the `kxorw k1, k1, k1` lookahead absorption so it applies only to the exact VG instruction patterns that emit a mask-clear tail, rather than every `kmov*`/`vpcmpuw`/`vpcmpuq` line, and add a unit test.

## Related

- [Recheck VG 7768cb5e dispatch choices](/quest/m2/speed/vg-7768cb5e-dispatch.md) - owns closing [kixel-ai/rind#1527](https://github.com/kixel-ai/rind/issues/1527) after this lands
- [leakage-contracts](/quest/m2/verified-garbage/leakage-contracts.md) - retires SVE2 `ct_qemu` while keeping NEON
