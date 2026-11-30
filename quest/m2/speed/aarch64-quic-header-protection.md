# [S] AES header protection on Apple silicon matches aws-lc-rs

## Goal

rind's QUIC AES header-protection mask (`rind::aead::quic::HeaderProtectionKey::mask`) takes no more than 1.10× aws-lc-rs's time on `mini`'s Apple M5 Pro, for AES-128 and AES-256, and stays ahead on every other host, so `benchmarks/gaps.toml` drops its entry for `quic-header-protection/aes*` on `mini`.

## Plan

Found by the Mac mini's first report run ([kixel-ai/rind#1114](https://github.com/kixel-ai/rind/pull/1114)): two runs of the same commit on its Super cores measured rind at 3.79 against aws-lc-rs's 3.26 ns for AES-128 (1.16×) and 4.19 against 3.65 ns for AES-256 (1.15×), with ring between them. `kixtop`'s M4 measured rind ahead, at 2.50 against 2.89 ns, but under Criterion at `8656d89`, before the benches moved to swole ([kixel-ai/rind#1141](https://github.com/kixel-ai/rind/pull/1141)) and before aarch64's AES-GCM was proven ([kixel-ai/rind#1110](https://github.com/kixel-ai/rind/pull/1110)).

A gap of half a nanosecond is a few cycles, so first find which change it follows:

- Time `cipher.rs`'s `quic_header_protection` rows on `kixtop` at main under swole. If rind trails there too, the harness or #1110 exposed it; if not, it is the M5.
- Diff `Aes::header_protection_mask`'s aarch64 code before and after #1110.
- `Masker` reaches the cipher through a function pointer (`rind/src/aead/quic.rs`) so that matching on `Key` names no cipher's code. Measure a direct call, since an indirect one costs a few cycles.

Keep whatever closes it to the API as is: [the QUIC path quest](/quest/m3/quic-path.md) refused a new public QUIC API without an end-to-end win.

## Related

- [MoQ workloads](/quest/m2/speed/moq-workloads.md) - profiles the QUIC packet path that calls this mask
