# [XS] Offer the Zen 5 AES-GCM fallible cache upstream

## Goal

The fallible Zen 5 AES-GCM cache allocation is offered upstream with rind's other fork changes, not as its own GitHub issue.

## Plan

- The fork no longer aborts when the optional cache in `rind/src/low/x86_64/aes_gcm_vg.rs` cannot be allocated. A failed allocation runs BoringSSL's kernel for that key, including a record whose tag is invalid. The decision is once per key.
- Offer that fix in the batch [upstream-reports](/quest/m2/upstream-reports.md) already plans. Do not file a separate issue first.

## Required

- [Upstream reports](/quest/m2/upstream-reports.md) - the batch that offers rind's fork changes upstream, which includes this fix
