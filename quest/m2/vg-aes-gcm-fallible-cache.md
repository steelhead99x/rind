# [M] VG AES-GCM key cache survives a refused allocation

## Goal

On Zen 5, a refused allocation for VG's AES-GCM key context never aborts the process: that key, and its clones, fall back to BoringSSL's kernel for good, and upstream's proof covers the fallible path. Today `LazyVgKey::init` (`rind/src/low/x86_64/aes_gcm_vg.rs`) and its `Clone` allocate the context with `Box::new`. So the first record of at least `VG_FROM` bytes on a Zen 5 key, or a clone of a key whose cache is made, aborts when the allocator refuses. That includes opening a record whose tag is invalid. The context is only a speedup: BoringSSL's kernel handles the same record.

## Plan

Difficulty: 5/10 (estimate). The fork had this as [fork PR #375](https://github.com/steelhead99x/rind/pull/375) and [bbbbd634](https://github.com/steelhead99x/rind/commit/bbbbd634808e6230a0c0e8faa4d6c9594e823f4e). [Fork PR #481](https://github.com/steelhead99x/rind/pull/481) dropped both for upstream's `LazyVgKey`, because upstream's `VgAesGcmModel.lean` quotes the infallible version.

Recommended approach:

- Allocate with `alloc` and store a `FAILED` marker in the cell on a null return, so the key and every clone run BoringSSL's kernel from then on without retrying, as #375 did.
- Extend `VgAesGcmModel.lean` to the cell's three states (empty, made, failed). Prove that a failed cell always takes the BoringSSL path, and that the made path is unchanged. Update the code quotes in `admin/prove`'s check.
- Bring back #375's test `failed_cache_allocation_falls_back`: a global allocator that refuses `VgKey`'s layout. Show that a mutation which stops storing the marker fails it.
- Run the constant-time harness's first open with an invalid tag and a refused allocation (`traced_first_open_without_cache`).
- Run it on Zen 5 hardware or under Intel SDE with a Zen 5 CPUID, and record that in the PR. #375 never ran there.
- Confirm by benchmark that records of `VG_FROM` bytes and up are no slower on Zen 5, since no record takes the new path unless an allocation fails.

## Related

- `admin/upstream-report-drafts.md`, the withdrawn Zen 5 cache offer, which describes #375's behavior and tests.
