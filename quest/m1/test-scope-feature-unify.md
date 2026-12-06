# [S] admin/test-scope check shares Cargo's aws-lc-rs build with check:rs

## Goal

Running `admin/test-scope check` on a `rind/tests/` edit does not compile a second `aws-lc-rs` variant (or other duplicated shared dev-dependency) relative to `sh/dispatch.sh`'s `rs` lane, without changing what CI tests.

## Plan

Found by the re-review of [kixel-ai/rind#1070](https://github.com/kixel-ai/rind/pull/1070) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `admin/test-scope` runs `cargo nextest list --locked --cargo-profile test-fast --message-format json --run-ignored all -p rind --tests` (`admin/test-scope:221-223`), where `rind/Cargo.toml` enables `aws-lc-rs` features `["alloc", "prebuilt-nasm", "non-fips"]`. Meanwhile `check:rs` builds workspace/multi-crate selections including `rind-aws-lc-rs`, whose `Cargo.toml` also enables `ring-io` and `ring-sig-verify`, so under Cargo resolver 2 the two invocations can compile distinct `aws-lc-rs` builds and relink `rind`'s test binaries.

- Measure a warm `just check` after a `rind/tests/` edit with `cargo build --timings` to confirm whether `aws-lc-rs` (or any other shared dev-dependency) compiles twice.
- If it rebuilds, pass `admin/test-scope check` the same package/profile/target selection that `check:rs` uses and filter the JSON inventory back to `rind`'s test binaries (preferring reusing the `rs` build selection over widening `rind/Cargo.toml`'s features globally, so CI test scope does not shift).
- Verify that the scoped test inventory matches before and after, warm-run timings eliminate the duplicate rebuild, and `just ci` passes.

## Closes

- [#1389](https://github.com/kixel-ai/rind/issues/1389)
