# [XS] The portable ML-KEM compression keeps its Lean proof

## Goal

`low::generic::mlkem`'s `compress::<D, L>` is proven again to equal FIPS 203's `ByteEncode_D(Compress_D)` on `[0, q)` for `D = 4, 5, 10, 11`, restoring the proofs deleted by [kixel-ai/rind#1036](https://github.com/kixel-ai/rind/pull/1036) for the generic Rust that still runs on x86_64 without AVX2, armv7, and the portable backend.

## Plan

Found by the re-review of [kixel-ai/rind#1036](https://github.com/kixel-ai/rind/pull/1036) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). #1036 moved aarch64 to s2n-bignum's compression routines and deleted `compress_spec` and `compress_exact_*` in `proofs/Rind/Aarch64/MlKemGeneric.lean` along with the four `--start-from crate::low::generic::mlkem::mlkem_compress_d*` lines in `admin/prove`, even though `AGENTS.md` keeps a path's existing proofs until a stronger one replaces them and `rind/src/low/x86_64/mlkem.rs` still calls `generic::mlkem_compress_d*` when `!HaveAvx2`.

- Move the four `--start-from crate::low::generic::mlkem::mlkem_compress_d*` lines in `admin/prove` to an extraction that still compiles `low::generic::mlkem`'s compression (such as x86_64's).
- Restore `compress_spec` and `compress_exact_*` from `#1036`'s parent, adapted to that namespace.
- Verify `admin/prove lean` passes and the axiom ledger does not grow. No ✓ in `benchmarks/verified.toml` changes (those backends claim no ML-KEM ✓ yet).

## Related

- [ML-KEM's portable arithmetic is proven](/quest/m4/verified/mlkem-portable.md) - covers the remaining portable ML-KEM arithmetic (`low/generic/mlkem_poly.rs`)

## Closes

- [#1372](https://github.com/kixel-ai/rind/issues/1372)
