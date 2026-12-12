# Upstream proof excerpts

These are excerpts from pinned sources. `admin/import-proof-quotes` records
their full upstream paths and line ranges. The bytes in the excerpts are
unchanged. Each directory includes its upstream Apache-2.0 license.

- [HACL*](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446/vale)
  uses the assembly revision in `admin/import-hacl`. The Vale procedures
  come from INRIA, CMU, Microsoft Corporation, and HACL* contributors.
  The AES-GCM procedures port OpenSSL work copyrighted by The OpenSSL
  Project Authors.
- [aws-lc-verification](https://github.com/awslabs/aws-lc-verification/tree/797302470c1703cbb1a3a6fa98daffef0bfd3d80)
  is copyrighted by Amazon.com, Inc. or its affiliates. The checkout's
  `src` submodule is the AWS-LC revision `admin/prove bytes` uses.

`admin/prove quotes` checks the recorded pins, the excerpts, and the Lean
docstrings against the Rust wrapper targets offline. `admin/prove bytes`
also compares each excerpt to its upstream Git object, checks that each
Vale excerpt ends where its procedure's body opens and that the SAW scripts
bind `do_prove` and `asm_switch` once, then checks the object code. The
Lean restatement of each upstream theorem remains a reviewed assumption. The
docstring of aarch64's `compress_aligned_spec` records the NSym alignment
precondition and why every call meets it.
