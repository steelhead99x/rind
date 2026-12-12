# m2: remaining hot-tier proofs, TCB hardening, and assurance

## Goal

Finish proving every remaining hot-tier operation on x86_64 and aarch64
([verified](/quest/m2/verified/README.md)), harden the proof TCB past
functional correctness ([tcb](/quest/m2/tcb/README.md)), run the remaining
assurance checks and proof-speed groundwork
([confidence](/quest/m2/confidence/README.md),
[split-aeneas-extractions](/quest/m2/split-aeneas-extractions.md)), and publish
[the correctness announcement](/quest/m2/correctness-announcement.md).

## Plan

Holds all non-PQ/non-TLS hot-tier verification (`aes-gcm-aarch64-192`,
`argon2`, `axiom-generation`, `aeneas-fn-pointers`, `re-audit`), deeper TCB
hardening (`sail-lean-aarch64`, `x86-isa-hardening`, `elf-lifting`,
`leakage-contracts-remaining`, `panic-freedom`), and remaining confidence work
(`lean-spec-fuzzer`, `rfc-spec-tests`, `oss-fuzz`, `ct-portable-targets`,
`rindisa-peephole-prover`). Adoption, repository layout, external waits, and
performance work sit in later milestones so verification stays first.
