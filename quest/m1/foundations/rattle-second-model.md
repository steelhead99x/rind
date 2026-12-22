# [S] Check Rind's IFMA and VAES models against Rattle's

## Goal

Lean proves that Rind's x86_64 models of `vpmadd52luq`, `vpmadd52huq`, `vaesenc` and `vaesenclast` compute the same vector result as the ones in Anthropic's [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model), for every operand value and in every unmasked form Rind runs.

Non-goals: any proof mark or `?²` badge, any change to Rind's models, any constant-time claim (Rattle says it is silent on timing), Rattle's machine model, and `vpclmulqdq` or other instructions. [Kraken's quest](/quest/m1/foundations/x86-kraken-isa-refinement.md) keeps the audited grounding, and nothing here counts towards it.

## Plan

Decided 2026-12-21 ([maintainer](https://github.com/kixel-ai/rind/issues/2482#issuecomment-7937986878)): ✅ pilot these four instructions, porting only the definitions they need, pinned and quoted (rejected: `vpclmulqdq` in the pilot; depending on Rattle's Lean package, which is on 4.33.1).

What it adds, checked 2026-12-21: Kraken (the pin and `main`) and upstream s2n-bignum's `x86.ml` define none of the four. For AES, `Rind.X86_64.VaesRound` already proves Rind's round equal to Vale's audited one, so Rattle adds a second reading of how the wide forms apply it. For IFMA it is the first other model.

- **Copy, don't retype.** Pin `3237c1496bb7566637d2bacf51c67d8c984d4e56` as a new `rattle` source in `admin/import-proof-quotes` and `admin/upstream`, with excerpts under `proofs/upstream-statements/rattle/`. The importer also assembles those excerpts, unchanged, into one Lean module under an outer `Rattle` namespace, and `--check` fails if either differs. They are `X86/Base/{Prelude,Bits}`, `Arith/Lanes`, `Arith/Crypto/{Polynomial,Aes}`, and the needed ranges of `Arith/{Scalar,Packed}`, `Arith/Crypto/Words` and `Syntax/{General,Operand,Simd,VecShape}`.
- **Two adapted lines.** The `.vpmadd52` and `.aes` arms sit in Rattle's machine monad, so restate only the pure functions they pass to `zipLanes3 64` and `zipLanes 128`. Quote both arms, `runTernary` and `Unmasked.runBlocks` beside them, checked by `admin/proof-quotes`.
- **State the theorems over Rind's instruction step**, not its helpers: the destination register after each unmasked form (VEX and EVEX, 128 to 512 bits, both register files) equals Rattle's function of the source values. That covers operand and lane order. A memory form, such as the `evMadd52Load` that P-256 runs, takes the value Rind's model loaded. Say in the module what is left out: masking, how memory is read, cleared upper bits, encoding, faults and timing.
- **On a disagreement**, stop and let hardware settle it. A bug in Rind's model is fixed here. Report one in Rattle to the maintainer, since posting there needs approval.
- **Licence.** Rattle is Apache-2.0. Keep each file's copyright and SPDX lines, copy `LICENSE` and the root `NOTICE`, mark the assembled module as modified, and list it in `admin/upstream-licenses.toml` and `admin/sources.toml`. `x86-model/x86/NOTICE` covers Intel XED's opcode maps, Lean's library restated in AnTT, and Cephes. None is in these files, so recheck only if an excerpt is added.
- **Trust.** Treat Rattle as LLM-generated and equally untrusted: its authors call it "tested, not proved" and don't say who wrote the definitions. Leave the module out of `admin/lean-reviewed`, so any theorem resting on it stays blocked. Name it in `proofs/` and `ALGORITHMS.md`, never on the site or in the README's prose.
- **Checks.** A changed excerpt fails `admin/prove quotes`, and swapping Rattle's low and high halves fails the theorem. Use no new axiom. `benchmarks/lean-proofs.json` verdicts and every mark stay the same.

A spike on Lean 4.36 copied the IFMA definitions and proved the 128- and 256-bit results in under a second with only `propext` and `Quot.sound`. The AES multiplication and S-box tables also agree, but Rattle's S-box takes 25 s over 256 bytes, so evaluate it once, against the `sboxTree` that `VaesRound` already uses.

## Hosts

- linux - `admin/prove lean`

## Related

- [Ground Lean's x86_64 ISA semantics against Kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - the audited grounding these instructions still need
- [Record second-source matches and the rule for the ?² badge](/quest/m1/foundations/second-source-evidence.md) - lists these matches in the ledger
