-- Copyright (c) 2015, CloudFlare Ltd.
-- SPDX-License-Identifier: ISC

module
public import RindIsa.X86_64.PolyHashAd
@[expose] public section

/-!
# ChaCha20-Poly1305's seal and open

rind's naked functions `low::x86_64::chacha20poly1305::seal_avx2`,
`open_avx2`, `seal_sse`, and `open_sse`, its structured copies of the AVX2
and SSE4.1 halves of aws-lc's `chacha20_poly1305_seal` and
`chacha20_poly1305_open` (`crypto/cipher_extra/asm/chacha20_poly1305_x86_64.pl`),
in rind's model of x86_64: `(out = rdi, in = rsi, len = rdx, aad = rcx,
aad_len = r8, data = r9)`, `data` the key, the counter, and the nonce. Each
interleaves ChaCha20, two blocks to a `ymm` register with AVX2 and one to an
`xmm` register with SSE4.1, with scalar Poly1305, on `mulx` with AVX2 and
`mul` with SSE4.1, whose accumulator stays in `r10`–`r12` and whose clamped
`r` stays on the stack frame at `rbp`, and returns the tag over the
ciphertext, the one it writes when sealing and reads when opening, in `rax`
(its first eight bytes) and `rdx`.

The copies keep aws-lc's instructions but lay their control flow out as
`Code`'s `ite` and `loop`, so each program is one structured term. Where
aws-lc's text jumps into the middle of a loop or shares a tail between
paths, a copy re-tests a flag (`testq`, `cmpq`) or clears a count (`xorl
%ecx,%ecx`) so that each path takes the same instructions in the same
order; each inlines `poly_hash_ad_internal` (`PolyHashAd.prog`) and names
the parts of Poly1305's block step wherever each is one run of
instructions: the add, `PolyHashAd.addAt` or `PolyHashAd.addTail`, and the
multiply, `PolyHashAd.mul` or `polyMulx`, but those spread among ChaCha20's
rounds, and so too ChaCha20's column and diagonal rounds, `colSse` and
`diagSse` on one block's rows or `colAvx2` and `diagAvx2` on two blocks'
in a `ymm` register's lanes, and `col4Sse`, `diag4Sse`, `col4Avx2`, and
`diag4Avx2` on four register groups an instruction at a time, but where
the main loops and the AVX2 512-byte tails spread Poly1305's instructions
among those; and each returns the tag in registers rather than through
`data`, so it no longer saves `r9`. The seals drop `extra_in`, which rind never passes, and their
last partial block copies `xmm15` with `movdqa` rather than `movdqu`, the
same move, as the SSE4.1 short paths load the ChaCha20 constant. The AVX2
open's 256-byte tail raises a count of 0 blocks to hash in its rounds to the
one block aws-lc hashes there anyway, and its 256- and 384-byte tails keep
the length left in `rsi`, which their rounds leave alone, where aws-lc keeps
it on the stack frame, so that `Rind/X86_64/Taint.lean`'s check, which
treats memory as secret, can follow it, then put `rsi` back at the input.
The SSE4.1 seal's main loop ends where aws-lc's leaves from its middle, and
the copy tells that path apart after it; its tails after the loop take the
dispatch of those after the first 192 bytes, without aws-lc's second
dispatch's test for nothing left, which cannot hold there. ALGORITHMS.md
lists these as deliberate changes.

`admin/prove lean` checks that `function p repRet`, for each of `sealAvx2`,
`openAvx2`, `sealSse`, and `openSse`, is its function's bytes and
relocations as rind's build emits them, and that the static `CONSTS` begins
with `consts`' words.
-/

namespace Rind.X86_64.ChaCha20Poly1305

open VG VG.X86_64

/-- The name of the static of constants. -/
def constsName : String := "chacha20_consts"

/-- The static's words, little-endian: aws-lc's `chacha20_consts` (RFC
8439's ChaCha20 constant twice, the `pshufb` masks rotating each 32-bit lane
left by 8 and 16, the counter increments, and RFC 8439's Poly1305 clamp of
`r`), then its `and_masks`, which keep the first 1 to 16 bytes of a block. -/
