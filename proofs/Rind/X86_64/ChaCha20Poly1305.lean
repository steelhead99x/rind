module
public import Rind.X86_64.Abi
public import Rind.X86_64.ChaCha20Poly1305Core
public import Rind.X86_64.Generated.OnePassCorrect
public import Rind.X86_64.CtEqual
public import Rind.X86_64.VgChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on x86_64

`Rind.X86_64.ChaCha20Poly1305Api` proves the AEAD API's ChaCha20-Poly1305 and
XChaCha20-Poly1305 from `Seals` and `Opens`, that the one pass computes RFC
8439's AEAD. `seals_of_runs` and `opens_of_runs` prove those on CPUs that run a one pass,
which `RunsSeal` and `RunsOpen` state. CPUs that pass
`HaveIfmaForVgChaCha20Poly1305`'s `check_seal` or `check_open` for the
message's length run pyca/verified-garbage's IFMA one pass, whose contracts
`Rind.X86_64.VgChaCha20Poly1305` derives from execution evidence.
The checks select VG by CPU family and public
message length when the CPU can also run the AVX2 one pass. CPUs that fail
the IFMA check for that length and pass
`HaveSse41`'s run rind's structured copies of aws-lc's one-pass seal and
open. `Rind.X86_64.ChaCha20Poly1305Correct` proves `seal_avx2_correct`,
`open_avx2_correct`, `seal_sse_correct` and `open_sse_correct` against RFC
8439 on rind's extension of VG's machine model, with public traces.
`admin/prove lean` checks the programs and static against the Linux build,
and `admin/apple-bytes` checks the Apple copies.

`one_pass_abi` derives the result through the shared SysV rule.
Its proof argument selects the same program as the wrapper's match on
direction and AVX2. The wrapper passes the same pointer for input and
output, their length, the AAD pointer and length, and 16-byte-aligned
`Data` holding the key, a zero counter and the nonce. It supplies the
generated `CONSTS` at its symbol, the access and separation required by
`Entry.Pre`, and stack space for the 368-byte frame below the return
address. It returns the original slice with its new bytes and the tag
as the little-endian bytes of the SysV u128 in rdx:rax. The machine
postcondition and the wrapper use the same predicate `Entry.Aead`.
The Rust object bound on AAD and the counter limit on the message leave
room for both borrows, the static, the key block and the stack frame.

CPUs that fail both feature
checks run the separate passes. `Rind.X86_64.ChaCha20Poly1305Separate`
proves those from `cipher_short_spec`, `cipher_all_spec`, and
`Rind.X86_64.Poly1305Scalar`'s proof of Graviola's Poly1305. This file does
not import it because `VgChaCha20` already imports this one.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

/-- The one-pass routines behind `one_pass`, rind's structured copies of
aws-lc's seal and open, compute RFC 8439's AEAD for a message of at most
2^38 - 64 bytes, as many as its 32-bit block counter covers from block 1:
sealing leaves the ChaCha20 ciphertext in place and returns the Poly1305 tag
over the AAD and it, and opening leaves the plaintext and returns the tag
over the AAD and the ciphertext it was given. Either half, AVX2 or SSE4.1,
computes the same. -/
def OnePass : Prop :=
  ∀ sse41 avx2 (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8),
    aad.length < 2 ^ 63 → inout.length ≤ 2 ^ 38 - 64 →
    low.x86_64.chacha20poly1305.one_pass sse41 avx2 key nonce aad inout true ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ ∧
    low.x86_64.chacha20poly1305.one_pass sse41 avx2 key nonce aad inout false ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄

open chacha20poly1305asm in
/-- Apply the selected machine-code theorem at the opaque SysV call. -/
theorem one_pass_abi (sse41 : low.x86_64.cpu.HaveSse41) (avx2 : Option low.x86_64.cpu.HaveAvx2)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (isSeal : Bool) (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64)
    (verified : Entry.Correct isSeal (Entry.program isSeal avx2.isSome)) :
    low.x86_64.chacha20poly1305.one_pass sse41 avx2 key nonce aad inout isSeal ⦃ r =>
      r.2.length = inout.length ∧
      Entry.Aead isSeal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) (bvs r.2.val) (bvs r.1.val) ⦄ := by
  have hm : inout.length < 2 ^ 63 := by omega
  cases avx2 <;> cases isSeal
  case' none.false => refine sysv_x86_64_call.chacha20poly1305 (.openSse sse41 key nonce aad inout had hl) _ ?_
  case' none.true => refine sysv_x86_64_call.chacha20poly1305 (.sealSse sse41 key nonce aad inout had hl) _ ?_
  case' some.false t =>
    refine sysv_x86_64_call.chacha20poly1305 (.openAvx2 (sse41, t) key nonce aad inout had hl) _ ?_
  case' some.true t =>
    refine sysv_x86_64_call.chacha20poly1305 (.sealAvx2 (sse41, t) key nonce aad inout had hl) _ ?_
  all_goals
    rintro s ⟨ip, space, wr, rd, ctr, align, word, frame, sep, n, _, hk, hn, ha, hi⟩
    obtain ⟨w, u, run, post⟩ := verified.1 s ⟨⟨ip, space, wr, rd, ctr, align, word, frame, sep⟩, n.symm ▸ hm⟩
    refine ⟨w, u, run, ⟨post.mem, post.saved, post.wr, post.rd, post.lo, post.mxcsr⟩, ?_⟩
    rintro r ⟨hlen, hout, htag⟩
    simp only [show ∀ bs, bvs bs = spec.bvs bs from fun _ => rfl]
    refine ⟨hlen, ?_⟩
    rw [← hout, ← htag, ← hk, ← hn, ← ha, ← hi]
    exact post.result

open chacha20poly1305asm in
/-- Both directions compute RFC 8439 for either value of the AVX2 check. -/
theorem one_pass : OnePass := by
  intro s a key nonce aad inout had hl
  exact ⟨one_pass_abi s a key nonce aad inout true had hl (one_pass_correct true a.isSome),
         one_pass_abi s a key nonce aad inout false had hl (one_pass_correct false a.isSome)⟩

/-- rind runs a one pass a theorem covers when it seals a message of `len`
bytes on this CPU: its entry guard passes and holds, and of its CPU-feature
checks, either `HaveIfmaForVgChaCha20Poly1305.check_seal` selects VG for
this CPU and length and `HaveSse41.check` returns, or the IFMA check
returns none and `HaveSse41.check` passes. The latter includes short seals
on Intel, Zen 4, and Zen 5 with IFMA and AVX2. The hypothesis uses
the result of the Rust check for any `Usize` of value `len`. -/
def RunsSeal (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  ((∃ t, ∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal l = ok (some t)) ∧
      (∃ s, low.x86_64.cpu.HaveSse41.check = ok s) ∨
    (∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal l = ok none) ∧
      (∃ s, low.x86_64.cpu.HaveSse41.check = ok (some s)) ∧
      (∃ a, low.x86_64.cpu.HaveAvx2.check = ok a))

/-- As `RunsSeal`, using `check_open` for the CPU family's open cutoff. -/
def RunsOpen (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  ((∃ t, ∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open l = ok (some t)) ∧
      (∃ s, low.x86_64.cpu.HaveSse41.check = ok s) ∨
    (∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open l = ok none) ∧
      (∃ s, low.x86_64.cpu.HaveSse41.check = ok (some s)) ∧
      (∃ a, low.x86_64.cpu.HaveAvx2.check = ok a))

/-! ## The one-pass seal and open, `low::x86_64::chacha20poly1305` -/

theorem chacha20_poly1305_seal_spec (runs : AeadRuns) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (h : RunsSeal inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.x86_64.chacha20poly1305.seal
  have hlen : (Slice.len inout).val = inout.length := by simp [Slice.length]
  obtain ⟨-, -, ⟨⟨t, hi⟩, ⟨s, hs⟩⟩ | ⟨hi, ⟨s, hs⟩, ⟨a, ha⟩⟩⟩ := h
  · simp only [hi (Slice.len inout) hlen, hs, bind_ok]
    exact seal_ifma_spec_of_runs runs t key nonce aad inout had hl
  · simp only [hi (Slice.len inout) hlen, hs, ha, bind_ok]
    exact (one_pass s a key nonce aad inout had hl).1

/-- The IFMA arm alone meets the dispatch contract, including the length
on authentication failure. This also supplies the IFMA-only API witnesses. -/
theorem open_ifma_dispatch_spec (runs : AeadRuns) (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.open_ifma t key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  apply WP.spec_mono (open_ifma_spec_of_runs runs t key nonce aad inout tag had hl)
  rintro ⟨valid, pt⟩ ⟨hv, hpt⟩
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  refine ⟨?_, hv, fun ho => by rw [hpt, ite_eq_left ho]⟩
  have hlen := congrArg List.length hpt
  rw [bvs_length] at hlen
  change pt.val.length = inout.val.length
  rw [hlen]
  split <;> simp [chacha20poly1305.open, spec.vg.length_encrypt _ _ _ _ hk hn, Slice.length]

/-- The one-pass open returns whether RFC 8439's tag is `tag`, leaving the
plaintext in place if it is. Where it is not, VG's leaves zeros and aws-lc's
the plaintext, which `open_tail_spec` zeroes either way. -/
theorem chacha20_poly1305_open_spec (runs : AeadRuns) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (h : RunsOpen inout.length) (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  have hh := h.2.1
  have hlen : (Slice.len inout).val = inout.length := by simp [Slice.length]
  unfold low.x86_64.chacha20poly1305.open
  obtain ⟨-, -, ⟨⟨t, hi⟩, ⟨s, hs⟩⟩ | ⟨hi, ⟨s, hs⟩, ⟨a, ha⟩⟩⟩ := h
  · simp only [hi (Slice.len inout) hlen, hs, bind_ok]
    exact open_ifma_dispatch_spec runs t key nonce aad inout tag had hl
  · simp only [hi (Slice.len inout) hlen, hs, ha, bind_ok]
    apply WP.spec_bind (one_pass s a key nonce aad inout had hl).2
    rintro ⟨actual, pt⟩ ⟨hlen, hpt, hmac⟩
    simp only [lift, bind_ok]
    apply WP.spec_bind (ct_equal_spec hh _ _)
    rintro _ rfl
    refine (WP.spec_ok _).2 ⟨hlen, ?_, fun _ => hpt⟩
    simp only [chacha20poly1305.open]
    rw [← hmac]
    simp only [Std.Array.to_slice, Slice.from_val]
    by_cases hv : actual.val = tag.val
    · simp [hv]
    · have hb : (bvs actual.val == bvs tag.val) = false := by
        rw [Bool.eq_false_iff]; intro hb; exact hv ((bvs_inj _ _).1 (beq_iff_eq.1 hb))
      simp [hv, hb]

/-- On these CPUs the one pass seals every message the counter covers as RFC
8439 does, at the length the dispatch reads. -/
theorem seals_of_runs (runs : AeadRuns) (len : Nat) (h : RunsSeal len)
    (aad : Slice U8) : Seals aad len :=
  ⟨h.1, fun ha key nonce inout hlen hl =>
    chacha20_poly1305_seal_spec runs key nonce aad inout (by rw [hlen]; exact h) ha (hlen ▸ hl)⟩

/-- On these CPUs the one pass opens every message the counter covers as RFC
8439 does, at the length the dispatch reads. -/
theorem opens_of_runs (runs : AeadRuns) (len : Nat) (h : RunsOpen len)
    (aad : Slice U8) : Opens aad len :=
  ⟨h.1, fun ha key nonce inout tag hlen hl =>
    chacha20_poly1305_open_spec runs key nonce aad inout tag (by rw [hlen]; exact h) ha (hlen ▸ hl)⟩

end rind.x86_64
