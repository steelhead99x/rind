module
public import Rind.Aarch64.ChaCha20Poly1305Open
public import Rind.Aarch64.Abi
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Poly1305Core
public import Rind.Aarch64.CtEqual
public import Rind.Aarch64.Generated.ChaCha20Poly1305Seal
public import Rind.Aarch64.Generated.ChaCha20Poly1305Open
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on aarch64

`Rind.Aarch64.ChaCha20Poly1305Api` proves the AEAD API's ChaCha20-Poly1305 and
XChaCha20-Poly1305 from `Seals` and `Opens`, that the one pass computes RFC
8439's AEAD for a message of a given length. `seals_of_runs` and `opens_of_runs` prove them
for Rust AAD slices and messages within the counter limit on every CPU.
With SVE2 the one pass runs
pyca/verified-garbage's SVE2 routines; without it, VG's NEON routines at the
lengths `SealsNeon` and `OpensNeon` name, and rind's structured copy of
aws-lc's NEON routines at the rest.

The shared AAPCS64 rule binds each wrapper to the program checked against
the emitted bytes. Lean uses `seal_sail` and `open_sail` to prove the
frame and read the result at the original X0 and X5. The Rust AAD bound
and the message counter limit imply the machine length requirements.
-/

namespace rind.aarch64
open rind.aarch64.chacha20

/-- From `seal_sail`, with the wrapper ABI conditions discharged by the binding. -/
theorem seal_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ :=
  chacha20_poly1305_seal_spec_generated key nonce aad inout hl ha

/-- From `open_sail`, with the wrapper ABI conditions discharged by the binding. -/
theorem open_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (ha : aad.length < 2 ^ 63) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.open_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄ :=
  chacha20_poly1305_open_spec_generated key nonce aad inout hl ha

/-- rind runs its one pass on this CPU: its entry guard passes and holds, and
its SVE2 check returns `s`. None reads an input. -/
def RunsChaCha20Poly1305 (s : Option low.aarch64.cpu.HaveSve2) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  low.aarch64.cpu.HaveSve2.check = ok s

/-! ## aws-lc's routines, at the lengths VG's do not run -/

theorem chacha20_poly1305_seal_aws_lc_spec (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hv : ¬ SealsNeon inout.length) (ha : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal
  simp only [h, bind_ok, seal_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  exact seal_aws_lc_spec key nonce aad inout ha (lt_of_le_of_lt hl (by norm_num))

/-- aws-lc's open returns the tag, which rind compares with `tag` in
constant time. -/
theorem chacha20_poly1305_open_aws_lc_spec (hh : low.entry.Entry.assert_held = ok ())
    (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hv : ¬ OpensNeon inout.length) (ha : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  unfold low.aarch64.chacha20poly1305.open
  simp only [h, bind_ok, open_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  apply WP.spec_bind (open_aws_lc_spec key nonce aad inout ha (lt_of_le_of_lt hl (by norm_num)))
  rintro ⟨actual, pt⟩ ⟨hlen, hpt, hmac⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (ct_equal_spec hh _ _)
  rintro _ rfl
  refine (WP.spec_ok _).2 ⟨hlen, ?_, fun _ => hpt⟩
  simp only [chacha20poly1305.open]
  rw [← hmac]
  simp only [Std.Array.to_slice, Slice.from_val]
  by_cases heq : actual.val = tag.val
  · simp [heq]
  · have hb : (bvs actual.val == bvs tag.val) = false := by
      rw [Bool.eq_false_iff]; intro hb; exact heq ((bvs_inj _ _).1 (beq_iff_eq.1 hb))
    simp [heq, hb]

/-! ## Every path -/

/-- VG's open, which leaves zeros where the tag is not RFC 8439's, leaves
what `Opens` states. -/
theorem opens_of_vg (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (o : List (BitVec 8) × Bool)
    (ho : o = chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val))
    (r : Bool × Slice U8) (hr : r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0) :
    r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) := by
  obtain ⟨hv, hpt⟩ := hr
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  refine ⟨?_, hv, fun h => by rw [hpt, ite_eq_left h]⟩
  have hlen := congrArg List.length hpt
  rw [bvs_length] at hlen
  change r.2.val.length = inout.val.length
  rw [hlen, ho]
  split <;> simp [chacha20poly1305.open, spec.vg.length_encrypt _ _ _ _ hk hn, Slice.length]

/-- The one pass seals `len` bytes as RFC 8439 does, on every CPU. -/
theorem seals_of_runs (runs : AeadRuns) {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Seals aad len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun ha key nonce inout hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : SealsNeon inout.length
    · exact chacha20_poly1305_seal_neon_spec_of_runs runs hs key nonce aad inout hv ha hl
    · exact chacha20_poly1305_seal_aws_lc_spec hs key nonce aad inout hv ha hl
  · exact chacha20_poly1305_seal_sve2_spec_of_runs runs t hs key nonce aad inout ha hl

/-- The one pass opens `len` bytes as RFC 8439 does, on every CPU. -/
theorem opens_of_runs (runs : AeadRuns) {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Opens aad len := by
  obtain ⟨he, hh, hs⟩ := h
  refine ⟨he, fun ha key nonce inout tag hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : OpensNeon inout.length
    · exact WP.spec_mono (chacha20_poly1305_open_neon_spec_of_runs runs hs key nonce aad inout tag hv ha hl)
        (opens_of_vg key nonce aad inout tag _ rfl)
    · exact chacha20_poly1305_open_aws_lc_spec hh hs key nonce aad inout tag hv ha hl
  · exact WP.spec_mono (chacha20_poly1305_open_sve2_spec_of_runs runs t hs key nonce aad inout tag ha hl)
      (opens_of_vg key nonce aad inout tag _ rfl)

end rind.aarch64
