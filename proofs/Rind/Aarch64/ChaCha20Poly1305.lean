module
public import Rind.Aarch64.VgChaCha20Poly1305
public import Rind.Aarch64.ChaCha20Poly1305Api
public import Rind.Aarch64.CtEqual
public import Rind.Aarch64.LinuxBuild
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on aarch64

`Rind.Aarch64.ChaCha20Poly1305Api` proves the AEAD API's ChaCha20-Poly1305 and
XChaCha20-Poly1305 from `Seals` and `Opens`, that the one pass computes RFC
8439's AEAD for a message of a given length. `seals` and `opens` prove them
at every length on every CPU: with SVE2 the one pass runs
pyca/verified-garbage's SVE2 routines; without it, VG's NEON routines at the
lengths `SealsNeon` and `OpensNeon` name, and rind's structured copy of
aws-lc's NEON routines at the rest.

The axioms `seal_aws_lc_spec` and `open_aws_lc_spec` restate rind's Lean
theorems `rind.aarch64.chacha20poly1305asm.seal_correct` and `open_correct`,
in `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and
`Rind/Aarch64/ChaCha20Poly1305Open.lean`, which the same build checks, as it
builds every `Rind` module, as axioms about the Rust wrappers `seal_aws_lc` and
`open_aws_lc` around that copy: the kernel checks the proofs, but not the
restatement, since Aeneas cannot reach the routines through the opaque
wrappers. The theorems are of `sealProg` and `openProg`, which
`admin/prove lean` checks are the machine code of rind's naked functions
`chacha20_poly1305_seal` and `chacha20_poly1305_open` as rind's Linux release
build emits them, and that the static `CHACHA20_CONSTS` begins with the
constants they read, run in rind's extension of pyca/verified-garbage's
AArch64 model, whose instructions `admin/prove vg` cosimulates against the
CPU. Apple's build assembles its own copies, the `.apple.s` bodies, whose
bytes `admin/apple-bytes` cannot show are Linux's, so the axioms, and `seals`
and `opens` where the copy runs, take `LinuxBuild`; on macOS the ✓ rests on
`seals_sve2`, `opens_sve2`, `seals_neon`, and `opens_neon`, which take no
axiom about the copy.

The theorems' precondition, `Pre`, holds for every call the wrappers make:
they pass `inout` as both the input and the output, and a `Data` block on
their own stack holding the key, a zero counter, and the nonce; the routine
may read the AAD and the constants and write `inout`, `Data`, and the 64
bytes below the stack pointer it saves `d8` to `d15` to; `inout` overlaps
neither `Data` nor the constants, and none of them, nor the AAD, overlaps
those 64 bytes, as Rust objects and the free stack below the stack pointer
do not; the ABI keeps the stack pointer 16-byte aligned; and a Rust slice
spans fewer than 2^63 bytes, so the AAD does. The axioms take the message's
bound, fewer than 2^62 bytes, which the AEAD API's limit of 2^38 - 64 keeps.
The restatement, and that the wrappers pass what `Pre` names and return the
tag from `Data`'s first 16 bytes, are trusted.
-/

namespace rind.aarch64

/-- `seal_correct`: from a state `Pre` holds of, `sealProg` ends in one
`SealPost` relates it to, where the message in place becomes RFC 8439's
ciphertext and the data block's first 16 bytes its tag over the AAD and
it, under the data block's key and nonce. -/
axiom seal_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (hlinux : LinuxBuild) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄

/-- `open_correct`: from a state `Pre` holds of, `openProg` ends in one
`OpenPost` relates it to, where the ciphertext in place becomes RFC 8439's
plaintext and the data block's first 16 bytes the tag over the AAD and the
ciphertext it was given, under the data block's key and nonce. -/
axiom open_aws_lc_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (hlinux : LinuxBuild) (hl : inout.length < 2 ^ 62) :
    low.aarch64.chacha20poly1305.open_aws_lc key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄

/-- rind runs its one pass on this CPU: its entry guard passes and holds, and
its SVE2 check returns `s`. None reads an input. -/
def RunsChaCha20Poly1305 (s : Option low.aarch64.cpu.HaveSve2) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  low.aarch64.cpu.HaveSve2.check = ok s

/-! ## aws-lc's routines, at the lengths VG's do not run -/

theorem chacha20_poly1305_seal_aws_lc_spec (h : low.aarch64.cpu.HaveSve2.check = ok none) (hlinux : LinuxBuild)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hv : ¬ SealsNeon inout.length) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal
  simp only [h, bind_ok, seal_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  exact seal_aws_lc_spec key nonce aad inout hlinux (lt_of_le_of_lt hl (by norm_num))

/-- aws-lc's open returns the tag, which rind compares with `tag` in
constant time. -/
theorem chacha20_poly1305_open_aws_lc_spec (hh : low.entry.Entry.assert_held = ok ())
    (h : low.aarch64.cpu.HaveSve2.check = ok none) (hlinux : LinuxBuild)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hv : ¬ OpensNeon inout.length) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  unfold low.aarch64.chacha20poly1305.open
  simp only [h, bind_ok, open_runs_vg_eq, Slice.len_val, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  apply WP.spec_bind (open_aws_lc_spec key nonce aad inout hlinux (lt_of_le_of_lt hl (by norm_num)))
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

/-- The one pass seals `len` bytes as RFC 8439 does, on every CPU, where
rind's copy of aws-lc's routines runs in the Linux build. -/
theorem seals {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (hlinux : s = none → ¬ SealsNeon len → LinuxBuild) : Seals len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun key nonce aad inout hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : SealsNeon inout.length
    · exact chacha20_poly1305_seal_neon_spec hs key nonce aad inout hv
    · exact chacha20_poly1305_seal_aws_lc_spec hs (hlinux rfl hv) key nonce aad inout hv hl
  · exact chacha20_poly1305_seal_sve2_spec t hs key nonce aad inout

/-- The one pass opens `len` bytes as RFC 8439 does, on every CPU, where
rind's copy of aws-lc's routines runs in the Linux build. -/
theorem opens {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (hlinux : s = none → ¬ OpensNeon len → LinuxBuild) : Opens len := by
  obtain ⟨he, hh, hs⟩ := h
  refine ⟨he, fun key nonce aad inout tag hlen hl => ?_⟩
  subst hlen
  rcases s with _ | t
  · by_cases hv : OpensNeon inout.length
    · exact WP.spec_mono (chacha20_poly1305_open_neon_spec hs key nonce aad inout tag hv)
        (opens_of_vg key nonce aad inout tag _ rfl)
    · exact chacha20_poly1305_open_aws_lc_spec hh hs (hlinux rfl hv) key nonce aad inout tag hv hl
  · exact WP.spec_mono (chacha20_poly1305_open_sve2_spec t hs key nonce aad inout tag)
      (opens_of_vg key nonce aad inout tag _ rfl)

/-! ## Where VG's routines alone run

The one pass runs only VG's routines, whose Apple bytes `admin/apple-bytes`
checks, on a CPU with SVE2 and, without it, at the lengths `SealsNeon` and
`OpensNeon` name, so these theorems, which take no axiom about rind's copy of
aws-lc's routines, give the ✓ on macOS too. -/

/-- On a CPU with SVE2, the one pass seals every message as RFC 8439 does. -/
theorem seals_sve2 {t : low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 (some t)) (len : Nat) :
    Seals len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun key nonce aad inout hlen _ => ?_⟩
  exact chacha20_poly1305_seal_sve2_spec t hs key nonce aad inout

/-- On a CPU with SVE2, the one pass opens every message as RFC 8439 does. -/
theorem opens_sve2 {t : low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 (some t)) (len : Nat) :
    Opens len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun key nonce aad inout tag hlen _ => ?_⟩
  exact WP.spec_mono (chacha20_poly1305_open_sve2_spec t hs key nonce aad inout tag)
    (opens_of_vg key nonce aad inout tag _ rfl)

/-- On a CPU without SVE2, the one pass seals a message of a length
`SealsNeon` names, 1350 bytes and 16 KiB among them, as RFC 8439 does. -/
theorem seals_neon (h : RunsChaCha20Poly1305 none) (len : Nat) (hv : SealsNeon len) : Seals len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun key nonce aad inout hlen _ => ?_⟩
  subst hlen
  exact chacha20_poly1305_seal_neon_spec hs key nonce aad inout hv

/-- On a CPU without SVE2, the one pass opens a message of a length
`OpensNeon` names, 1350 bytes and 16 KiB among them, as RFC 8439 does. -/
theorem opens_neon (h : RunsChaCha20Poly1305 none) (len : Nat) (hv : OpensNeon len) : Opens len := by
  obtain ⟨he, -, hs⟩ := h
  refine ⟨he, fun key nonce aad inout tag hlen _ => ?_⟩
  subst hlen
  exact WP.spec_mono (chacha20_poly1305_open_neon_spec hs key nonce aad inout tag hv)
    (opens_of_vg key nonce aad inout tag _ rfl)

end rind.aarch64
