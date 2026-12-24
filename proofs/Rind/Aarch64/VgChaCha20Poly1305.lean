module
public import Rind.Aarch64.Generated.VgChaCha20Poly1305
public import Rind.Aarch64.Abi
public import Rind.Aarch64.ChaCha20.Funs
public import Rind.Aarch64.CipherBytes
public import Rind.VgChaCha20Poly1305
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305's one pass on pyca/verified-garbage's routines, on aarch64

On a CPU with SVE2, `low::aarch64::chacha20poly1305`'s `seal` and `open` run
pyca/verified-garbage's (VG's) `vg_chacha20_poly1305_seal_sve2` and
`vg_chacha20_poly1305_open_sve2`, and on one without it, at the lengths
`SealsNeon` and `OpensNeon` name, `vg_chacha20_poly1305_seal_neon` and
`vg_chacha20_poly1305_open_neon`, each behind one wrapper, whose contracts
the four proofs use over VG's spec, `Spec/ChaCha20Poly1305.lean`.
`Rind.VgChaCha20Poly1305` proves that spec is `Rind.Spec`'s RFC 8439, so the
theorems here state the one pass as `Rind.Aarch64.ChaCha20Poly1305Api`'s
`Seals` and `Opens` do. Each theorem states only what its wrapper returns, not
VG's wipe of its stack scratch, its memory safety, or that it runs in
constant time.

The mutable data and seal tag are exclusive borrows. Read-only inputs
may overlap one another. The caller bounds the AAD by Rust's object limit
and the data by RFC 8439's counter limit, leaving room for the stack and
all the buffers. The ABI rule fixes the entry layout and readback.
`VgAeadAudit` supplies the executions from the checked registrations.
-/

namespace rind.aarch64
open rind.aarch64.chacha20

theorem vg_chacha20_poly1305_seal_sve2_spec (runs : AeadRuns) (t : low.aarch64.cpu.HaveSve2)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal_sve2 t key nonce aad inout ⦃ r =>
      VG.Spec.ChaCha20Poly1305.encrypt (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) =
        (bvs r.2.val, bvs r.1.val) ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_seal_sve2_ffi runs.seal_sve2 t key nonce aad inout had hl
    (aapcs64_call.vgchacha20poly1305 (.seal_sve2 t key nonce aad inout had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, post⟩
  unfold VG.Spec.ChaCha20Poly1305.sealPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  exact post

theorem vg_chacha20_poly1305_open_sve2_spec (runs : AeadRuns) (t : low.aarch64.cpu.HaveSve2)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open_sve2 t key nonce aad inout tag ⦃ r =>
      match VG.Spec.ChaCha20Poly1305.decrypt (bvs key.val) (bvs nonce.val) (bvs aad.val)
          (bvs inout.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ bvs r.2.val = List.replicate inout.length 0 ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_open_sve2_ffi runs.open_sve2 t key nonce aad inout tag had hl
    (aapcs64_call.vgchacha20poly1305 (.open_sve2 t key nonce aad inout tag had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, v, hv, post⟩
  unfold VG.Spec.ChaCha20Poly1305.openZeroPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  unfold bvs
  split at post <;> rename_i h <;> rw [h] <;> exact ⟨by rw [hv, post.1]; rfl, post.2⟩

theorem vg_chacha20_poly1305_seal_neon_spec (runs : AeadRuns)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal_neon key nonce aad inout ⦃ r =>
      VG.Spec.ChaCha20Poly1305.encrypt (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) =
        (bvs r.2.val, bvs r.1.val) ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_seal_neon_ffi runs.seal_neon key nonce aad inout had hl
    (aapcs64_call.vgchacha20poly1305 (.seal_neon key nonce aad inout had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, post⟩
  unfold VG.Spec.ChaCha20Poly1305.sealPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  exact post

theorem vg_chacha20_poly1305_open_neon_spec (runs : AeadRuns)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open_neon key nonce aad inout tag ⦃ r =>
      match VG.Spec.ChaCha20Poly1305.decrypt (bvs key.val) (bvs nonce.val) (bvs aad.val)
          (bvs inout.val) (bvs tag.val) with
      | some pt => r.1 = true ∧ bvs r.2.val = pt
      | none => r.1 = false ∧ bvs r.2.val = List.replicate inout.length 0 ⦄ := by
  apply WP.spec_mono (vg_chacha20_poly1305_open_neon_ffi runs.open_neon key nonce aad inout tag had hl
    (aapcs64_call.vgchacha20poly1305 (.open_neon key nonce aad inout tag had hl)))
  rintro r ⟨k, iv, a, d, t', m, m', an, n, ha, hn, hk, hiv, had, hd, hout, ht, v, hv, post⟩
  unfold VG.Spec.ChaCha20Poly1305.openZeroPost at post
  rw [ha, hn, hk, hiv, had, hd, hout, ht] at post
  unfold bvs
  split at post <;> rename_i h <;> rw [h] <;> exact ⟨by rw [hv, post.1]; rfl, post.2⟩

/-! ## From VG's spec to RFC 8439 -/

/-- What VG's seal contract gives is RFC 8439's seal. -/
theorem vg_seal_rfc (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (ct : Slice U8)
    (hr : VG.Spec.ChaCha20Poly1305.encrypt (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) =
      (bvs ct.val, bvs tag.val)) :
    ct.length = inout.length ∧
      (bvs ct.val, bvs tag.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) := by
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  rw [spec.vg.vgSeal_eq _ _ _ _ hk hn] at hr
  refine ⟨?_, hr.symm⟩
  have hl := congrArg (fun p => p.1.length) hr
  simp only [chacha20poly1305.seal, spec.vg.length_encrypt _ _ _ _ hk hn, List.length_map] at hl
  exact hl.symm

/-- What VG's open contract gives: whether RFC 8439's tag is `tag`, and the
plaintext if it is, zeros if not. -/
theorem vg_open_rfc (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (valid : Bool) (pt : Slice U8)
    (hr : match VG.Spec.ChaCha20Poly1305.decrypt (bvs key.val) (bvs nonce.val) (bvs aad.val)
          (bvs inout.val) (bvs tag.val) with
      | some pt' => valid = true ∧ bvs pt.val = pt'
      | none => valid = false ∧ bvs pt.val = List.replicate inout.length 0) :
    let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val)
    valid = o.2 ∧ bvs pt.val = if o.2 then o.1 else List.replicate inout.length 0 := by
  have hk : (bvs key.val).length = 32 := by simp
  have hn : (bvs nonce.val).length = 12 := by simp
  rw [spec.vg.vgOpen_eq _ _ _ _ _ hk hn] at hr
  split at hr <;> simp_all

/-! ## The lengths at which a CPU without SVE2 runs VG's routines -/

/-- The lengths `seal_runs_vg` names, at which a CPU without SVE2 seals with
VG's NEON routine. -/
abbrev SealsNeon (len : Nat) : Prop := (577 ≤ len ∧ len ≤ 768) ∨ 897 ≤ len

/-- The lengths `open_runs_vg` names, at which a CPU without SVE2 opens with
VG's NEON routine. -/
abbrev OpensNeon (len : Nat) : Prop :=
  (129 ≤ len ∧ len ≤ 256) ∨ (449 ≤ len ∧ len ≤ 576) ∨ (641 ≤ len ∧ len ≤ 831) ∨ 961 ≤ len

theorem seal_runs_vg_eq (len : Usize) :
    low.aarch64.chacha20poly1305.seal_runs_vg len = ok (decide (SealsNeon len.val)) := by
  unfold low.aarch64.chacha20poly1305.seal_runs_vg SealsNeon
  split_ifs <;> simp only [ok.injEq] <;> symm <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;>
    scalar_tac

theorem open_runs_vg_eq (len : Usize) :
    low.aarch64.chacha20poly1305.open_runs_vg len = ok (decide (OpensNeon len.val)) := by
  unfold low.aarch64.chacha20poly1305.open_runs_vg OpensNeon
  split_ifs <;> simp only [ok.injEq] <;> symm <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;>
    scalar_tac

/-! ## The one pass on VG's routines -/

/-- On a CPU with SVE2, the one-pass seal leaves RFC 8439's ciphertext in
place and returns its tag over the AAD and it. -/
theorem chacha20_poly1305_seal_sve2_spec_of_runs (runs : AeadRuns) (t : low.aarch64.cpu.HaveSve2)
    (h : low.aarch64.cpu.HaveSve2.check = ok (some t)) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal
  simp only [h, bind_ok]
  apply WP.spec_mono (vg_chacha20_poly1305_seal_sve2_spec runs t key nonce aad inout had hl)
  rintro ⟨tag, ct⟩ hr
  exact vg_seal_rfc key nonce aad inout tag ct hr

/-- On a CPU with SVE2, the one-pass open returns whether RFC 8439's tag over
the AAD and the ciphertext is `tag`, leaving the plaintext in place if it is
and zeros if not. -/
theorem chacha20_poly1305_open_sve2_spec_of_runs (runs : AeadRuns) (t : low.aarch64.cpu.HaveSve2)
    (h : low.aarch64.cpu.HaveSve2.check = ok (some t)) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ := by
  unfold low.aarch64.chacha20poly1305.open
  simp only [h, bind_ok]
  apply WP.spec_mono (vg_chacha20_poly1305_open_sve2_spec runs t key nonce aad inout tag had hl)
  rintro ⟨valid, pt⟩ hr
  exact vg_open_rfc key nonce aad inout tag valid pt hr

/-- On a CPU without SVE2, the one-pass seal of a message whose length
`SealsNeon` names leaves RFC 8439's ciphertext in place and returns its tag
over the AAD and it. -/
theorem chacha20_poly1305_seal_neon_spec_of_runs (runs : AeadRuns) (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hv : SealsNeon inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.aarch64.chacha20poly1305.seal
  simp only [h, bind_ok, seal_runs_vg_eq, Slice.len_val, decide_eq_true hv, ↓reduceIte]
  apply WP.spec_mono (vg_chacha20_poly1305_seal_neon_spec runs key nonce aad inout had hl)
  rintro ⟨tag, ct⟩ hr
  exact vg_seal_rfc key nonce aad inout tag ct hr

/-- On a CPU without SVE2, the one-pass open of a message whose length
`OpensNeon` names returns whether RFC 8439's tag over the AAD and the
ciphertext is `tag`, leaving the plaintext in place if it is and zeros if
not. -/
theorem chacha20_poly1305_open_neon_spec_of_runs (runs : AeadRuns) (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hv : OpensNeon inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ := by
  unfold low.aarch64.chacha20poly1305.open
  simp only [h, bind_ok, open_runs_vg_eq, Slice.len_val, decide_eq_true hv, ↓reduceIte]
  apply WP.spec_mono (vg_chacha20_poly1305_open_neon_spec runs key nonce aad inout tag had hl)
  rintro ⟨valid, pt⟩ hr
  exact vg_open_rfc key nonce aad inout tag valid pt hr

end rind.aarch64
