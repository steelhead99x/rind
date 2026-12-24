module
public import Rind.Aarch64.VgAeadAudit
public import Rind.Aarch64.ChaCha20Poly1305
public import Rind.Aarch64.HpkeWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64
open rind.aarch64.chacha20

theorem chacha20_poly1305_seal_sve2_spec (t : low.aarch64.cpu.HaveSve2)
    (h : low.aarch64.cpu.HaveSve2.check = ok (some t)) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ :=
  chacha20_poly1305_seal_sve2_spec_of_runs aeadRuns t h key nonce aad inout had hl

theorem chacha20_poly1305_open_sve2_spec (t : low.aarch64.cpu.HaveSve2)
    (h : low.aarch64.cpu.HaveSve2.check = ok (some t)) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ :=
  chacha20_poly1305_open_sve2_spec_of_runs aeadRuns t h key nonce aad inout tag had hl

theorem chacha20_poly1305_seal_neon_spec (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hv : SealsNeon inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ :=
  chacha20_poly1305_seal_neon_spec_of_runs aeadRuns h key nonce aad inout hv had hl

theorem chacha20_poly1305_open_neon_spec (h : low.aarch64.cpu.HaveSve2.check = ok none)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (hv : OpensNeon inout.length)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.aarch64.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ :=
  chacha20_poly1305_open_neon_spec_of_runs aeadRuns h key nonce aad inout tag hv had hl

theorem seals {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Seals aad len :=
  seals_of_runs aeadRuns h len aad

theorem opens {s : Option low.aarch64.cpu.HaveSve2} (h : RunsChaCha20Poly1305 s) (len : Nat)
    (aad : Slice U8) :
    Opens aad len :=
  opens_of_runs aeadRuns h len aad

namespace witness
open rind.aarch64.symmetric

abbrev SealFacts := Entry ∧ SomeSve2
abbrev OpenFacts := SealFacts

theorem sealsZero (h : SealFacts) : Seals (Array.repeat 0#usize 0#u8).to_slice 0 := by
  obtain ⟨he, t, ht⟩ := h
  exact ⟨he, fun _ key nonce inout hl hm =>
    chacha20_poly1305_seal_sve2_spec t ht key nonce (Array.repeat 0#usize 0#u8).to_slice inout (by decide) (hl ▸ hm)⟩

theorem opensZero (h : OpenFacts) : Opens (Array.repeat 0#usize 0#u8).to_slice 0 := by
  obtain ⟨he, t, ht⟩ := h
  exact ⟨he, fun _ key nonce inout tag hl hm =>
    WP.spec_mono (chacha20_poly1305_open_sve2_spec t ht key nonce (Array.repeat 0#usize 0#u8).to_slice inout tag (by decide) (hl ▸ hm))
      (opens_of_vg key nonce (Array.repeat 0#usize 0#u8).to_slice inout tag _ rfl)⟩

private abbrev aeadKey := Array.repeat 32#usize 0#u8
private abbrev nonce := Array.repeat 12#usize 0#u8
private abbrev tag := Array.repeat 16#usize 0#u8
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem sealSve2 (h : SomeSve2) : hypotheses_of% chacha20_poly1305_seal_sve2_spec := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, aeadKey, nonce, bytes 0#usize, bytes 0#usize, by decide, by decide, trivial⟩

theorem openSve2 (h : SomeSve2) : hypotheses_of% chacha20_poly1305_open_sve2_spec := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, aeadKey, nonce, bytes 0#usize, bytes 0#usize, tag, by decide, by decide, trivial⟩

-- This length selects NEON for both sealing and opening.
private theorem neonLength : (bytes 704#usize).length = 704 := by
  rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
  rfl

theorem sealNeon (h : NoSve2) : hypotheses_of% chacha20_poly1305_seal_neon_spec :=
  ⟨h, aeadKey, nonce, bytes 0#usize, bytes 704#usize, by rw [neonLength]; decide, by decide, by rw [neonLength]; decide, trivial⟩

theorem openNeon (h : NoSve2) : hypotheses_of% chacha20_poly1305_open_neon_spec :=
  ⟨h, aeadKey, nonce, bytes 0#usize, bytes 704#usize, tag, by rw [neonLength]; decide, by decide, by rw [neonLength]; decide, trivial⟩

theorem sealsDispatch (he : Entry) (hh : Held) (hs : SomeSve2) : hypotheses_of% seals := by
  obtain ⟨t, ht⟩ := hs
  exact ⟨some t, ⟨he, hh, ht⟩, 0, bytes 0#usize, trivial⟩

theorem opensDispatch (he : Entry) (hh : Held) (hs : SomeSve2) : hypotheses_of% opens := by
  obtain ⟨t, ht⟩ := hs
  exact ⟨some t, ⟨he, hh, ht⟩, 0, bytes 0#usize, trivial⟩

theorem chachaSeal (h : SealFacts) : hypotheses_of% chacha20_poly1305_seal :=
  chachaSealOfEmpty (sealsZero h)

theorem chachaSealAppendTag (h : SealFacts) : hypotheses_of% chacha20_poly1305_seal_append_tag :=
  chachaSealAppendTagOfEmpty (sealsZero h)

theorem chachaSealVec (h : SealFacts) : hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  chachaSealVecOfEmpty (sealsZero h)

theorem chachaOpenTag (h : OpenFacts) : hypotheses_of% chacha20_poly1305_open_separate_tag :=
  chachaOpenTagOfEmpty (opensZero h)

theorem chachaOpen (h : OpenFacts) : hypotheses_of% chacha20_poly1305_open :=
  chachaOpenOfEmpty (opensZero h)

theorem randomNonceOpen (h : OpenFacts) : hypotheses_of% randomized_nonce_key_open :=
  randomNonceOpenOfEmpty (opensZero h)

namespace hpke

theorem sender_seal_spec (h : RunsSha512) (hs : SealFacts) : hypotheses_of% kdf.sender_seal_spec :=
  sender_seal_specOfEmpty h (sealsZero hs)

theorem recipient_open_spec (h : RunsSha512) (hs : OpenFacts) : hypotheses_of% kdf.recipient_open_spec :=
  recipient_open_specOfEmpty h (opensZero hs)

theorem first_seal (h : RunsSha512) (hs : SealFacts) : hypotheses_of% setup.first_seal :=
  first_sealOfEmpty h (sealsZero hs)

theorem first_open (h : RunsSha512) (hs : OpenFacts) : hypotheses_of% setup.first_open :=
  first_openOfEmpty h (opensZero hs)

end hpke

end witness
end rind.aarch64
