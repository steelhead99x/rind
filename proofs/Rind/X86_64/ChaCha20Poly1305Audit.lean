module
public import Rind.X86_64.VgAeadAudit
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.HpkeWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64
open rind.x86_64.chacha20

theorem seal_ifma_spec (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.seal_ifma t key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ :=
  seal_ifma_spec_of_runs aeadRuns t key nonce aad inout had hl

theorem open_ifma_spec (t : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (had : aad.length < 2 ^ 63) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.x86_64.chacha20poly1305.open_ifma t key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.1 = o.2 ∧ bvs r.2.val = if o.2 then o.1 else List.replicate inout.length 0 ⦄ :=
  open_ifma_spec_of_runs aeadRuns t key nonce aad inout tag had hl

theorem seals (len : Nat) (h : RunsSeal len)
    (aad : Slice U8) : Seals aad len :=
  seals_of_runs aeadRuns len h aad

theorem opens (len : Nat) (h : RunsOpen len)
    (aad : Slice U8) : Opens aad len :=
  opens_of_runs aeadRuns len h aad

namespace witness
open rind.x86_64.symmetric

abbrev SealIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t)
abbrev OpenIfma := ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok (some t)

abbrev SealFacts := Entry ∧ Sse41 ∧ SealIfma
abbrev OpenFacts := Entry ∧ Sse41 ∧ OpenIfma

-- The IFMA branch needs neither the other one-pass ABI nor its lane certificates.
theorem sealsZero (h : SealFacts) : Seals (Array.repeat 0#usize 0#u8).to_slice 0 := by
  obtain ⟨he, ⟨s, hs⟩, t, ht⟩ := h
  refine ⟨he, ?_⟩
  intro _ key nonce inout hl hm
  have hlen : inout.len = 0#usize := UScalar.val_eq_imp _ _ hl
  simp only [low.x86_64.chacha20poly1305.seal, hlen, ht, hs, bind_ok]
  exact seal_ifma_spec t key nonce (Array.repeat 0#usize 0#u8).to_slice inout (by decide) (hl ▸ hm)

theorem opensZero (h : OpenFacts) : Opens (Array.repeat 0#usize 0#u8).to_slice 0 := by
  obtain ⟨he, ⟨s, hs⟩, t, ht⟩ := h
  refine ⟨he, ?_⟩
  intro _ key nonce inout tag hl hm
  have hlen : inout.len = 0#usize := UScalar.val_eq_imp _ _ hl
  simp only [low.x86_64.chacha20poly1305.open, hlen, ht, hs, bind_ok]
  exact open_ifma_dispatch_spec aeadRuns t key nonce (Array.repeat 0#usize 0#u8).to_slice inout tag (by decide) (hl ▸ hm)

private abbrev aeadKey := Array.repeat 32#usize 0#u8
private abbrev nonce := Array.repeat 12#usize 0#u8
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

theorem sealIfma (h : SealIfma) : hypotheses_of% seal_ifma_spec := by
  obtain ⟨t, _⟩ := h
  exact ⟨t, aeadKey, nonce, empty, empty, by decide, by decide, trivial⟩

theorem openIfma (h : OpenIfma) : hypotheses_of% open_ifma_spec := by
  obtain ⟨t, _⟩ := h
  exact ⟨t, aeadKey, nonce, empty, empty, Array.repeat 16#usize 0#u8, by decide, by decide, trivial⟩

theorem sealsDispatch (he : Entry) (hh : Held) (hs : Sse41)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t)) :
    hypotheses_of% seals := by
  obtain ⟨t, ht⟩ := hc
  refine ⟨0, ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht

theorem opensDispatch (he : Entry) (hh : Held) (hs : Sse41)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok (some t)) :
    hypotheses_of% opens := by
  obtain ⟨t, ht⟩ := hc
  refine ⟨0, ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht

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

theorem sender_seal_spec (h : RunsHmac512) (hs : SealFacts) : hypotheses_of% kdf.sender_seal_spec :=
  sender_seal_specOfEmpty h (sealsZero hs)

theorem recipient_open_spec (h : RunsHmac512) (hs : OpenFacts) : hypotheses_of% kdf.recipient_open_spec :=
  recipient_open_specOfEmpty h (opensZero hs)

theorem first_seal (h : RunsHmac512) (hs : SealFacts) : hypotheses_of% setup.first_seal :=
  first_sealOfEmpty h (sealsZero hs)

theorem first_open (h : RunsHmac512) (hs : OpenFacts) : hypotheses_of% setup.first_open :=
  first_openOfEmpty h (opensZero hs)

end hpke

end witness
end rind.x86_64
