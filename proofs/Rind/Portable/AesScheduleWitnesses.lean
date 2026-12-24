module
public import Rind.HypothesisWitness
public import Rind.Portable.AesSchedule
@[expose] public section

/-!
Inputs that meet the hypotheses of `Rind.Portable.AesSchedule`'s theorems. `admin/prove` copies
this module with it.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.portable.witness.schedule
open rind.portable.low.portable.aes_nohw

private abbrev block := Array.repeat 16#usize 0#u8
private abbrev bytes := block.to_slice
private abbrev key := bytes.val.map (·.bv)
private abbrev words := seqNat8ToSeqNat32LE key
private abbrev blocks := (Array.repeat 9#usize block).to_slice
private abbrev counter := reverseBytesQuad32 (loadBytes block.val)

private theorem valid : KeyLen .AES_128 bytes.length := .inl ⟨rfl, rfl⟩

private theorem iv : loadBytes block.val = reverseBytesQuad32 counter :=
  (reverseBytesQuad32_involutive _).symm

-- Bitslice the FIPS round keys directly, so cipher witnesses assume nothing about the key constructor.
private theorem schedule : ∃ k, ScheduleIs .AES_128 words k := by
  let ws := List.ofFn fun i : Fin 60 => (⟨keyWord .AES_128 words i.val⟩ : U32)
  refine WP.spec_exists (KeyIs.schedule (k := { words := .from ws (by simp [ws]), rounds := 10#usize }) ⟨rfl, ?_⟩)
  intro i hi
  change i < 44 at hi
  have h : i < ws.length := by simp [ws]; omega
  simp only [Array.from_val]
  rw [getElem!_pos ws i h]
  unfold ws
  rw [List.getElem_ofFn]

/-- An AES-128 key with its round keys, for the witnesses of theorems about the APIs above. -/
theorem zeroKey : ∃ k, ScheduleIs .AES_128 (seqNat8ToSeqNat32LE ((Array.repeat 16#usize 0#u8).val.map (·.bv))) k :=
  schedule

theorem new : hypotheses_of% aes_key_new_spec := ⟨.AES_128, bytes, valid, trivial⟩

theorem decNew : hypotheses_of% aes_dec_key_new_spec := new

theorem encrypt : hypotheses_of% aes_key_encrypt_block_spec := by
  obtain ⟨k, hk⟩ := schedule
  exact ⟨.AES_128, words, k, hk, block, trivial⟩

theorem decrypt : hypotheses_of% aes_dec_key_decrypt_block_spec := encrypt

-- Nine blocks and a byte: a whole batch on either lane count, a short one, and a partial block.
theorem ctr32 : hypotheses_of% aes_key_ctr32_spec := by
  obtain ⟨k, hk⟩ := schedule
  exact ⟨.AES_128, words, k, hk, counter, block, iv, (Array.repeat 145#usize 0#u8).to_slice, trivial⟩

theorem cbcEncrypt : hypotheses_of% aes_key_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := schedule
  exact ⟨.AES_128, key, k, hk, block, blocks, trivial⟩

theorem cbcDecrypt : hypotheses_of% aes_dec_key_cbc_decrypt_spec := cbcEncrypt

end rind.portable.witness.schedule
