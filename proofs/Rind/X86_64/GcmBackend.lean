module
public import Rind.X86_64.AesGcmApi
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric

theorem sealer_runs (h : RunsAesGcm) : RunsAes := by
  rcases h with h | h | h | h
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inr h.2⟩

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e := (sealer_runs h).1

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g ∧ AesIs alg key g.key

/-- Recover the arbitrary-accumulator contract without depending on a fused
seal or open kernel. VAES-256 uses the low powers of its table. -/
private theorem resumed {alg kw g} (hg : GcmReady alg kw g) :
    GhashOnSlices (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.gh := by
  rcases hg with ⟨_, _, _, _, hgt, ht, _⟩ | ⟨_, h, _, _, _, hh, hv⟩ | ⟨_, ht⟩
  · exact (hgt.clmulOf.ghashOf (small_toPoly _) ht).onSlices
  · rcases hv with ⟨_, vale, hgh, ht, _⟩ | ⟨t, token, hgh, hv, htc, _⟩
    · have hc : ClmulOf g.gh _ := .inr (.inr ⟨_, vale, hgh, rfl⟩)
      exact (hc.ghashOf (small_toPoly _) ht).onSlices
    · have hp := hh ▸ avx512Powers_of t h token hv
      rw [hgh]
      exact (avx512_ghashOf _ (small_toPoly _) t hp htc).onSlices
  · exact ht

/-- Translate each call independently. Both byte reversals are part of the proof. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  obtain ⟨hg, hk⟩ := hs
  apply gcm.methods_correct
  · intro c input hl
    exact aes_ctr_apply_spec d.alg d.key _ hk _ c input hl
  · intro xi blocks hu hl
    simp only [mid.aes_gcm.AesGcm.ghash, low.x86_64.ghash.Ghash.new, low.x86_64.ghash.zero,
      core.core_arch.x86.sse2._mm_setzero_si128, low.x86_64.ghash.Ghash.set_xi, byte_reverse_eq,
      core.slice.SliceArray.as_flattened, dite_eq_left hu, bind_ok]
    apply WP.spec_bind (resumed hg (blockBE xi.val) (Slice.from _ hu) (by rwa [Slice.length, Slice.from_val]))
    rintro y ⟨_, hy⟩
    simp only [low.x86_64.ghash.Ghash.xi, byte_reverse_eq, bind_ok, WP.spec_ok,
      gcm.poly, blockBE, load_store, reverseBytesQuad32_involutive]
    rw [Slice.from_val] at hy
    exact hy

end rind.x86_64
