module
public import Rind.Aarch64.AesGcmApi
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.aarch64
open rind.aarch64.aes rind.aarch64.symmetric

theorem sealer_runs (h : RunsAesGcm) : RunsAes := h.1

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e := (sealer_runs h).1

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g ∧ AesIs alg key g.key

/-- The PMULL and NEON tables both resume from the hash so far. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  obtain ⟨hg, hk⟩ := hs
  apply gcm.methods_correct
  · intro c input hl
    exact aes_ctr_apply_spec d.alg d.key _ hk _ c input hl
  · intro xi blocks hu hl
    obtain ⟨y, hy, hp⟩ := add_dispatch d.H g.gh hg.1.table xi
      (Slice.from _ hu) (by rwa [Slice.length, Slice.from_val])
    simp only [mid.aes_gcm.AesGcm.ghash, low.aarch64.ghash.Ghash.new,
      core.slice.SliceArray.as_flattened, dite_eq_left hu, bind_ok, hy, WP.spec_ok, gcm.poly]
    rw [Slice.from_val] at hp
    exact hp

end rind.aarch64
