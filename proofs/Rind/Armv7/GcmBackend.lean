module
public import Rind.Armv7.AesGcmApi
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# What incremental AES-GCM needs of `mid/portable/aes_gcm.rs`

`AesGcm::ctr` builds one counter block and `AesGcm::ghash` resumes from any
accumulator, each through the `Parts` of the tier the key was built for. So the
steps' contract, `gcm.Correct`, follows from `PartsFor` alone, which
`Rind.Armv7.AesGcm` proves of every tier. `admin/prove` copies this module for
the portable backend and the MCUs, whose integer GHASH takes any length the API
does.
-/

namespace rind.armv7
open rind.armv7.aes rind.armv7.symmetric

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e :=
-- BEGIN armv7
  h.1
-- END armv7
  -- portable: h

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g

theorem sealer_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8) (hl : key.length = 4 * nk alg) :
    mid.aes_gcm.AesGcm.new key ⦃ g => SealerReady alg (bvs key.val) g ⦄ :=
  aes_gcm_new_spec h alg key (by cases alg <;> simp_all [nk, KeyLen])

/-- One CTR call from the block of the nonce and the count, on any tier. -/
private theorem parts_ctr {d : gcm.Spec} {S T : Type} {PI : mid.aes_gcm.Parts S T} {key : S}
    (hP : PartsFor d.alg d.kw PI key) {m : Nat} {count : U32} (hc : count.val = (1 + m) % 2 ^ 32)
    {ivec : Std.Array U8 16#usize}
    (hv : ivec.val = d.nonce.val ++ count.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8))
    {input : Slice U8} (hi : input.length ≤ 192 * 16) :
    PI.ctr key ivec input ⦃ r => gcm.Output d (16 * m) input.val r.2.val ⦄ := by
  have hJ : blockQ ivec = reverseBytesQuad32 (inc32 d.j m) := by
    rw [blockQ, hv, load_nonce_counter _ _ count rfl, gcm.counter_block d m _ hc]
  apply WP.spec_mono (hP.ctr _ ivec hJ input (by omega))
  rintro r ⟨-, hl, hb⟩
  exact ⟨hl, fun i hi => by rw [hb i hi, ksByte_inc]⟩

/-- One GHASH call from any accumulator, on any tier. -/
private theorem parts_ghash {d : gcm.Spec} {S T : Type} {PI : mid.aes_gcm.Parts S T} {key : S}
    (hP : PartsFor d.alg d.kw PI key) (xi : gcm.Block) (blocks : Slice gcm.Block)
    (hl : (blocks.val.flatMap (·.val)).length < 2 ^ 32) :
    (do let t ← PI.table key; PI.GhashInst.ghash t xi blocks) ⦃ out =>
      gcm.poly out = gcm.hash d (gcm.poly xi) (blocks.val.flatMap (·.val)) ⦄ := by
  obtain ⟨t, ht, hG⟩ := hP.table
  rw [ht, bind_ok]
  rw [length_flatMap16] at hl
  apply WP.spec_mono (hG xi blocks hl)
  intro r hr
  rw [gcm.hash_blocks]
  exact hr

/-- Both translated methods meet the steps' contract on whichever tier the key runs. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hg : SealerReady d.alg d.key g) :
    gcm.Correct d (2 ^ 32) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  cases g
  all_goals
    simp only [SealerReady, GcmReady] at hg
    -- portable: replace hg := portable_partsFor _ _ _ hg
    refine ⟨by decide, fun m count input hc hi => ?_, fun xi blocks _ hl => parts_ghash hg xi blocks hl⟩
    unfold mid.aes_gcm.AesGcm.ctr
    step*
    apply WP.spec_bind (parts_ctr hg hc ?_ hi)
    · rintro ⟨_, out⟩ ho
      exact (WP.spec_ok _).2 ho
    have hs : s.length = 16 := by simp [Slice.length, s_post]
    have hv := (n_post4 n1 c1 (by simp [n1_post, s1_post]) (by simp [c1_post, s2_post, hs])).1
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hv, List.length_append]; simp [n1_post, s1_post, c1_post, s2_post]),
      hv, n1_post, s1_post, c1_post, s2_post, Array.val_to_slice, Array.val_to_slice, a_post]

end rind.armv7
