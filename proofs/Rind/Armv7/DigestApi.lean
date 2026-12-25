module
public import Rind.Armv7.Sha
public import Rind.Armv7.DigestDispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7

/-- A public SHA-256 context that has absorbed `p`. -/
def Sha256ContextOf (p : List U8) (c : high.digest.Context) : Prop :=
  c.algorithm = .SHA256 ∧ match c.state with
    | .Fresh => p = []
    | .Started (.Sha256 h) => Sha256Ctx p h.context
    | _ => False

/-- `digest::digest(&SHA256, data)`, also used when finishing a fresh context. -/
theorem sha256_digest (hb : Sha256Blocks) (data : Slice U8) (hl : data.length ≤ maxInput)
    (hsl : data.length < 2 ^ 32) :
    high.digest.digest .SHA256 data ⦃ d =>
      outLen d.id = 32 ∧ digestBytes d = sha256.hash (bv data.val) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  unfold high.digest.digest
  rw [he, bind_ok]
  simp only [high.digest.Algorithm.hash, high.hash.Hash.hash.default]
  apply WP.spec_bind (sha256_hashSpec hb).initial
  intro s hs
  simpa using (sha256_hashSpec hb).finish_with [] s data hs (by simpa using hl) hsl

/-- `Context::new(&SHA256)` starts a fresh hash. -/
theorem sha256_context_new :
    high.digest.Context.new .SHA256 ⦃ c => c = { algorithm := .SHA256, state := .Fresh } ⦄ := by
  simp [high.digest.Context.new, WP.spec_ok]

private theorem sha256_variant_new :
    high.hash.Sha256Context.Insts.RindHighDigestVariant.NEW ⦃ c => Sha256Ctx [] c ⦄ := by
  unfold high.hash.Sha256Context.Insts.RindHighDigestVariant.NEW mid.sha2.Sha256Context.new
  step with sha256_new_spec as ⟨s, hs⟩
  step with sha256_resume_spec [] s hs as ⟨c, hc⟩
  exact hc

/-- `Context::update` includes both starting the hash and crossing block boundaries. -/
theorem sha256_context_update (hb : Sha256Blocks) (p : List U8) (c : high.digest.Context)
    (hc : Sha256ContextOf p c) (data : Slice U8) (hl : p.length + data.length ≤ maxInput)
    (hsl : data.length < 2 ^ 32) :
    high.digest.Context.update c data ⦃ c' => Sha256ContextOf (p ++ data.val) c' ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | ⟨h | h | h | h | h | h | h | h | h⟩ <;> simp only at hc
  · subst p
    unfold high.digest.Context.update high.digest.State.update high.digest.Algorithm.start
      high.digest.Hashing.start
    simp only [Std.bind_assoc]
    step with sha256_variant_new as ⟨c, hc⟩
    simp only [high.hash.Sha256Context.Insts.RindHighDigestVariant.state, bind_ok]
    step with (sha256_hashSpec hb).update [] c data hc hl hsl as ⟨c', hc'⟩
    exact ⟨rfl, hc'⟩
  · unfold high.digest.Context.update high.digest.State.update high.digest.Hashing.update
    simp only [Std.bind_assoc]
    step with (sha256_hashSpec hb).update p _ data hc hl hsl as ⟨c', hc'⟩
    exact ⟨rfl, hc'⟩

/-- `Context::finish` returns the digest. -/
theorem sha256_context_finish (hb : Sha256Blocks) (p : List U8) (c : high.digest.Context)
    (hc : Sha256ContextOf p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.finish c ⦃ d =>
      outLen d.id = 32 ∧ digestBytes d = sha256.hash (bv p) ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | ⟨h | h | h | h | h | h | h | h | h⟩ <;> simp only at hc
  · subst p
    apply high.digest.Context.finish_fresh
    apply WP.spec_mono (sha256_digest hb _ (by simp [Slice.length]) (by simp [Slice.length]))
    rintro d ⟨hLen, hBytes⟩
    exact ⟨hLen, by simpa using hBytes⟩
  · obtain ⟨e, he⟩ := hb.entry
    unfold high.digest.Context.finish high.digest.State.finish high.digest.Hashing.finish
    rw [he, bind_ok]
    exact (sha256_hashSpec hb).finish p _ hc hl

private theorem sha256_context_updates (hb : Sha256Blocks) (chunks : List (Slice U8))
    (c : high.digest.Context) (p : List U8) (hc : Sha256ContextOf p c)
    (hl : (p ++ chunks.flatMap (·.val)).length ≤ maxInput)
    (hsl : ∀ b ∈ chunks, b.length < 2 ^ 32) :
    chunks.foldlM high.digest.Context.update c ⦃ c' =>
      Sha256ContextOf (p ++ chunks.flatMap (·.val)) c' ⦄ := by
  induction chunks generalizing c p with
  | nil => simpa [pure_tc_eq, WP.spec_ok] using hc
  | cons b bs ih =>
    simp only [List.foldlM_cons, List.flatMap_cons]
    have hUpdate : p.length + b.length ≤ maxInput := by
      simp only [List.flatMap_cons, List.length_append, Slice.length] at hl ⊢
      omega
    step with sha256_context_update hb p c hc b hUpdate (hsl b (by simp)) as ⟨c', hc'⟩
    simpa [List.append_assoc] using ih c' (p ++ b.val) hc' (by simpa [List.append_assoc] using hl)
      (fun b' hb' => hsl b' (by simp [hb']))

/-- The public SHA-256 context hashes any partition of a FIPS 180-4 message
into slices that each fit armv7's address space. -/
theorem sha256_context (hb : Sha256Blocks) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length ≤ maxInput) (hsl : ∀ b ∈ chunks, b.length < 2 ^ 32) :
    (do
      let c ← high.digest.Context.new .SHA256
      let c ← chunks.foldlM high.digest.Context.update c
      let d ← high.digest.Context.finish c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ bytes =>
        bytes.length = 32 ∧ bv bytes.val = sha256.hash (bv (chunks.flatMap (·.val))) ⦄ := by
  step with sha256_context_new as ⟨c, hc⟩
  have hFresh : Sha256ContextOf [] c := by rw [hc]; exact ⟨rfl, rfl⟩
  step with sha256_context_updates hb chunks c [] hFresh (by simpa using hl) hsl as ⟨c', hc'⟩
  apply WP.spec_bind (sha256_context_finish hb _ c' hc' (by simpa using hl))
  rintro d ⟨hLen, hBytes⟩
  apply WP.spec_mono (digest_as_ref_spec d)
  rintro bytes ⟨hLen', hBytes'⟩
  exact ⟨hLen'.trans hLen, by simpa using hBytes'.trans hBytes⟩

/-- A public SHA-1 context that has absorbed `p`. -/
def Sha1ContextOf (p : List U8) (c : high.digest.Context) : Prop :=
  c.algorithm = .SHA1 ∧ match c.state with
    | .Fresh => p = []
    | .Started (.Sha1 h) => Sha1Ctx p h.context
    | _ => False

/-- `digest::digest(&SHA1, data)`, also used when finishing a fresh context. -/
theorem sha1_digest (hb : Sha1Blocks) (data : Slice U8) (hl : data.length ≤ maxInput)
    (hsl : data.length < 2 ^ 32) :
    high.digest.digest .SHA1 data ⦃ d =>
      outLen d.id = 20 ∧ digestBytes d = sha1.hash (bv data.val) ⦄ := by
  obtain ⟨e, he⟩ := hb.entry
  unfold high.digest.digest
  rw [he, bind_ok]
  simp only [high.digest.Algorithm.hash, high.hash.Hash.hash.default]
  apply WP.spec_bind (sha1_hashSpec hb).initial
  intro s hs
  simpa using (sha1_hashSpec hb).finish_with [] s data hs (by simpa using hl) hsl

/-- `Context::new(&SHA1)` starts a fresh hash. -/
theorem sha1_context_new :
    high.digest.Context.new .SHA1 ⦃ c => c = { algorithm := .SHA1, state := .Fresh } ⦄ := by
  simp [high.digest.Context.new, WP.spec_ok]

private theorem sha1_variant_new :
    high.hash.Sha1Context.Insts.RindHighDigestVariant.NEW ⦃ c => Sha1Ctx [] c ⦄ := by
  unfold high.hash.Sha1Context.Insts.RindHighDigestVariant.NEW mid.sha1.Sha1Context.new
  step with sha1_new_spec as ⟨s, hs⟩
  step with sha1_resume_spec [] s hs as ⟨c, hc⟩
  exact hc

/-- `Context::update` includes both starting the hash and crossing block boundaries. -/
theorem sha1_context_update (hb : Sha1Blocks) (p : List U8) (c : high.digest.Context)
    (hc : Sha1ContextOf p c) (data : Slice U8) (hl : p.length + data.length ≤ maxInput)
    (hsl : data.length < 2 ^ 32) :
    high.digest.Context.update c data ⦃ c' => Sha1ContextOf (p ++ data.val) c' ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | ⟨h | h | h | h | h | h | h | h | h⟩ <;> simp only at hc
  · subst p
    unfold high.digest.Context.update high.digest.State.update high.digest.Algorithm.start
      high.digest.Hashing.start
    simp only [Std.bind_assoc]
    step with sha1_variant_new as ⟨c, hc⟩
    simp only [high.hash.Sha1Context.Insts.RindHighDigestVariant.state, bind_ok]
    step with (sha1_hashSpec hb).update [] c data hc hl hsl as ⟨c', hc'⟩
    exact ⟨rfl, hc'⟩
  · unfold high.digest.Context.update high.digest.State.update high.digest.Hashing.update
    simp only [Std.bind_assoc]
    step with (sha1_hashSpec hb).update p _ data hc hl hsl as ⟨c', hc'⟩
    exact ⟨rfl, hc'⟩

/-- `Context::finish` returns the digest. -/
theorem sha1_context_finish (hb : Sha1Blocks) (p : List U8) (c : high.digest.Context)
    (hc : Sha1ContextOf p c) (hl : p.length ≤ maxInput) :
    high.digest.Context.finish c ⦃ d =>
      outLen d.id = 20 ∧ digestBytes d = sha1.hash (bv p) ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | ⟨h | h | h | h | h | h | h | h | h⟩ <;> simp only at hc
  · subst p
    apply high.digest.Context.finish_fresh
    apply WP.spec_mono (sha1_digest hb _ (by simp [Slice.length]) (by simp [Slice.length]))
    rintro d ⟨hLen, hBytes⟩
    exact ⟨hLen, by simpa using hBytes⟩
  · obtain ⟨e, he⟩ := hb.entry
    unfold high.digest.Context.finish high.digest.State.finish high.digest.Hashing.finish
    rw [he, bind_ok]
    exact (sha1_hashSpec hb).finish p _ hc hl

private theorem sha1_context_updates (hb : Sha1Blocks) (chunks : List (Slice U8))
    (c : high.digest.Context) (p : List U8) (hc : Sha1ContextOf p c)
    (hl : (p ++ chunks.flatMap (·.val)).length ≤ maxInput)
    (hsl : ∀ b ∈ chunks, b.length < 2 ^ 32) :
    chunks.foldlM high.digest.Context.update c ⦃ c' =>
      Sha1ContextOf (p ++ chunks.flatMap (·.val)) c' ⦄ := by
  induction chunks generalizing c p with
  | nil => simpa [pure_tc_eq, WP.spec_ok] using hc
  | cons b bs ih =>
    simp only [List.foldlM_cons, List.flatMap_cons]
    have hUpdate : p.length + b.length ≤ maxInput := by
      simp only [List.flatMap_cons, List.length_append, Slice.length] at hl ⊢
      omega
    step with sha1_context_update hb p c hc b hUpdate (hsl b (by simp)) as ⟨c', hc'⟩
    simpa [List.append_assoc] using ih c' (p ++ b.val) hc' (by simpa [List.append_assoc] using hl)
      (fun b' hb' => hsl b' (by simp [hb']))

/-- The public SHA-1 context hashes any partition of a FIPS 180-4 message
into slices that each fit armv7's address space. -/
theorem sha1_context (hb : Sha1Blocks) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length ≤ maxInput) (hsl : ∀ b ∈ chunks, b.length < 2 ^ 32) :
    (do
      let c ← high.digest.Context.new .SHA1
      let c ← chunks.foldlM high.digest.Context.update c
      let d ← high.digest.Context.finish c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ bytes =>
        bytes.length = 20 ∧ bv bytes.val = sha1.hash (bv (chunks.flatMap (·.val))) ⦄ := by
  step with sha1_context_new as ⟨c, hc⟩
  have hFresh : Sha1ContextOf [] c := by rw [hc]; exact ⟨rfl, rfl⟩
  step with sha1_context_updates hb chunks c [] hFresh (by simpa using hl) hsl as ⟨c', hc'⟩
  apply WP.spec_bind (sha1_context_finish hb _ c' hc' (by simpa using hl))
  rintro d ⟨hLen, hBytes⟩
  apply WP.spec_mono (digest_as_ref_spec d)
  rintro bytes ⟨hLen', hBytes'⟩
  exact ⟨hLen'.trans hLen, by simpa using hBytes'.trans hBytes⟩

end rind.armv7
