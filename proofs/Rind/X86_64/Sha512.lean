module
public import Rind.X86_64.Sha512Context
public import Rind.X86_64.DigestDispatch
public import Rind.X86_64.Sha
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The SHA-512 family, proven from rind's digest API to the block routine's contract

`sha512_family_digest` and `sha512_family_context` state what the digest API
returns for SHA-384, SHA-512, and SHA-512/256, in terms of `Rind.Sha2`'s spec,
through the dispatch `Rind.X86_64.DigestDispatch` models, over the
contexts `Rind.X86_64.Sha512Context` proves. `admin/prove` writes the
aarch64 proof from this file by renaming the target.
-/

namespace rind.x86_64

theorem sha384_initial_spec :
    mid.sha2.Sha384Context.INITIAL ⦃ st => st.h.val = sha384Iv ∧ st.nblocks.val = 0 ⦄ := by
  simp [mid.sha2.Sha384Context.INITIAL, mid.sha2.Sha512State.with_h]
  rfl

theorem sha512_256_initial_spec :
    mid.sha2.Sha512_256Context.INITIAL ⦃ st => st.h.val = sha512_256Iv ∧ st.nblocks.val = 0 ⦄ := by
  simp [mid.sha2.Sha512_256Context.INITIAL, mid.sha2.Sha512State.with_h]
  rfl

theorem sha384_truncate_spec (a : Std.Array U8 64#usize) :
    mid.sha2.Sha384Context.truncate a ⦃ t => t.val = a.val.take 48 ⦄ := by
  have ha : (a.val).length = 64 := a.property
  simp [mid.sha2.Sha384Context.truncate, core.slice.Slice.first_chunk, lift, Array.to_slice, ha,
    core.option.Option.unwrap]

theorem sha512_256_truncate_spec (a : Std.Array U8 64#usize) :
    mid.sha2.Sha512_256Context.truncate a ⦃ t => t.val = a.val.take 32 ⦄ := by
  have ha : (a.val).length = 64 := a.property
  simp [mid.sha2.Sha512_256Context.truncate, core.slice.Slice.first_chunk, lift, Array.to_slice, ha,
    core.option.Option.unwrap]

/-- A digest's bytes are the value it was built from, at its algorithm's length. -/
theorem digest_new_as_ref' (alg : high.digest.Algorithm) (v : Slice U8)
    (n : Usize) (hv : high.digest.Algorithm.output_len alg = ok n) (hn : n.val = v.length)
    (h64 : v.length ≤ 64) :
    high.digest.Digest.new alg v ⦃ d =>
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b => b.val = v.val ⦄ ⦄ := by
  unfold high.digest.Digest.new high.digest.Digest.zeroed high.digest.Digest.as_mut
  have hlen : alg.output_len ⦃ x => x = n ⦄ := by simp [hv]
  step with hlen as ⟨x, hx⟩
  subst hx
  step as ⟨sb, hs, hsl, hback⟩
  obtain ⟨s, back⟩ := sb
  simp only at hs hsl hback ⊢
  step as ⟨s1, hs1⟩
  unfold high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref
  step with hlen as ⟨y, hy⟩
  subst hy
  step as ⟨b, hb, hbl⟩
  have hz : ((Std.Array.repeat 64#usize 0#u8).val).length = 64 := by simp
  rw [hb, Array.val_to_slice, hback, hs1, List.slice, List.drop_zero, Nat.sub_zero, hn]
  have := take_setSlice! (Std.Array.repeat 64#usize 0#u8).val v.val 0 (by simp only [Slice.length] at h64; omega)
  simpa using this

theorem digest_new_as_ref (alg : high.digest.Algorithm) (v : Slice U8)
    (n : Usize) (hv : high.digest.Algorithm.output_len alg = ok n) (hn : n.val = v.length)
    (h64 : v.length ≤ 64) :
    (do
      let d ← high.digest.Digest.new alg v
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b => b.val = v.val ⦄ := by
  step with digest_new_as_ref' alg v n hv hn h64 as ⟨d, hd⟩
  exact hd

/-- `finish_with` from an initial value hashes the message. -/
theorem finish_initial_spec (h : RunsSha512) (iv : List U64) (st : mid.sha2.Sha512State)
    (hh : st.h.val = iv) (hn : st.nblocks.val = 0) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.finish_with st data ⦃ r => r.val = sha512Words iv data.val ⦄ := by
  apply WP.spec_mono (finish_with_spec h st data /- armv7: h32 -/)
  intro r hr
  rw [hr, hh, hn, sha512Words, show sha512Pad data.val = [] ++ padAfter 0 data.val from
    pad_append [] data.val rfl]
  simp

/-! ## The digest API, `high::digest`, through the modelled dispatch -/

/-- SHA-512 of `data` in one call: `digest(&SHA512, data)`'s bytes. -/
theorem sha512_digest' (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    high.digest.digest .SHA512 data ⦃ d =>
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b => b.val = sha512 data.val ⦄ ⦄ := by
  unfold high.digest.digest high.digest.Algorithm.hash
  simp only [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.initial,
    high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.finish_with,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
  step*
  step with sha512_initial_spec as ⟨st, hh, hn⟩
  step with finish_initial_spec h _ st hh hn data /- armv7: h32 -/ as ⟨r, hr⟩
  step as ⟨sl, hsl⟩
  have hl : sl.length = 64 := by simp [hsl]
  apply WP.spec_mono (digest_new_as_ref' .SHA512 sl 64#usize rfl (by simp [hl]) (by simp [hl]))
  intro d hd
  apply WP.spec_mono hd
  intro b hb
  rw [hb, hsl, Array.val_to_slice, hr, sha512]

/-- SHA-384 of `data` in one call: `digest(&SHA384, data)`'s bytes. -/
theorem sha384_digest' (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    high.digest.digest .SHA384 data ⦃ d =>
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b => b.val = sha384 data.val ⦄ ⦄ := by
  unfold high.digest.digest high.digest.Algorithm.hash
  simp only [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.initial,
    high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.finish_with,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
  step*
  step with sha384_initial_spec as ⟨st, hh, hn⟩
  step with finish_initial_spec h _ st hh hn data /- armv7: h32 -/ as ⟨r, hr⟩
  step with sha384_truncate_spec as ⟨t, ht⟩
  step as ⟨sl, hsl⟩
  have hl : sl.length = 48 := by simp [hsl]
  apply WP.spec_mono (digest_new_as_ref' .SHA384 sl 48#usize rfl (by simp [hl]) (by simp [hl]))
  intro d hd
  apply WP.spec_mono hd
  intro b hb
  rw [hb, hsl, Array.val_to_slice, ht, hr, sha384]

/-- SHA-512/256 of `data` in one call: `digest(&SHA512_256, data)`'s bytes. -/
theorem sha512_256_digest' (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    high.digest.digest .SHA512_256 data ⦃ d =>
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b =>
        b.val = sha512_256 data.val ⦄ ⦄ := by
  unfold high.digest.digest high.digest.Algorithm.hash
  simp only [high.digest.SHA512_256]
  step*
  step with sha512_256_initial_spec as ⟨st, hh, hn⟩
  step with finish_initial_spec h _ st hh hn data /- armv7: h32 -/ as ⟨r, hr⟩
  step with sha512_256_truncate_spec as ⟨t, ht⟩
  apply WP.spec_mono (digest_new_as_ref' .SHA512_256 _ 32#usize rfl (by simp) (by simp))
  intro d hd
  apply WP.spec_mono hd
  intro b hb
  rw [hb, Array.val_to_slice, ht, hr, sha512_256]

/-- SHA-512 of `data` in one call, as bytes. -/
theorem sha512_digest (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    (do
      let d ← high.digest.digest .SHA512 data
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b => b.val = sha512 data.val ⦄ := by
  step with sha512_digest' h data /- armv7: h32 -/ as ⟨d, hd⟩
  exact hd

/-- SHA-384 of `data` in one call, as bytes. -/
theorem sha384_digest (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    (do
      let d ← high.digest.digest .SHA384 data
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b => b.val = sha384 data.val ⦄ := by
  step with sha384_digest' h data /- armv7: h32 -/ as ⟨d, hd⟩
  exact hd

/-- SHA-512/256 of `data` in one call, as bytes. -/
theorem sha512_256_digest (h : RunsSha512) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    (do
      let d ← high.digest.digest .SHA512_256 data
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b =>
      b.val = sha512_256 data.val ⦄ := by
  step with sha512_256_digest' h data /- armv7: h32 -/ as ⟨d, hd⟩
  exact hd

/-- What each SHA-512 family algorithm of the digest API computes. -/
def sha512Family : high.digest.Algorithm → Option (List U8 → List U8)
  | .SHA384 => some sha384
  | .SHA512 => some sha512
  | .SHA512_256 => some sha512_256
  | _ => none

/-- A digest context's state, of `algorithm` in the SHA-512 family, that has hashed `m`. -/
def StateHashed (s : high.digest.State) (algorithm : high.digest.Algorithm) (m : List U8) :
    Prop :=
  match s, algorithm with
  | .Fresh, .SHA384 => m = []
  | .Fresh, .SHA512 => m = []
  | .Fresh, .SHA512_256 => m = []
  | .Started (.Sha384 hs), .SHA384 => Hashed sha384Iv hs.context.inner m
  | .Started (.Sha512 hs), .SHA512 => Hashed sha512Iv hs.context m
  | .Started (.Sha512_256 hs), .SHA512_256 => Hashed sha512_256Iv hs.context.inner m
  | _, _ => False

/-- A digest context of `algorithm`, in the SHA-512 family, that has hashed `m`. -/
def ContextHashed (c : high.digest.Context) (algorithm : high.digest.Algorithm) (m : List U8) :
    Prop :=
  c.algorithm = algorithm ∧ StateHashed c.state algorithm m

theorem sha384_variant_new :
    high.hash.Sha384Context.Insts.RindHighDigestVariant.NEW ⦃ c => Hashed sha384Iv c.inner [] ⦄ := by
  simp only [high.hash.Sha384Context.Insts.RindHighDigestVariant.NEW, mid.sha2.Sha384Context.new,
    mid.sha2.Sha384Context.resume]
  step with sha384_initial_spec as ⟨st, hh, hn⟩
  step with resume_spec _ st hh hn as ⟨c, hc⟩
  simpa using hc

theorem sha512_variant_new :
    high.hash.Sha512Context.Insts.RindHighDigestVariant.NEW ⦃ c => Hashed sha512Iv c [] ⦄ := by
  simp only [high.hash.Sha512Context.Insts.RindHighDigestVariant.NEW, mid.sha2.Sha512Context.new]
  step with sha512_initial_spec as ⟨st, hh, hn⟩
  step with resume_spec _ st hh hn as ⟨c, hc⟩
  simpa using hc

theorem sha512_256_variant_new :
    high.digest.Sha512_256Context.Insts.RindHighDigestVariant.NEW ⦃ c =>
      Hashed sha512_256Iv c.inner [] ⦄ := by
  simp only [high.digest.Sha512_256Context.Insts.RindHighDigestVariant.NEW,
    mid.sha2.Sha512_256Context.new]
  step with sha512_256_initial_spec as ⟨st, hh, hn⟩
  step with resume_spec _ st hh hn as ⟨c, hc⟩
  simpa using hc

/-- `Context::new` starts a context that has hashed nothing. -/
theorem context_new (algorithm : high.digest.Algorithm) (f : List U8 → List U8)
    (hf : sha512Family algorithm = some f) :
    high.digest.Context.new algorithm ⦃ c => ContextHashed c algorithm [] ⦄ := by
  cases algorithm <;> simp only [sha512Family, reduceCtorEq] at hf <;>
    simp [high.digest.Context.new, ContextHashed, StateHashed]

/-- `Context::update` adds `data` to what the context has hashed, starting the
hash on the first. -/
theorem context_update (h : RunsSha512) (c : high.digest.Context) (algorithm : high.digest.Algorithm)
    (m : List U8) (data : Slice U8) (hc : ContextHashed c algorithm m)
    (hl : m.length + data.length < 2 ^ 64) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    high.digest.Context.update c data ⦃ c' => ContextHashed c' algorithm (m ++ data.val) ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  unfold high.digest.Context.update high.digest.State.update high.digest.Hashing.update
  rcases s with _ | ⟨hs | hs | hs | hs | hs | hs | hs | hs | hs⟩ <;> cases a <;>
    simp only [StateHashed] at hc
  · subst hc
    simp only [high.digest.Algorithm.start, high.digest.Hashing.start]
    step with sha384_variant_new as ⟨c0, hc0⟩
    simp only [high.hash.Sha384Context.Insts.RindHighDigestVariant.state, bind_ok]
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha384Context.update]
    step with context_update_spec h _ _ _ data hc0 (by simpa using hl) /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed,
      high.hash.Sha384Context.Insts.RindHighDigestVariant.state] using hc'
  · subst hc
    simp only [high.digest.Algorithm.start, high.digest.Hashing.start]
    step with sha512_variant_new as ⟨c0, hc0⟩
    simp only [high.hash.Sha512Context.Insts.RindHighDigestVariant.state, bind_ok]
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.update]
    step with context_update_spec h _ _ _ data hc0 (by simpa using hl) /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed,
      high.hash.Sha512Context.Insts.RindHighDigestVariant.state] using hc'
  · subst hc
    simp only [high.digest.Algorithm.start, high.digest.Hashing.start]
    step with sha512_256_variant_new as ⟨c0, hc0⟩
    simp only [high.digest.Sha512_256Context.Insts.RindHighDigestVariant.state, bind_ok]
    simp only [high.digest.Sha512_256Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha512_256Context.update]
    step with context_update_spec h _ _ _ data hc0 (by simpa using hl) /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed,
      high.digest.Sha512_256Context.Insts.RindHighDigestVariant.state] using hc'
  · simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha384Context.update]
    step with context_update_spec h _ _ _ data hc hl /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed] using hc'
  · simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.update]
    step with context_update_spec h _ _ _ data hc hl /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed] using hc'
  · simp only [high.digest.Sha512_256Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha512_256Context.update]
    step with context_update_spec h _ _ _ data hc hl /- armv7: h32 -/ as ⟨c', hc'⟩
    simpa [ContextHashed, StateHashed] using hc'

/-- `Context::finish` returns the digest of what the context has hashed. -/
theorem context_finish (h : RunsSha512) (c : high.digest.Context) (algorithm : high.digest.Algorithm)
    (f : List U8 → List U8) (hf : sha512Family algorithm = some f) (m : List U8)
    (hc : ContextHashed c algorithm m) :
    (do
      let d ← high.digest.Context.finish c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b => b.val = f m ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | ⟨hs | hs | hs | hs | hs | hs | hs | hs | hs⟩ <;> cases a <;>
    simp only [StateHashed, sha512Family, Option.some.injEq] at hc hf <;> subst hf
  · subst hc
    apply WP.spec_bind (high.digest.Context.finish_fresh .SHA384
      (P := fun d => high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b => b.val = sha384 [] ⦄)
      (WP.spec_mono (sha384_digest' h _ /- armv7: (by decide) -/) fun d hd => by simpa using hd))
    exact fun _ hd => hd
  · subst hc
    apply WP.spec_bind (high.digest.Context.finish_fresh .SHA512
      (P := fun d => high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b => b.val = sha512 [] ⦄)
      (WP.spec_mono (sha512_digest' h _ /- armv7: (by decide) -/) fun d hd => by simpa using hd))
    exact fun _ hd => hd
  · subst hc
    apply WP.spec_bind (high.digest.Context.finish_fresh .SHA512_256
      (P := fun d => high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d ⦃ b =>
          b.val = sha512_256 [] ⦄)
      (WP.spec_mono (sha512_256_digest' h _ /- armv7: (by decide) -/) fun d hd => by simpa using hd))
    exact fun _ hd => hd
  all_goals unfold high.digest.Context.finish high.digest.State.finish high.digest.Hashing.finish
  · simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.finish, mid.sha2.Sha384Context.finish,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
    step*
    step with context_finish_spec h _ _ _ hc as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    have hl : sl.length = 48 := by simp [hsl]
    step with digest_new_as_ref' .SHA384 sl 48#usize rfl (by simp [hl]) (by simp [hl])
      as ⟨d, hd⟩
    apply WP.spec_mono hd
    intro b hb
    rw [hb, hsl, Array.val_to_slice, ht, hr, sha384]
  · simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.finish,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
    step*
    step with context_finish_spec h _ _ _ hc as ⟨r, hr⟩
    step as ⟨sl, hsl⟩
    have hl : sl.length = 64 := by simp [hsl]
    step with digest_new_as_ref' .SHA512 sl 64#usize rfl (by simp [hl]) (by simp [hl])
      as ⟨d, hd⟩
    apply WP.spec_mono hd
    intro b hb
    rw [hb, hsl, Array.val_to_slice, hr, sha512]
  · simp only [high.digest.Sha512_256Context.Insts.RindHighHashHashContext.finish,
      mid.sha2.Sha512_256Context.finish, high.digest.SHA512_256]
    step*
    step with context_finish_spec h _ _ _ hc as ⟨r, hr⟩
    step with sha512_256_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    have hl : sl.length = 32 := by simp [hsl]
    step with digest_new_as_ref' .SHA512_256 sl 32#usize rfl (by simp [hl]) (by simp [hl])
      as ⟨d, hd⟩
    apply WP.spec_mono hd
    intro b hb
    rw [hb, hsl, Array.val_to_slice, ht, hr, sha512_256]

/-- Updating a context with each chunk in turn adds their concatenation. -/
theorem context_updates (h : RunsSha512) (algorithm : high.digest.Algorithm)
    (chunks : List (Slice U8)) (c : high.digest.Context) (m : List U8)
    (hc : ContextHashed c algorithm m) (hl : m.length + (chunks.flatMap (·.val)).length < 2 ^ 64)
    /- armv7: (h32 : ∀ b ∈ chunks, b.length < 2 ^ 32) -/ :
    chunks.foldlM high.digest.Context.update c ⦃ c' =>
      ContextHashed c' algorithm (m ++ chunks.flatMap (·.val)) ⦄ := by
  induction chunks generalizing c m with
  | nil =>
    show (ok c : Result _) ⦃ c' => ContextHashed c' algorithm (m ++ []) ⦄
    simpa [WP.spec_ok] using hc
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.flatMap_cons, List.length_append] at hl ⊢
    step with context_update h c algorithm m x hc (by simp only [Slice.length]; omega)
      /- armv7: (h32 x (by simp)) -/ as ⟨c', hc'⟩
    apply WP.spec_mono (ih c' _ hc' (by simp only [List.length_append]; omega)
      /- armv7: (fun b hb => h32 b (List.mem_cons_of_mem _ hb)) -/)
    intro r hr
    simpa [List.append_assoc] using hr

/-- The SHA-512 family through a context: `Context::new`, an `update` with each
of `chunks` in turn, and `finish` return the hash of their concatenation, for
any message shorter than 2^64 bytes. On armv7 each individual chunk must be
shorter than 2^32 bytes. -/
theorem sha512_family_context (h : RunsSha512) (algorithm : high.digest.Algorithm)
    (f : List U8 → List U8) (hf : sha512Family algorithm = some f) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length < 2 ^ 64)
    /- armv7: (h32 : ∀ b ∈ chunks, b.length < 2 ^ 32) -/ :
    (do
      let c ← high.digest.Context.new algorithm
      let c ← chunks.foldlM high.digest.Context.update c
      let d ← high.digest.Context.finish c
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b =>
      b.val = f (chunks.flatMap (·.val)) ⦄ := by
  step with context_new algorithm f hf as ⟨c, hc⟩
  step with context_updates h algorithm chunks c [] hc (by simpa using hl) /- armv7: h32 -/ as ⟨c', hc'⟩
  simpa using context_finish h c' algorithm f hf _ hc'

/-- The SHA-512 family in one call: `digest`'s bytes are the hash of `data`. -/
theorem sha512_family_digest (h : RunsSha512) (algorithm : high.digest.Algorithm)
    (f : List U8 → List U8) (hf : sha512Family algorithm = some f) (data : Slice U8) /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    (do
      let d ← high.digest.digest algorithm data
      high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d) ⦃ b => b.val = f data.val ⦄ := by
  cases algorithm <;> simp only [sha512Family, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  · exact sha384_digest h data /- armv7: h32 -/
  · exact sha512_digest h data /- armv7: h32 -/
  · exact sha512_256_digest h data /- armv7: h32 -/

/-! ## The `Hash` impls, `high::hash`, as HMAC reads them -/

/-- Spec bytes as translated bytes, `bv`'s inverse. -/
def ofBv (l : List Byte) : List U8 := l.map (@UScalar.mk UScalarTy.U8)

theorem ofBv_bv (l : List U8) : ofBv (bv l) = l := by
  induction l <;> simp_all [ofBv, bv]

/-- SHA-512 over spec bytes, as `HashSpec` takes a hash. -/
def sha512Bytes (m : List Byte) : List Byte := bv (sha512 (ofBv m))

/-- SHA-384 over spec bytes, as `HashSpec` takes a hash. -/
def sha384Bytes (m : List Byte) : List Byte := bv (sha384 (ofBv m))

theorem absorbed_initial (iv : List U64) (s : mid.sha2.Sha512State) (hh : s.h.val = iv)
    (hn : s.nblocks.val = 0) : Sha512Absorbed iv [] s := by
  simp [Sha512Absorbed, hh, hn]

theorem absorbed_update_blocks_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (b : Slice U8) (hs : Sha512Absorbed iv P s)
    (hb : b.length % 128 = 0) (hm : P.length + b.length ≤ maxInput) /- armv7: (h32 : b.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.Insts.RindLowGenericBlockwiseUpdateBlocks.update_blocks s b ⦃ s' =>
      Sha512Absorbed iv (P ++ b.val) s' ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  unfold maxInput at hm
  simp only [U64.max_eq, Slice.length] at hm hb
  apply WP.spec_mono (update_blocks_spec h s b hb (by simp only [Slice.length]; omega) /- armv7: h32 -/)
  rintro s' ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, hh, compress_append _ _ _ (by omega)]
  · rw [h2]; simp only [Slice.length, List.length_append]; omega

theorem absorbed_finish_with_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (m : Slice U8) (hs : Sha512Absorbed iv P s) /- armv7: (h32 : m.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.finish_with s m ⦃ r => r.val = sha512Words iv (P ++ m.val) ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  have hP : P.length % 128 = 0 := by omega
  apply WP.spec_mono (finish_with_spec h s m /- armv7: h32 -/)
  intro r hr
  rw [hr, hh, hn, ← compress_append _ _ _ hP, ← pad_append _ _ hP, sha512Words]

theorem sha512_state_clone_spec (s : mid.sha2.Sha512State) :
    mid.sha2.Sha512State.Insts.CoreCloneClone.clone s ⦃ s' => s' = s ⦄ := by
  simp [mid.sha2.Sha512State.Insts.CoreCloneClone.clone]

theorem absorbed_clone_spec (iv : List U64) (P : List U8) (s : mid.sha2.Sha512State)
    (hs : Sha512Absorbed iv P s) :
    mid.sha2.Sha512State.Insts.CoreCloneClone.clone s ⦃ s' => Sha512Absorbed iv P s' ⦄ :=
  WP.spec_mono (sha512_state_clone_spec s) fun _ h => h ▸ hs

theorem absorbed_resume_spec (iv : List U64) (P : List U8) (s : mid.sha2.Sha512State)
    (hs : Sha512Absorbed iv P s) :
    mid.sha2.Sha512Context.resume s ⦃ c => Hashed iv c P ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  simp [mid.sha2.Sha512Context.resume, low.generic.blockwise.Blockwise.new, Hashed, Buffered, Sha512Absorbed, hh, hn]

theorem maxInput_lt (n : Nat) (h : n ≤ maxInput) : n < 2 ^ 64 := by
  unfold maxInput at h; simp only [U64.max_eq] at h; omega

/-- SHA-512's `Hash` impl computes FIPS 180-4's SHA-512, given the block routine (`RunsSha512`). -/
theorem sha512_hashSpec (h : RunsSha512) :
    HashSpec high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State sha512Bytes 128 64
      maxInput (Sha512Absorbed sha512Iv) (fun p c => Hashed sha512Iv c p) where
  out := ⟨by decide, by decide, by decide, by unfold maxInput; scalar_tac, fun m => by
    simp [sha512Bytes, bv, sha512, sha512Words_length sha512Iv rfl]⟩
  initial := by
    simp only [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.initial]
    step with sha512_initial_spec as ⟨s, hh, hn⟩
    exact absorbed_initial _ s hh hn
  update_blocks := fun p s b hs hb hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm /- armv7: h32 -/ as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ /- armv7: h32 -/ => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.finish_with,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
    step with absorbed_finish_with_spec h _ p s m hs /- armv7: h32 -/ as ⟨r, hr⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, hr, sha512Bytes, ofBv_bv, sha512]
  clone := fun p s hs => by
    simp only [high.hash.Sha512State.Insts.CoreCloneClone.clone]
    step with absorbed_clone_spec _ p s hs as ⟨s', h'⟩
    exact h'
  resume := fun p s hs => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.resume]
    step with absorbed_resume_spec _ p s hs as ⟨c, hc⟩
    exact hc
  update := fun p c b hc hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.update]
    step with context_update_spec h _ c p b hc (maxInput_lt _ hm) /- armv7: h32 -/ as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.finish,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
    step with context_finish_spec h _ c p hc as ⟨r, hr⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, hr, sha512Bytes, ofBv_bv, sha512]
  zeroed_block := by
    simp only [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.zeroed_block,
      high.hash.HashBlock.new, mid.sha2.Sha512Context.BLOCK_SZ]
    simp
  hash_default := rfl
  cclone := fun p c hc => by
    simpa [high.hash.Sha512Context.Insts.CoreCloneClone.clone] using hc

/-- SHA-384's `Hash` impl computes FIPS 180-4's SHA-384, given the block routine (`RunsSha512`). -/
theorem sha384_hashSpec (h : RunsSha512) :
    HashSpec high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State sha384Bytes 128 48
      maxInput (Sha512Absorbed sha384Iv) (fun p c => Hashed sha384Iv c.inner p) where
  out := ⟨by decide, by decide, by decide, by unfold maxInput; scalar_tac, fun m => by
    simp [sha384Bytes, bv, sha384, sha512Words_length sha384Iv rfl]⟩
  initial := by
    simp only [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.initial]
    step with sha384_initial_spec as ⟨s, hh, hn⟩
    exact absorbed_initial _ s hh hn
  update_blocks := fun p s b hs hb hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm /- armv7: h32 -/ as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ /- armv7: h32 -/ => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.finish_with,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
    step with absorbed_finish_with_spec h _ p s m hs /- armv7: h32 -/ as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, ht, hr, sha384Bytes, ofBv_bv, sha384]
  clone := fun p s hs => by
    simp only [high.hash.Sha384State.Insts.CoreCloneClone.clone]
    step with absorbed_clone_spec _ p s hs as ⟨s', h'⟩
    exact h'
  resume := fun p s hs => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.resume,
      mid.sha2.Sha384Context.resume]
    step with absorbed_resume_spec _ p s hs as ⟨c, hc⟩
    exact hc
  update := fun p c b hc hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha384Context.update]
    step with context_update_spec h _ c.inner p b hc (maxInput_lt _ hm) /- armv7: h32 -/ as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.finish,
      mid.sha2.Sha384Context.finish,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
    step with context_finish_spec h _ c.inner p hc as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, ht, hr, sha384Bytes, ofBv_bv, sha384]
  zeroed_block := by
    simp only [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.zeroed_block,
      high.hash.HashBlock.new, mid.sha2.Sha512Context.BLOCK_SZ]
    simp
  hash_default := rfl
  cclone := fun p c hc => by
    simpa [high.hash.Sha384Context.Insts.CoreCloneClone.clone] using hc

end rind.x86_64
