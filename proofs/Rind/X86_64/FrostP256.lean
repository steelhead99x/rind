module
public import Rind.X86_64.FrostApi
public import Rind.X86_64.OprfP256
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.frost rind.spec.xmd

/-!
# RFC 9591's FROST(P-256, SHA-256) on x86_64

`high::frost`'s `P256` group meets `Rind.X86_64.FrostGroup`'s `Lawful`
contract against `suite`, RFC 9591 section 6.4's FROST(P-256, SHA-256) over
Mathlib's group of the curve's points, so the generic protocol theorems hold
of it. Elements and scalars are held as in `Rind.X86_64.OprfP256`. The wire
decoders (`public_key_new`, `vss_new`, `commitments_new`, `share_new`) are
proven over `decodeLawful` and `from_scalar` over `vssLawful`, neither of
which takes the hashing hypotheses (`Sha256Blocks`, 64-bit `usize`).

`admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64.FrostP256

open P256 OprfP256

abbrev FG := high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context

/-- `"FROST-P256-SHA256-v1"`. -/
def contextString : List U8 := [70#u8, 82#u8, 79#u8, 83#u8, 84#u8, 45#u8, 80#u8, 50#u8, 53#u8, 54#u8,
  45#u8, 83#u8, 72#u8, 65#u8, 50#u8, 53#u8, 54#u8, 45#u8, 118#u8, 49#u8]

/-- `"chal"`. -/
def chalTag : List U8 := [99#u8, 104#u8, 97#u8, 108#u8]

/-- RFC 9591 section 6.4's FROST(P-256, SHA-256): `H1`, `H2`, and `H3` are
RFC 9380's `hash_to_field` with `expand_message_xmd` over SHA-256 to 48
bytes, under the context string and the hash's tag. -/
noncomputable def suite : Suite where
  E := C
  contextString := contextString
  order := n256
  generator := toM p256G
  serialize P := compress ((nist.fromM P).getD (0, 0))
  deserialize := decompress
  littleEndian := false
  hash := sha256U8
  hashToScalar tag m := beNat (xmdSha256 m (contextString ++ tag) 48) % n256
  H2 m := beNat (xmdSha256 m (contextString ++ chalTag) 48) % n256

/-! ## Scalars -/

theorem is_zero (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    FG.is_zero s ⦃ b => b = decide (n = 0) ⦄ := by
  have h := OprfP256.is_zero n s hs
  dsimp only [FG, OprfP256.G] at h ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.is_zero at h
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.is_zero
  exact h

theorem invert (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) (hn : n ≠ 0) :
    FG.invert s ⦃ t => SRep ((n : ZMod suite.order)⁻¹).val t ⦄ := by
  have h := OprfP256.invert n s hs hn
  dsimp only [FG, OprfP256.G] at h ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.invert at h
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.invert
  exact h

theorem neg (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    FG.neg s ⦃ t => SRep ((suite.order - n) % suite.order) t ⦄ := by
  have h := OprfP256.neg n s hs
  dsimp only [FG, OprfP256.G] at h ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.neg at h
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.neg
  exact h

theorem mul_add (h : Runs) (a b c : Nat) (sa sb sc : mid.p256.Scalar) (ha : SRep a sa) (hb : SRep b sb)
    (hc : SRep c sc) : FG.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % suite.order) t ⦄ := by
  have h := OprfP256.mul_add h a b c sa sb sc ha hb hc
  dsimp only [FG, OprfP256.G] at h ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.mul_add at h
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.mul_add
  exact h

theorem scalar_from_bytes (b : Std.Array U8 32#usize) :
    FG.scalar_from_bytes b ⦃ o =>
      match suite.deserializeScalar b.val with
      | some n => ∃ s, o = some s ∧ SRep n s
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.scalar_from_bytes
  apply WP.spec_mono (from_bytes_below_n b)
  intro o ho
  have hl : b.val.length = 32 := b.property
  have hd : suite.deserializeScalar b.val = if beNat b.val < n256 then some (beNat b.val) else none := by
    simp [Suite.deserializeScalar, Suite.scalarNum, suite, hl]
  rw [hd]
  by_cases hlt : beNat b.val < n256
  · simp only [hlt, ↓reduceIte] at ho ⊢
    obtain ⟨s, rfl, hs⟩ := ho
    exact ⟨s, rfl, hs, hlt⟩
  · simpa [hlt] using ho

theorem scalar_to_bytes (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    FG.scalar_to_bytes s ⦃ a => a.val = suite.serializeScalar n ⦄ := by
  dsimp only [FG]
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.scalar_to_bytes
    mid.p256.Scalar.as_bytes
  apply WP.spec_mono (u64x4_to_be_spec s)
  intro a ha
  have hal : a.val.length = 32 := a.property
  simp only [Suite.serializeScalar, suite, Bool.false_eq_true, ↓reduceIte]
  rw [← hs.1]
  change a.val = (leBytesOf 32 (wordsNat s.val)).reverse
  rw [← ha, leBytesOf_beNat hal]

/-! ## Elements -/

theorem elementLen_ok : FG.ELEMENT_LEN = ok 33#usize := by
  have h := OprfP256.elementLen_ok
  dsimp only [FG, OprfP256.G] at h ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.ELEMENT_LEN at h
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.ELEMENT_LEN
  exact h

theorem serialize_len (X : C) : (suite.serialize X).length = 33 := by
  simp [suite, OprfP256.compress, length_leBytesOf]

theorem element_to_bytes (h : Runs) (X : C) (e : mid.p256.Point) (he : ERep X e) :
    FG.element_to_bytes e ⦃ b => Frost.Padded b (suite.serialize X) ⦄ := by
  dsimp only [FG]
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.element_to_bytes
  rw [show high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.ELEMENT_LEN = ok 33#usize
    from elementLen_ok]
  unfold high.frost.Bytes.zeroed
  simp only [bind_ok]
  step with Frost.as_mut_spec { bytes := Std.Array.repeat 33#usize 0#u8, len := 33#usize } (by simp)
    as ⟨s, back, hs, hback⟩
  step with to_compressed h X e he as ⟨a, ha⟩
  simp only [lift, bind_ok]
  have hal : a.val.length = 33 := a.property
  step with core.slice.Slice.copy_from_slice.step_spec _ s a.to_slice (by simp [hs, Slice.length, hal])
    as ⟨o, ho⟩
  have hol : o.length = 33 := by simp [Slice.length, ho, hal]
  obtain ⟨h1, h2⟩ := hback o (by simpa using hol)
  refine ⟨by rw [h1]; simpa using (serialize_len X).symm, ?_⟩
  rw [h2, ho, Array.val_to_slice, ha, serialize_len]
  simp [suite, Array.repeat]

theorem element_from_bytes (h : Runs) (b : Slice U8) (hb : b.length = 33) :
    FG.element_from_bytes b ⦃ o =>
      match suite.deserialize b.val with
      | some P => ∃ e, o = some e ∧ ERep P e
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.element_from_bytes
  exact from_compressed h b hb

theorem element_from_checked (h : Runs) (X : C) (b : Slice U8) (hb : b.val = suite.serialize X) (hX : X ≠ 0) :
    FG.element_from_checked b ⦃ o => ∃ e, o = some e ∧ ERep X e ⦄ := by
  dsimp only [FG]
  have hl : b.length = 33 := by simp [Slice.length, hb, serialize_len]
  apply WP.spec_mono (element_from_bytes h b hl)
  intro o ho
  have hd : suite.deserialize b.val = some X := by
    rw [hb]; exact decompress_compress X hX
  rw [hd] at ho
  exact ho

theorem mul_base (h : Runs) (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    FG.mul_base s ⦃ e => ERep (n • gen) e ⦄ := by
  have h' := OprfP256.mul_base h n s hs
  dsimp only [FG, OprfP256.G] at h' ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.mul_base at h'
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.mul_base
  exact h'

theorem public_mul_base_add (h : Runs) (g : Nat) (X : C) (e : mid.p256.Point) (p : Nat)
    (sg sp : mid.p256.Scalar) (he : ERep X e) (hX : X ≠ 0) (hg : SRep g sg) (hp : SRep p sp) :
    FG.public_mul_base_add sg e sp ⦃ o =>
      (g • gen + p • X = 0 → o = none) ∧
      (g • gen + p • X ≠ 0 → ∃ e', o = some e' ∧ ERep (g • gen + p • X) e') ⦄ := by
  have h' := OprfP256.public_mul_base_add h g X e p sg sp he hX hg hp
  dsimp only [FG, OprfP256.G] at h' ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.public_mul_base_add at h'
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.public_mul_base_add
  exact h'

theorem public_mul_sum (h : Runs) {T I : Type}
    (ii : core.iter.traits.collect.IntoIterator T (mid.p256.Point × mid.p256.Scalar) I) (t : T) (it : I)
    (hit : ii.into_iter t = ok it) (xs : List (mid.p256.Point × mid.p256.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (C × Nat))
    (hF : List.Forall₂ (fun (pn : C × Nat) (es : mid.p256.Point × mid.p256.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) (hnz : ∀ pn ∈ terms, pn.1 ≠ 0) :
    FG.public_mul_sum ii t ⦃ o =>
      (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
      (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 ≠ 0 →
        ∃ e, o = some e ∧ ERep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄ := by
  have h' := OprfP256.public_mul_sum h ii t it hit xs hy terms hF hnz
  dsimp only [FG, OprfP256.G] at h' ⊢
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.public_mul_sum at h'
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.public_mul_sum
  exact h'

/-! ## Hashing -/

theorem context_val : high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT.val =
    contextString := by
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT
  rfl

theorem hash_bounds (msg dst : List Byte) (hm : msg.length ≤ 2 ^ 34) (hd : dst.length ≤ 48) :
    rind.xmd.HashBounds (xmdTraitOps mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize)
      maxInput msg dst := by
  refine ⟨fun h => absurd h (by omega), ?_⟩
  simp only [xmdTraitOps, maxInput, U64.max_eq]
  split <;> simp <;> omega

/-- `hash_to_scalar` hashes to a field element under the context string and
the tag. -/
theorem hash_to_scalar_tag (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks)
    (tag : Slice U8) (htl : tag.length ≤ 12) (msg : Std.Array (Slice U8) 4#usize)
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
    FG.hash_to_scalar tag msg ⦃ r => ∃ s, r = .Ok s ∧
      SRep (beNat (xmdSha256 (msg.val.map (·.val)).flatten (contextString ++ tag.val) 48) % n256) s ⦄ := by
  have hc := context_val
  have hcl : high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT.length = 20 := by
    simp [Slice.length, hc, contextString]
  dsimp only [FG]
  unfold high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.hash_to_scalar
  simp only [bind_ok]
  step as ⟨len, hlen⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 32#usize 0#u8)
    { «end» := high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT.len }
    (by simp [Slice.len, hcl]) as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT
    (by simp [Slice.len] at hsl; simp [hsl, Slice.length]) as ⟨s1, hs1⟩
  have hcn : high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT.len.val = 20 := by
    simpa [Slice.len, Slice.length] using hcl
  have htn : tag.len.val = tag.length := by simp [Slice.len, Slice.length]
  rw [hcn, htn] at hlen
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back s1)
    { start := high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT.len, «end» := len }
    (by simp only [UScalar.le_equiv]; omega) (by simp only [UScalar.le_equiv]; simp; omega)
    as ⟨s2, back2, hs2, hs2l, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 tag
    (by simp only [hcn] at hs2l; rw [hs2l]; omega) as ⟨s3, hs3⟩
  simp only [lift, bind_ok]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } (back2 s3).to_slice
    (by simp only [UScalar.le_equiv]; simp; omega) as ⟨s5, hs5, hs5l⟩
  have hdst : s5.val = contextString ++ tag.val := by
    rw [hs5, Array.val_to_slice, hback2, hs3, hback, hs1, hc, hcn, hlen, Array.repeat_val]
    have htl' : tag.val.length ≤ 12 := htl
    have hmin : min tag.val.length 12 = tag.val.length := by omega
    simp only [List.setSlice!, List.slice, contextString, List.length_replicate, List.length_append,
      List.length_take, List.length_drop, List.length_cons, List.length_nil, List.take_zero, List.nil_append,
      List.drop_zero]
    simp [hmin, Slice.length]
  have hne : s5.val ≠ [] := by rw [hdst]; simp [contextString]
  have hflat : (xmdParts msg.to_slice).flatten = bv (msg.val.map (·.val)).flatten := by
    simp only [xmdParts, bv, List.map_flatten, List.map_map, Array.val_to_slice]
    rfl
  obtain ⟨b, hb, hx⟩ := xmd_some (msg.val.map (·.val)).flatten s5.val 48 hne (.inr rfl)
  apply WP.spec_mono (P256.hash_to_scalar h h64 sha msg.to_slice s5
    (fun _ => hash_bounds _ _ (by rw [hflat, bv, List.length_map]; exact hm)
      (by simp [bv, Slice.length] at hs5l ⊢; omega)))
  intro r hr
  rw [hflat, hb] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  refine ⟨s, rfl, ?_, Nat.mod_lt _ n256_pos⟩
  rw [hs, ← hx, hdst]

theorem hash_challenge (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks)
    (msg : Std.Array (Slice U8) 3#usize) (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
    FG.hash_challenge msg ⦃ r => ∃ s, r = .Ok s ∧ SRep (suite.H2 (msg.val.map (·.val)).flatten) s ⦄ := by
  dsimp only [FG]
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 (show msg.val.length = 3 from msg.property)
  step as ⟨r0, hr0⟩
  step as ⟨r1, hr1⟩
  step as ⟨r2, hr2⟩
  simp [habc] at hr0 hr1 hr2
  subst r0 r1 r2
  rw [habc] at hm ⊢
  simp only [lift, bind_ok]
  apply WP.spec_mono (hash_to_scalar_tag h h64 sha
    (Array.to_slice (Std.Array.make 4#usize [99#u8, 104#u8, 97#u8, 108#u8])) (by simp [Slice.length])
    (Std.Array.make 4#usize [a, b, c, Array.to_slice (Std.Array.empty U8)]) (by simpa using hm))
  intro r hr
  obtain ⟨s, rfl, hs⟩ := hr
  refine ⟨s, rfl, ?_⟩
  simpa [suite, chalTag, Std.Array.make, Array.val_to_slice, Frost.empty_val] using hs

/-! ## The contract -/

theorem identifier_new (h : Runs) (b : Slice U8) :
    high.frost.Identifier.new { id := .P256Sha256 } b ⦃ r =>
      (∀ i, suite.deserializeScalar b.val = some i → i ≠ 0 →
        ∃ id, r = .Ok id ∧ Frost.IdRep suite .P256Sha256 i id) ∧
      ((∀ i, suite.deserializeScalar b.val = some i → i = 0) → ∃ e, r = .Err e) ⦄ := by
  unfold high.frost.Identifier.new
  step with new_public_spec h
  step with Frost.try_from_shared_spec' 32#usize b as ⟨r, hr⟩
  by_cases hl : b.length = 32
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨a, rfl, ha⟩ := hr
    simp only
    step with scalar_from_bytes a as ⟨o, ho⟩
    rw [ha] at ho
    cases hds : suite.deserializeScalar b.val with
    | none =>
      rw [hds] at ho
      subst ho
      simp [error.Error.Insts.CoreConvertFromKeyFormatError.from, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | some n =>
      rw [hds] at ho
      obtain ⟨s, rfl, hs⟩ := ho
      obtain ⟨hser, hlt⟩ := Frost.serialize_of_deserializeScalar hds
      simp only
      step with is_zero n s hs as ⟨z, hz⟩
      subst hz
      by_cases hn : n = 0
      · simp [hn, error.Error.Insts.CoreConvertFromKeyFormatError.from,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
        refine ⟨fun i hi _ => ?_, fun hz => absurd (hz n rfl) hn⟩
        cases hi
        exact ⟨_, rfl, rfl, by rw [ha, hser], Nat.pos_of_ne_zero hn, hlt⟩
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨e, rfl⟩ := hr
    have hds : suite.deserializeScalar b.val = none := by
      simp [Suite.deserializeScalar, show ¬b.val.length = 32 from hl]
    simp [hds, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]

theorem order_gt : 2 ^ 16 < n256 := by simp [n256]

/-- `P256` meets `DecodeLawful` against FROST(P-256, SHA-256), under none of
the hashing hypotheses `lawful` takes. -/
noncomputable def decodeLawful (h : Runs) : Frost.DecodeLawful FG suite .P256Sha256 where
  Rep := ERep
  ScRep := SRep
  elementLen := 33#usize
  elementLen_ok := elementLen_ok
  elementLen_le := by decide
  elementLen_pos := by decide
  suite_ok := by with_unfolding_all rfl
  order_gt := order_gt
  order_le := by simp [suite, n256]
  serialize_len := serialize_len
  deserialize_serialize := fun b P hd => deserialize_serialize b P hd
  deserialize_of_ne := decompress_compress
  scalar_from_bytes := fun b => by
    apply WP.spec_mono (scalar_from_bytes b)
    intro o
    cases suite.deserializeScalar b.val <;> exact id
  element_from_bytes := fun b hb => by
    apply WP.spec_mono (element_from_bytes h b (by simpa using hb))
    intro o
    cases suite.deserialize b.val <;> exact id
  identifier_new := identifier_new h

/-- `P256` meets `VssLawful` against FROST(P-256, SHA-256). -/
noncomputable def vssLawful (h : Runs) : Frost.VssLawful FG suite .P256Sha256 where
  toDecodeLawful := decodeLawful h
  little_ok := by with_unfolding_all rfl
  order_prime := prime_n256
  order_nsmul := order_nsmul
  generator_ne := generator_ne
  scRep_lt := fun _ _ (hs : SRep _ _) => hs.2
  is_zero := is_zero
  mul_add := mul_add h
  element_from_checked := element_from_checked h
  element_to_bytes := element_to_bytes h
  mul_base := fun n s hs _ => mul_base h n s hs
  public_mul_sum := public_mul_sum h

/-- `P256` meets `Lawful` against FROST(P-256, SHA-256). -/
noncomputable def lawful (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) :
    Frost.Lawful FG suite .P256Sha256 where
  toVssLawful := vssLawful h
  context := high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.CONTEXT
  context_ok := rfl
  context_val := context_val
  context_len := by simp [Slice.length, context_val, contextString]
  outputLen := 32#usize
  output_ok := by with_unfolding_all rfl
  output_le := by decide
  hash_len := fun m => by
    show (sha256U8 m).length = 32
    simp [sha256U8, ofBv, sha256_hash_length]
  Absorbed := fun m c => Sha256Ctx m c
  new := by
    show mid.sha2.Sha256Context.new ⦃ c => Sha256Ctx [] c ⦄
    unfold mid.sha2.Sha256Context.new
    step with sha256_new_spec as ⟨s, hs⟩
    exact sha256_resume_spec [] s hs
  update := fun m c b hc hl => by
    show mid.sha2.Sha256Context.update c b ⦃ c' => Sha256Ctx (m ++ b.val) c' ⦄
    exact sha256_ctx_update_spec sha m c b hc (by unfold maxInput; scalar_tac)
  finish_into := fun m c buf hc hl => by
    have hs := sha256_ctx_finish_spec sha m c hc (by unfold maxInput; scalar_tac)
    cases e : mid.sha2.Sha256Context.finish c with
    | ret d =>
      rw [e, WP.spec_ok] at hs
      apply WP.spec_mono (finish_prefix c buf d e)
      intro w hw
      show List.take 32 w.val = sha256U8 m
      rw [hw, sha256U8, ← hs, ofBv_bv]
    | vis _ _ | div => simp [e] at hs
  hash_to_scalar := fun tag msg htag hm =>
    hash_to_scalar_tag h h64 sha tag
      (by rcases htag with ht | ht <;> simp [Slice.length, ht, rhoTag, nonceTag]) msg hm
  hash_challenge := fun msg hm => hash_challenge h h64 sha msg hm
  invert := invert
  neg := neg
  scalar_to_bytes := scalar_to_bytes
  public_mul_base_add := public_mul_base_add h

/-! ## The public API -/

open Frost (PkRep ComRep PackRep Sorted ShareRep NoncesRep SigShareRep VssRep VssOk SigOk AggPost IdRep)

/-- Appendix C's `trusted_dealer_keygen` with the polynomial's coefficients
`ns`, none zero, the group's signing key first, which `deal` draws from the
system source: the VSS commitment and the shares of identifiers 1 to
`max_signers`. -/
theorem deal_with (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) (coeffs : Slice mid.p256.Scalar) (ns : List Nat)
    (hF : List.Forall₂ SRep ns coeffs.val) (hne : ∀ n ∈ ns, n ≠ 0) (h2 : 2 ≤ ns.length)
    (h16 : ns.length < 2 ^ 16) (maxS : U16) :
    high.frost.deal_with FG coeffs maxS ⦃ r =>
      VssRep suite .P256Sha256 (suite.deal ns maxS.val).2 r.2 ∧
      List.Forall₂ (fun d sh => ShareRep suite .P256Sha256 d.1 d.2 ((suite.deal ns maxS.val).2.headD 0) ns.length sh)
        (suite.deal ns maxS.val).1 r.1.val ⦄ :=
  Frost.deal_with_spec (lawful h h64 sha) coeffs ns hF hne h2 h16 maxS

/-- Section 5.1's `commit` by participant `i` with share `sk` and the
nonces' random bytes, which `SigningNonces::commit` draws from the system
source: `none` when a nonce is zero. -/
theorem commit_with (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks)
    (i sk : Nat) (P : suite.E) (t : Nat) (share : high.frost.SigningShare) (hs : ShareRep suite .P256Sha256 i sk P t share)
    (random : Std.Array (Std.Array U8 32#usize) 2#usize) :
    high.frost.SigningNonces.commit_with FG share random ⦃ r =>
      (suite.nonceGenerate random.val[0]!.val sk = 0 ∨ suite.nonceGenerate random.val[1]!.val sk = 0 →
        r = .Ok none) ∧
      (suite.nonceGenerate random.val[0]!.val sk ≠ 0 → suite.nonceGenerate random.val[1]!.val sk ≠ 0 →
        ∃ n, r = .Ok (some n) ∧ NoncesRep suite .P256Sha256 i sk P (suite.nonceGenerate random.val[0]!.val sk)
          (suite.nonceGenerate random.val[1]!.val sk) n) ⦄ :=
  Frost.commit_with_spec (lawful h h64 sha) i sk P t share hs random

/-- `SigningPackage::new`: the package of section 5.2's signers for the
group key `P`, sorting their commitments `l` by identifier, the order of
section 4.3's commitment list. -/
theorem package_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks)
    (P : suite.E) (pk : high.frost.PublicKey) (hpk : PkRep suite .P256Sha256 P pk)
    (l : List (Nat × suite.E × suite.E)) (cs : Slice high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep suite .P256Sha256) l cs.val) (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.SigningPackage.new pk cs msg ⦃ r =>
      (l.length = 0 ∨ 65535 < l.length → r = .Err .WrongLength) ∧
      (0 < l.length → l.length ≤ 65535 → ¬(l.map (·.1)).Nodup →
        r = .Err (.KeyRejected .DuplicateIdentifier)) ∧
      (0 < l.length → l.length ≤ 65535 → (l.map (·.1)).Nodup →
        Sorted suite (l.mergeSort fun a b => decide (a.1 ≤ b.1)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val = 0 →
          r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val ≠ 0 →
          ∃ p, r = .Ok p ∧ PackRep suite .P256Sha256 P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val p)) ⦄ := by
  apply Frost.new_spec h (lawful h h64 sha) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningNonces::sign`: section 5.2's `sign` with participant `i`'s
share `sk` and the nonces `d` and `e` it committed to, if the package has at
least the threshold `t` of signers. -/
theorem sign (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) (held : low.entry.Entry.assert_held = ok ())
    (i sk : Nat) (P : suite.E) (t d e : Nat) (n : high.frost.SigningNonces) (hn : NoncesRep suite .P256Sha256 i sk P d e n)
    (share : high.frost.SigningShare) (hs : ShareRep suite .P256Sha256 i sk P t share)
    (l : List (Nat × suite.E × suite.E)) (msg : List U8) (p : high.frost.SigningPackage)
    (hp : PackRep suite .P256Sha256 P l msg p) (hsort : Sorted suite l) :
    high.frost.SigningNonces.sign n share p ⦃ r =>
      (l.length < t → r = .Err .WrongLength) ∧
      (t ≤ l.length →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (i ∈ l.map (·.1) → (i, d • suite.generator, e • suite.generator) ∉ l →
          r = .Err (.KeyRejected .MismatchedCommitments)) ∧
        ((i, d • suite.generator, e • suite.generator) ∈ l →
          ∃ z s, suite.sign i sk P d e msg l = some z ∧ r = .Ok s ∧ SigShareRep suite .P256Sha256 i z s)) ⦄ := by
  apply Frost.sign_spec h held (lawful h h64 sha) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::verify_share`: section 5.4's `verify_signature_share`
of participant `i`'s share `z`, whose public key share the VSS commitment
`Cs` of the package's group key gives. -/
theorem verify_share (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .P256Sha256 P l msg p) (hsort : Sorted suite l)
    (i z : Nat) (share : high.frost.SignatureShare) (hs : SigShareRep suite .P256Sha256 i z share)
    (Cs : List suite.E) (v : high.frost.VssCommitment) (hv : VssRep suite .P256Sha256 Cs v) :
    high.frost.SigningPackage.verify_share p share v ⦃ r =>
      (Cs.headD 0 ≠ P → r = .Err (.KeyRejected .MismatchedPublicKey)) ∧
      (Cs.headD 0 = P →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (∀ c ∈ l, c.1 = i →
          (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg → r = .Ok ()) ∧
          (¬ (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg) → r = .Err .BadSignature))) ⦄ := by
  apply Frost.verify_share_spec h (lawful h h64 sha) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::aggregate`: section 5.3's `aggregate` of the shares
`zs`, `(identifier, z)` pairs, if they name the package's signers. -/
theorem aggregate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .P256Sha256 P l msg p) (hsort : Sorted suite l)
    (zs : List (Nat × Nat)) (shares : Slice high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep suite .P256Sha256 iz.1 iz.2 s) zs shares.val) :
    high.frost.SigningPackage.aggregate p shares ⦃ r =>
      (zs.length ≠ l.length → r = .Err .WrongLength) ∧ (zs.length = l.length → AggPost suite P l msg zs r) ⦄ := by
  apply Frost.aggregate_spec h (lawful h h64 sha) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `PublicKey::verify` on a prime-order suite: Appendix B's
`prime_order_verify` of the signature's encoding. -/
theorem verify (h : Runs) (h64 : System.Platform.numBits = 64) (sha : Sha256Blocks) (P : suite.E)
    (pk : high.frost.PublicKey) (hpk : PkRep suite .P256Sha256 P pk) (msg sig : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.PublicKey.verify pk msg sig ⦃ r =>
      (SigOk suite msg.val sig.val P → r = .Ok ()) ∧ (¬ SigOk suite msg.val sig.val P → r = .Err .BadSignature) ⦄ := by
  apply Frost.verify_spec h (lawful h h64 sha) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `PublicKey::new`: section 6's `DeserializeElement` of the bytes. -/
theorem public_key_new (h : Runs) (bytes : Slice U8) :
    high.frost.PublicKey.new { id := .P256Sha256 } bytes ⦃ r =>
      (∀ P, suite.deserialize bytes.val = some P → ∃ pk, r = .Ok pk ∧ PkRep suite .P256Sha256 P pk) ∧
      (suite.deserialize bytes.val = none → ∃ e, r = .Err e) ⦄ := by
  apply Frost.public_key_new_spec h (decodeLawful h) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `VssCommitment::new`: the VSS commitment the bytes encode, as Appendix
C.2's `vss_verify` takes it. -/
theorem vss_new (h : Runs) (bytes : Slice U8) :
    high.frost.VssCommitment.new { id := .P256Sha256 } bytes ⦃ r =>
      (VssOk suite bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep suite .P256Sha256 Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk suite bytes.val → ∃ e, r = .Err e) ⦄ := by
  apply Frost.vss_new_spec h (decodeLawful h) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningShare::from_scalar`: participant `i`'s signing share, if the
scalar passes Appendix C.2's `vss_verify` against the VSS commitment. -/
theorem from_scalar (h : Runs) (Cs : List suite.E) (v : high.frost.VssCommitment)
    (hv : VssRep suite .P256Sha256 Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep suite .P256Sha256 i id) (scalar : Slice U8) :
    high.frost.SigningShare.from_scalar id scalar v ⦃ r =>
      (∀ sk, suite.deserializeScalar scalar.val = some sk → sk ≠ 0 → suite.vssVerify i sk Cs →
        ∃ share, r = .Ok share ∧ ShareRep suite .P256Sha256 i sk (Cs.headD 0) Cs.length share) ∧
      ((¬ ∃ sk, suite.deserializeScalar scalar.val = some sk ∧ sk ≠ 0 ∧ suite.vssVerify i sk Cs) → ∃ e, r = .Err e) ⦄ := by
  apply Frost.from_scalar_spec h (vssLawful h) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `Commitments::new`: participant `c.1`'s commitments `c`, if the bytes
encode them, in the form `package_new` takes. -/
theorem commitments_new (h : Runs) (bytes : Slice U8) :
    high.frost.Commitments.new { id := .P256Sha256 } bytes ⦃ r =>
      (∀ c, bytes.val = Frost.comBytes suite c → 0 < c.1 → c.1 < suite.order → c.2.1 ≠ 0 → c.2.2 ≠ 0 →
        ∃ x, r = .Ok x ∧ ComRep suite .P256Sha256 c x) ∧
      (¬ Frost.ComOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.commitments_new_spec h (decodeLawful h) bytes rfl

/-- `SignatureShare::new`: participant `i`'s share `z`, if the bytes encode
it, in the form `verify_share` and `aggregate` take. -/
theorem share_new (h : Runs) (bytes : Slice U8) :
    high.frost.SignatureShare.new { id := .P256Sha256 } bytes ⦃ r =>
      (∀ i z, bytes.val = suite.serializeScalar i ++ suite.serializeScalar z → 0 < i → i < suite.order →
        z < suite.order → ∃ s, r = .Ok s ∧ SigShareRep suite .P256Sha256 i z s) ∧
      (¬ Frost.SigShareOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.share_new_spec h (decodeLawful h) bytes (Frost.scalar_from_bytes_isSome (decodeLawful h))

end rind.x86_64.FrostP256
