module
public import Rind.X86_64.FrostRistretto
public import Rind.X86_64.Ed25519Verify
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.frost

/-!
# FROST(Ed25519, SHA-512) on x86_64

`high::frost`'s `Ed25519` group meets `Rind.X86_64.FrostGroup`'s `Lawful`
contract against RFC 9591 section 6.1's ciphersuite, so the generic protocol
theorems hold of it. The wire decoders (`public_key_new`, `vss_new`,
`commitments_new`, `share_new`) are proven over `decodeLawful` and
`from_scalar` over `vssLawful`, neither of which takes `RunsSha512`.

The suite's group is edwards25519's subgroup of prime order `L`, within
`Rind.Ed25519Group`'s group of the curve's points; an implementation point
holds a point as `Rind.X86_64.Edwards25519Point` says.
-/

namespace rind.x86_64.FrostEd25519

open Msm (Rep)
open OprfRistretto (SRep)

/-- edwards25519's subgroup of prime order `L`. -/
abbrev Pt := ↥(AddSubgroup.torsionBy (Additive EdG) (n25519 : ℕ))

/-- The point an element of the subgroup is. -/
def pt (X : Pt) : EdG := Additive.toMul X.val

theorem pt_mem (X : Pt) : pt X ^ n25519 = 1 := by
  have h : n25519 • X.val = 0 := AddSubgroup.torsionBy.nsmul_iff.1 X.property
  exact congrArg Additive.toMul h

/-- The element of the subgroup a point of order dividing `L` is. -/
def mk (g : EdG) (hg : g ^ n25519 = 1) : Pt :=
  ⟨Additive.ofMul g, AddSubgroup.torsionBy.nsmul_iff.2 (congrArg Additive.ofMul hg)⟩

theorem pt_eq_one {X : Pt} : pt X = 1 ↔ X = 0 :=
  ⟨fun h => Subtype.ext (Additive.toMul.injective h), fun h => h ▸ rfl⟩

theorem mk_pt (X : Pt) (h : pt X ^ n25519 = 1) : mk (pt X) h = X := rfl

theorem edId_ne_edB : edB ≠ edId := by
  intro h
  have := congrArg Prod.fst h
  simp [edB, edId] at this

/-! ## The suite -/

/-- `"FROST-ED25519-SHA512-v1"`. -/
def contextString : List U8 := [70#u8, 82#u8, 79#u8, 83#u8, 84#u8, 45#u8, 69#u8, 68#u8, 50#u8, 53#u8,
  53#u8, 49#u8, 57#u8, 45#u8, 83#u8, 72#u8, 65#u8, 53#u8, 49#u8, 50#u8, 45#u8, 118#u8, 49#u8]

theorem gB_pow : Msm.gB ^ n25519 = 1 := Subtype.ext (by rw [EdG.pow_val]; exact edPow_B_L)

/-- The generator, RFC 8032's base point. -/
def gen : Pt := mk Msm.gB gB_pow

open Classical in
/-- The element of the subgroup a point of the curve is, unless it is the
identity or outside the subgroup. -/
noncomputable def ofPoint (P : EdPoint) : Option Pt :=
  if h : edOnCurve P ∧ edPow P n25519 = edId ∧ P ≠ edId then
    some (mk ⟨P, h.1⟩ (Subtype.ext (by rw [EdG.pow_val]; exact h.2.1)))
  else none

/-- RFC 9591 section 6.1's FROST(Ed25519, SHA-512): an element encodes as
RFC 8032's encoding of its point, and `DeserializeElement` is RFC 8032's
decoding, refusing the identity and points outside the subgroup. -/
noncomputable def suite : Suite where
  E := Pt
  contextString := contextString
  order := n25519
  generator := gen
  serialize X := edPointToString (pt X).1
  deserialize b := if b.length = 32 then (edStringToPoint b).bind ofPoint else none
  littleEndian := true
  hash := sha512
  hashToScalar tag m := leNat (sha512 (contextString ++ tag ++ m)) % n25519
  H2 m := leNat (sha512 m) % n25519

abbrev FG := high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context

theorem order_nsmul (X : Pt) : n25519 • X = 0 := AddSubgroup.torsionBy.nsmul X

theorem gen_ne : gen ≠ 0 := fun h => edId_ne_edB (congrArg Subtype.val (pt_eq_one.2 h))

open Classical in
theorem ofPoint_of (g : EdG) :
    ofPoint g.1 = if h : g ^ n25519 = 1 ∧ g ≠ 1 then some (mk g h.1) else none := by
  have e : (edOnCurve g.1 ∧ edPow g.1 n25519 = edId ∧ g.1 ≠ edId) ↔ (g ^ n25519 = 1 ∧ g ≠ 1) := by
    rw [Ne, Ne, Subtype.ext_iff, Subtype.ext_iff, EdG.pow_val, EdG.one_val]
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  unfold ofPoint
  by_cases hc : g ^ n25519 = 1 ∧ g ≠ 1
  · rw [dite_eq_left (e.2 hc), dite_eq_left hc]
  · rw [dite_eq_right (mt e.1 hc), dite_eq_right hc]

theorem suite_deserialize (b : List U8) :
    suite.deserialize b = if b.length = 32 then (edStringToPoint b).bind ofPoint else none := rfl

theorem suite_serialize (X : Pt) : suite.serialize X = edPointToString (pt X).1 := rfl

theorem serialize_len (X : Pt) : (suite.serialize X).length = 32 := length_leBytesOf 32 _

/-- Decoding a valid 32-byte string. -/
theorem deserialize_valid (b : List U8) (hl : b.length = 32) (hv : edValidEncode (leNat b)) :
    suite.deserialize b = ofPoint (edDecode (leNat b)) := by
  rw [suite_deserialize, ite_eq_left hl]
  unfold edStringToPoint
  rw [ite_eq_left hv]
  rfl

theorem deserialize_invalid (b : List U8) (hv : ¬edValidEncode (leNat b)) : suite.deserialize b = none := by
  rw [suite_deserialize]
  unfold edStringToPoint
  split_ifs <;> rfl

theorem deserialize_serialize (b : List U8) (X : Pt) (hd : suite.deserialize b = some X) :
    suite.serialize X = b ∧ X ≠ 0 := by
  have hl : b.length = 32 := by
    rw [suite_deserialize] at hd
    split_ifs at hd with hl
    exact hl
  by_cases hv : edValidEncode (leNat b)
  · have hon := edDecode_spec _ hv
    rw [deserialize_valid b hl hv,
      show edDecode (leNat b) = (⟨edDecode (leNat b), hon.1⟩ : EdG).1 from rfl, ofPoint_of] at hd
    split_ifs at hd with hc
    obtain rfl := Option.some.inj hd
    refine ⟨?_, fun h0 => hc.2 (pt_eq_one.2 h0)⟩
    show leBytesOf 32 (edEncode (edDecode (leNat b))) = b
    rw [hon.2, ← hl, leBytesOf_leNat]
  · rw [deserialize_invalid b hv] at hd
    cases hd

theorem deserialize_of_ne (X : Pt) (hX : X ≠ 0) : suite.deserialize (suite.serialize X) = some X := by
  rw [suite_deserialize, ite_eq_left (serialize_len X), suite_serialize, Edwards25519.stringToPoint_string (pt X).2]
  change ofPoint (pt X).1 = some X
  rw [ofPoint_of, dite_eq_left ⟨pt_mem X, fun h => hX (pt_eq_one.1 h)⟩]
  rfl

/-! ## Points -/

theorem identity_eq : high.frost.Ed25519.IDENTITY = high.vrf.EDWARDS25519_IDENTITY := by
  unfold high.frost.Ed25519.IDENTITY high.vrf.EDWARDS25519_IDENTITY
  rfl

/-- `not_identity`: the point unless it is the identity. -/
theorem not_identity_spec (h : Runs) (g : EdG) (q : mid.edwards25519.Point) (hq : Rep g q.val) :
    high.frost.Ed25519.not_identity q ⦃ o => (g = 1 → o = none) ∧ (g ≠ 1 → o = some q) ⦄ := by
  unfold high.frost.Ed25519.not_identity
  rw [identity_eq]
  step with Edwards25519.to_bytes_spec h q g hq as ⟨a, ha⟩
  step with Edwards25519.identity_spec as ⟨b, hb⟩
  step with Edwards25519.array_u8_ne_spec a b as ⟨c, hc⟩
  have h01 : edOnCurve ((0, 1) : EdPoint) := edOnCurve_id
  have hne : (c = true) ↔ g ≠ 1 := by
    rw [hc, ha, hb, Ne, Ne, Edwards25519.edPointToString_inj g.2 h01, Subtype.ext_iff, EdG.one_val]
    rfl
  simp only [core.bool.Bool.then_some]
  by_cases hg : g = 1
  · have : c = false := by simpa [hg] using hne
    simp [this, hg, WP.spec_ok]
  · have : c = true := by simpa [hg] using hne
    simp [this, hg, WP.spec_ok]

theorem add_spec (h : Runs) (a b : mid.edwards25519.Point) (g k : EdG) (ha : Rep g a.val) (hb : Rep k b.val) :
    mid.edwards25519.Point.add a b ⦃ out => Rep (g * k) out.val ⦄ := by
  unfold mid.edwards25519.Point.add
  step with Msm.epadd_spec h _ _ _ g k ha hb as ⟨r, hr⟩
  exact hr

theorem minus_one_spec :
    mid.edwards25519.Scalar.neg mid.edwards25519.Scalar.ONE ⦃ s => wordsNat s.val = n25519 - 1 ⦄ := by
  have hn := OprfRistretto.neg 1 mid.edwards25519.Scalar.ONE
    ⟨by unfold mid.edwards25519.Scalar.ONE; simp [wordsNat, Nat.ofDigits], by simp [n25519]⟩
  dsimp only [OprfRistretto.G] at hn
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.neg at hn
  apply WP.spec_mono hn
  intro s hs
  rw [hs.1]
  simp [n25519]

/-! ## Scalars -/

theorem is_zero (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.is_zero s ⦃ b => b = decide (n = 0) ⦄ := by
  have h := OprfRistretto.is_zero n s hs
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.is_zero at h
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.is_zero
  exact h

theorem invert (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) (hn : n ≠ 0) :
    FG.invert s ⦃ t => SRep ((n : ZMod suite.order)⁻¹).val t ⦄ := by
  have h := OprfRistretto.invert n s hs hn
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.invert at h
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.invert
  exact h

theorem neg (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.neg s ⦃ t => SRep ((suite.order - n) % suite.order) t ⦄ := by
  have h := OprfRistretto.neg n s hs
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.neg at h
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.neg
  exact h

theorem mul_add (h : Runs) (a b c : Nat) (sa sb sc : mid.edwards25519.Scalar) (ha : SRep a sa) (hb : SRep b sb)
    (hc : SRep c sc) : FG.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % suite.order) t ⦄ := by
  have h := OprfRistretto.mul_add a b c sa sb sc ha hb hc h
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.mul_add at h
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.mul_add
  exact h

theorem scalar_from_bytes (b : Std.Array U8 32#usize) :
    FG.scalar_from_bytes b ⦃ o =>
      match suite.deserializeScalar b.val with
      | some n => ∃ s, o = some s ∧ SRep n s
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.scalar_from_bytes
  apply WP.spec_mono (vrf_edwards_response b)
  intro o ho
  have hl : b.val.length = 32 := b.property
  have hd : suite.deserializeScalar b.val = if leNat b.val < n25519 then some (leNat b.val) else none := by
    simp [Suite.deserializeScalar, Suite.scalarNum, suite, hl]
  rw [hd]
  by_cases hlt : leNat b.val < n25519
  · simp only [hlt, ↓reduceIte] at ho ⊢
    obtain ⟨s, rfl, hs⟩ := ho
    exact ⟨s, rfl, hs, hlt⟩
  · simpa [hlt] using ho

theorem scalar_to_bytes (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.scalar_to_bytes s ⦃ a => a.val = suite.serializeScalar n ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.scalar_to_bytes
  apply WP.spec_mono (Edwards25519.scalar_to_bytes_spec s)
  intro a ha
  simp only [Suite.serializeScalar, suite, ↓reduceIte]
  exact (OprfRistretto.leBytesOf_of_leNat (by simp) (ha.trans hs.1)).symm

/-! ## Elements -/

theorem elementLen_ok : FG.ELEMENT_LEN = ok 32#usize := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.ELEMENT_LEN
  rfl

theorem element_to_bytes (h : Runs) (X : Pt) (e : mid.edwards25519.Point) (he : Rep (pt X) e.val) :
    FG.element_to_bytes e ⦃ b => Frost.Padded b (suite.serialize X) ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.element_to_bytes
  rw [show high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.ELEMENT_LEN = 32#usize
    by unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.ELEMENT_LEN; rfl]
  unfold high.frost.Bytes.zeroed
  simp only [bind_ok]
  step with Frost.as_mut_spec { bytes := Std.Array.repeat 33#usize 0#u8, len := 32#usize } (by simp)
    as ⟨s, back, hs, hback⟩
  step with Edwards25519.to_bytes_spec h e (pt X) he as ⟨a, ha⟩
  simp only [lift, bind_ok]
  have hal : a.val.length = 32 := a.property
  step with core.slice.Slice.copy_from_slice.step_spec _ s a.to_slice (by simp [hs, Slice.length, hal])
    as ⟨o, ho⟩
  have hol : o.length = 32 := by simp [Slice.length, ho, hal]
  obtain ⟨h1, h2⟩ := hback o (by simpa using hol)
  refine ⟨by rw [h1]; simpa using (serialize_len X).symm, ?_⟩
  rw [h2, ho, Array.val_to_slice, ha]
  simp only [suite, Array.repeat]
  rw [show (edPointToString (pt X).1).length = 32 from serialize_len X]
  rfl

theorem element_from_bytes (h : Runs) (hmul : Edwards25519.MulAvx2) (b : Slice U8) (hb : b.length = 32) :
    FG.element_from_bytes b ⦃ o =>
      match suite.deserialize b.val with
      | some X => ∃ e, o = some e ∧ Rep (pt X) e.val
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.element_from_bytes
  step with try_from_shared_ok 32#usize b hb as ⟨r, a, hr, ha⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  have hbl : b.val.length = 32 := hb
  step with Edwards25519.from_bytes_spec h a as ⟨o1, ho1⟩
  rw [ha] at ho1
  by_cases hv : edValidEncode (leNat b.val)
  · rw [dite_eq_left hv] at ho1
    obtain ⟨q, rfl, hq⟩ := ho1
    have hon := edDecode_spec _ hv
    rw [deserialize_valid _ hbl hv,
      show edDecode (leNat b.val) = (⟨edDecode (leNat b.val), hon.1⟩ : EdG).1 from rfl, ofPoint_of]
    generalize (⟨edDecode (leNat b.val), hon.1⟩ : EdG) = g at hq ⊢
    simp only
    step with not_identity_spec h g q hq as ⟨o2, h1, h2⟩
    by_cases hg : g = 1
    · rw [h1 hg]
      simp [hg, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · rw [h2 hg]
      simp only [bind_ok]
      step with minus_one_spec as ⟨m, hm⟩
      step with Edwards25519.mul_spec h hmul q m g hq (by rw [hm]; simp [n25519]) as ⟨p, hp⟩
      step with add_spec h p q _ g hp hq as ⟨p1, hp1⟩
      have hgL : g ^ wordsNat m.val * g = g ^ n25519 := by
        rw [hm, ← pow_succ, Nat.sub_add_cancel (by simp [n25519])]
      rw [hgL] at hp1
      step with not_identity_spec h _ p1 hp1 as ⟨o3, h3, h4⟩
      by_cases hL : g ^ n25519 = 1
      · rw [h3 hL]
        simp only [hL, ne_eq, hg, not_false_eq_true, and_self, ↓reduceDIte, WP.spec_ok]
        exact ⟨q, rfl, hq⟩
      · rw [h4 hL]
        simp [hL]
  · rw [dite_eq_right hv] at ho1
    subst ho1
    rw [deserialize_invalid _ hv]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem element_from_checked (h : Runs) (X : Pt) (b : Slice U8) (hb : b.val = suite.serialize X) (_hX : X ≠ 0) :
    FG.element_from_checked b ⦃ o => ∃ e, o = some e ∧ Rep (pt X) e.val ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.element_from_checked
  have hl : b.length = 32 := by simp [Slice.length, hb, serialize_len]
  step with try_from_shared_ok 32#usize b hl as ⟨r, a, hr, ha⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  exact Edwards25519.from_bytes_string h a (pt X) (by rw [ha, hb]; rfl)

theorem mul_base (h : Runs) (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.mul_base s ⦃ e => Rep (pt (n • gen)) e.val ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.mul_base
  apply WP.spec_mono (Edwards25519.mul_base_spec h s)
  intro q hq
  rw [hs.1] at hq
  exact hq

theorem public_mul_base_add (h : Runs) (hmsm : Msm.MsmRuns) (g : Nat) (X : Pt) (e : mid.edwards25519.Point) (p : Nat)
    (sg sp : mid.edwards25519.Scalar) (he : Rep (pt X) e.val) (hg : SRep g sg) (hp : SRep p sp) :
    FG.public_mul_base_add sg e sp ⦃ o =>
      (g • gen + p • X = 0 → o = none) ∧
      (g • gen + p • X ≠ 0 → ∃ e', o = some e' ∧ Rep (pt (g • gen + p • X)) e'.val) ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.public_mul_base_add
  step with Edwards25519.public_mul_base_add_spec h hmsm e (pt X) he sg sp
    -- BEGIN mux
    (by rw [hp.1]; exact lt_trans hp.2 (by decide))
    -- END mux
    as ⟨r, hr⟩
  rw [hg.1, hp.1] at hr
  change Rep (pt (g • gen + p • X)) r.val at hr
  apply WP.spec_mono (not_identity_spec h _ r hr)
  rintro o ⟨h1, h2⟩
  simp only [ne_eq, pt_eq_one] at h1 h2
  exact ⟨h1, fun hn => ⟨r, h2 hn, hr⟩⟩

theorem foldl_sum (terms : List (Pt × Nat)) (a : Pt) :
    terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) a = a + (terms.map fun pn => pn.2 • pn.1).sum := by
  induction terms generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; abel

/-- The points the terms' points hold, whose weighted sum is the terms'. -/
theorem sum_reps (terms : List (Pt × Nat)) (xs : List Ed25519Sum.Term)
    (hF : List.Forall₂ (fun (pn : Pt × Nat) (es : Ed25519Sum.Term) => Rep (pt pn.1) es.1.val ∧ SRep pn.2 es.2)
      terms xs) :
    (∀ n < xs.length, Rep (terms.map fun pn => pt pn.1)[n]! (xs[n]!).1.val) ∧
      Msm.inputs (terms.map fun pn => pt pn.1) xs = pt (terms.map fun pn => pn.2 • pn.1).sum := by
  induction hF with
  | nil => exact ⟨fun n hn => absurd hn (by simp), rfl⟩
  | cons hr _ ih =>
    rename_i pn es terms xs
    obtain ⟨hreps, hin⟩ := ih
    refine ⟨fun n hn => ?_, ?_⟩
    · cases n with
      | zero => simpa using hr.1
      | succ n => simpa using hreps n (by simpa using hn)
    · simp only [Msm.inputs, List.map_cons, List.zipWith_cons_cons, List.prod_cons, List.sum_cons] at hin ⊢
      rw [hin, hr.2.1]
      rfl

theorem public_mul_sum (h : Runs) (hmsm : Msm.MsmRuns)
    {T I : Type} (ii : core.iter.traits.collect.IntoIterator T (mid.edwards25519.Point × mid.edwards25519.Scalar) I)
    (t : T) (it : I) (hit : ii.into_iter t = ok it) (xs : List (mid.edwards25519.Point × mid.edwards25519.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (Pt × Nat))
    (hF : List.Forall₂ (fun (pn : Pt × Nat) (es : mid.edwards25519.Point × mid.edwards25519.Scalar) =>
      Rep (pt pn.1) es.1.val ∧ SRep pn.2 es.2) terms xs) :
    FG.public_mul_sum ii t ⦃ o =>
      (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
      (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0 ≠ 0 →
        ∃ e, o = some e ∧ Rep (pt (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0)) e.val) ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.public_mul_sum
  obtain ⟨hreps, hin⟩ := sum_reps terms xs hF
  step with Ed25519Sum.public_mul_sum_spec h hmsm ii t it hit xs hy _ (by simp [hF.length_eq]) hreps
    -- BEGIN mux
    (OprfRistretto.scalars_lt (fun pn es => Rep (pt pn.1) es.1.val) terms xs hF)
    -- END mux
    as ⟨r, hr⟩
  rw [hin] at hr
  rw [foldl_sum, zero_add]
  apply WP.spec_mono (not_identity_spec h _ r hr)
  rintro o ⟨h1, h2⟩
  simp only [ne_eq, pt_eq_one] at h1 h2
  exact ⟨h1, fun hn => ⟨r, h2 hn, hr⟩⟩

/-! ## Hashing -/

theorem context_val :
    high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.CONTEXT.val = contextString := by
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.CONTEXT
  rfl

theorem hash_to_scalar (sha : RunsSha512) (tag : Slice U8) (htl : tag.length ≤ 5) (msg : Std.Array (Slice U8) 4#usize)
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
    FG.hash_to_scalar tag msg ⦃ r =>
      ∃ s, r = .Ok s ∧ SRep (suite.hashToScalar tag.val (msg.val.map (·.val)).flatten) s ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.hash_to_scalar
  have hcl : high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.CONTEXT.length = 23 := by
    simp [Slice.length, context_val, contextString]
  step with FrostRistretto.sha512_spec sha high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.CONTEXT
    tag msg (by omega) as ⟨a, ha⟩
  step with ristretto255_scalar_from_uniform_bytes a as ⟨s, hs⟩
  refine ⟨s, rfl, ?_, Nat.mod_lt _ (by simp [n25519])⟩
  rw [hs, ha, context_val]
  rfl

theorem hash_challenge (sha : RunsSha512) (msg : Std.Array (Slice U8) 3#usize)
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
    FG.hash_challenge msg ⦃ r => ∃ s, r = .Ok s ∧ SRep (suite.H2 (msg.val.map (·.val)).flatten) s ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.hash_challenge
  simp only [lift, bind_ok]
  step with FrostRistretto.sha512_spec sha (Array.to_slice (Std.Array.empty U8)) (Array.to_slice (Std.Array.empty U8)) msg
    (by simp only [Slice.length, Array.val_to_slice, Frost.empty_val, List.length_nil]; omega) as ⟨a, ha⟩
  step with ristretto255_scalar_from_uniform_bytes a as ⟨s, hs⟩
  refine ⟨s, rfl, ?_, Nat.mod_lt _ (by simp [n25519])⟩
  rw [hs, ha]
  simp [suite, Array.val_to_slice]

/-! ## The contract -/

theorem identifier_new (h : Runs) (b : Slice U8) :
    high.frost.Identifier.new { id := .Ed25519Sha512 } b ⦃ r =>
      (∀ i, suite.deserializeScalar b.val = some i → i ≠ 0 →
        ∃ id, r = .Ok id ∧ Frost.IdRep suite .Ed25519Sha512 i id) ∧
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
    simp [hds, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `Ed25519` meets `DecodeLawful` against its FROST suite, under none of
the hashing or multi-scalar multiplication hypotheses `lawful` takes. Where
the target has an AVX2 path it takes `MulAvx2`, since `element_from_bytes`
checks a point's order by multiplying it by `L - 1`. -/
noncomputable def decodeLawful (h : Runs) (hmul : Edwards25519.MulAvx2) :
    Frost.DecodeLawful FG suite .Ed25519Sha512 where
  Rep X e := Rep (pt X) e.val
  ScRep := SRep
  elementLen := 32#usize
  elementLen_ok := elementLen_ok
  elementLen_le := by decide
  elementLen_pos := by decide
  suite_ok := by with_unfolding_all rfl
  order_gt := by simp [suite, n25519]
  order_le := by simp [suite, n25519]
  serialize_len := serialize_len
  deserialize_serialize := deserialize_serialize
  deserialize_of_ne := deserialize_of_ne
  scalar_from_bytes := fun b => by
    apply WP.spec_mono (scalar_from_bytes b)
    intro o
    cases suite.deserializeScalar b.val <;> exact id
  element_from_bytes := fun b hb => by
    apply WP.spec_mono (element_from_bytes h hmul b (by simpa using hb))
    intro o
    cases suite.deserialize b.val <;> exact id
  identifier_new := identifier_new h

/-- `Ed25519` meets `VssLawful` against its FROST suite, under none of the
hashing hypotheses `lawful` takes. -/
noncomputable def vssLawful (h : Runs) (hmul : Edwards25519.MulAvx2) (hmsm : Msm.MsmRuns) :
    Frost.VssLawful FG suite .Ed25519Sha512 where
  toDecodeLawful := decodeLawful h hmul
  little_ok := by with_unfolding_all rfl
  order_prime := n25519_prime
  order_nsmul := order_nsmul
  generator_ne := gen_ne
  scRep_lt := fun _ _ (hs : SRep _ _) => hs.2
  is_zero := is_zero
  mul_add := mul_add h
  element_from_checked := element_from_checked h
  element_to_bytes := element_to_bytes h
  mul_base := fun n s hs _ => mul_base h n s hs
  public_mul_sum := fun ii t it hit xs hy terms hF _ => public_mul_sum h hmsm ii t it hit xs hy terms hF

/-- `Ed25519` meets `Lawful` against FROST(Ed25519, SHA-512). -/
noncomputable def lawful (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) :
    Frost.Lawful FG suite .Ed25519Sha512 where
  toVssLawful := vssLawful h hmul hmsm
  context := high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.CONTEXT
  context_ok := rfl
  context_val := context_val
  context_len := by simp [Slice.length, context_val, contextString]
  outputLen := 64#usize
  output_ok := by with_unfolding_all rfl
  output_le := by decide
  hash_len := fun m => by
    show (sha512 m).length = 64
    simp [sha512, sha512Words_length sha512Iv rfl]
  Absorbed := fun m c => Hashed sha512Iv c m
  new := context_new_spec
  update := fun m c b hc hl => context_update_spec sha sha512Iv c m b hc (by omega)
  finish_into := fun m c buf hc _ => by
    show mid.sha2.Sha512Context.finish c ⦃ out => out.val.take 64 = sha512 m ⦄
    apply WP.spec_mono (context_finish_spec sha sha512Iv c m hc)
    intro r hr
    rw [List.take_of_length_le (by simp), hr]
    rfl
  hash_to_scalar := fun tag msg htag hm =>
    hash_to_scalar sha tag (by rcases htag with ht | ht <;> simp [Slice.length, ht, rhoTag, nonceTag]) msg hm
  hash_challenge := fun msg hm => hash_challenge sha msg hm
  invert := invert
  neg := neg
  scalar_to_bytes := scalar_to_bytes
  public_mul_base_add := fun g P e p sg sp he _ hg hp => public_mul_base_add h hmsm g P e p sg sp he hg hp

/-! ## The public API -/

open Frost (PkRep ComRep PackRep Sorted ShareRep NoncesRep SigShareRep VssRep VssOk SigOk AggPost IdRep)

/-- Appendix C's `trusted_dealer_keygen` with the polynomial's coefficients
`ns`, none zero, the group's signing key first, which `deal` draws from the
system source: the VSS commitment and the shares of identifiers 1 to
`max_signers`. -/
theorem deal_with (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (coeffs : Slice mid.edwards25519.Scalar) (ns : List Nat)
    (hF : List.Forall₂ SRep ns coeffs.val) (hne : ∀ n ∈ ns, n ≠ 0) (h2 : 2 ≤ ns.length)
    (h16 : ns.length < 2 ^ 16) (maxS : U16) :
    high.frost.deal_with FG coeffs maxS ⦃ r =>
      VssRep suite .Ed25519Sha512 (suite.deal ns maxS.val).2 r.2 ∧
      List.Forall₂ (fun d sh => ShareRep suite .Ed25519Sha512 d.1 d.2 ((suite.deal ns maxS.val).2.headD 0) ns.length sh)
        (suite.deal ns maxS.val).1 r.1.val ⦄ :=
  Frost.deal_with_spec (lawful h sha hmsm hmul) coeffs ns hF hne h2 h16 maxS

/-- Section 5.1's `commit` by participant `i` with share `sk` and the
nonces' random bytes, which `SigningNonces::commit` draws from the system
source: `none` when a nonce is zero. -/
theorem commit_with (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2)
    (i sk : Nat) (P : suite.E) (t : Nat) (share : high.frost.SigningShare) (hs : ShareRep suite .Ed25519Sha512 i sk P t share)
    (random : Std.Array (Std.Array U8 32#usize) 2#usize) :
    high.frost.SigningNonces.commit_with FG share random ⦃ r =>
      (suite.nonceGenerate random.val[0]!.val sk = 0 ∨ suite.nonceGenerate random.val[1]!.val sk = 0 →
        r = .Ok none) ∧
      (suite.nonceGenerate random.val[0]!.val sk ≠ 0 → suite.nonceGenerate random.val[1]!.val sk ≠ 0 →
        ∃ n, r = .Ok (some n) ∧ NoncesRep suite .Ed25519Sha512 i sk P (suite.nonceGenerate random.val[0]!.val sk)
          (suite.nonceGenerate random.val[1]!.val sk) n) ⦄ :=
  Frost.commit_with_spec (lawful h sha hmsm hmul) i sk P t share hs random

/-- `SigningPackage::new`: the package of section 5.2's signers for the
group key `P`, sorting their commitments `l` by identifier, the order of
section 4.3's commitment list. -/
theorem package_new (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2)
    (P : suite.E) (pk : high.frost.PublicKey) (hpk : PkRep suite .Ed25519Sha512 P pk)
    (l : List (Nat × suite.E × suite.E)) (cs : Slice high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep suite .Ed25519Sha512) l cs.val) (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.SigningPackage.new pk cs msg ⦃ r =>
      (l.length = 0 ∨ 65535 < l.length → r = .Err .WrongLength) ∧
      (0 < l.length → l.length ≤ 65535 → ¬(l.map (·.1)).Nodup →
        r = .Err (.KeyRejected .DuplicateIdentifier)) ∧
      (0 < l.length → l.length ≤ 65535 → (l.map (·.1)).Nodup →
        Sorted suite (l.mergeSort fun a b => decide (a.1 ≤ b.1)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val = 0 →
          r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val ≠ 0 →
          ∃ p, r = .Ok p ∧ PackRep suite .Ed25519Sha512 P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val p)) ⦄ := by
  apply Frost.new_spec h (lawful h sha hmsm hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningNonces::sign`: section 5.2's `sign` with participant `i`'s
share `sk` and the nonces `d` and `e` it committed to, if the package has at
least the threshold `t` of signers. -/
theorem sign (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (held : low.entry.Entry.assert_held = ok ())
    (i sk : Nat) (P : suite.E) (t d e : Nat) (n : high.frost.SigningNonces) (hn : NoncesRep suite .Ed25519Sha512 i sk P d e n)
    (share : high.frost.SigningShare) (hs : ShareRep suite .Ed25519Sha512 i sk P t share)
    (l : List (Nat × suite.E × suite.E)) (msg : List U8) (p : high.frost.SigningPackage)
    (hp : PackRep suite .Ed25519Sha512 P l msg p) (hsort : Sorted suite l) :
    high.frost.SigningNonces.sign n share p ⦃ r =>
      (l.length < t → r = .Err .WrongLength) ∧
      (t ≤ l.length →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (i ∈ l.map (·.1) → (i, d • suite.generator, e • suite.generator) ∉ l →
          r = .Err (.KeyRejected .MismatchedCommitments)) ∧
        ((i, d • suite.generator, e • suite.generator) ∈ l →
          ∃ z s, suite.sign i sk P d e msg l = some z ∧ r = .Ok s ∧ SigShareRep suite .Ed25519Sha512 i z s)) ⦄ := by
  apply Frost.sign_spec h held (lawful h sha hmsm hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::verify_share`: section 5.4's `verify_signature_share`
of participant `i`'s share `z`, whose public key share the VSS commitment
`Cs` of the package's group key gives. -/
theorem verify_share (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .Ed25519Sha512 P l msg p) (hsort : Sorted suite l)
    (i z : Nat) (share : high.frost.SignatureShare) (hs : SigShareRep suite .Ed25519Sha512 i z share)
    (Cs : List suite.E) (v : high.frost.VssCommitment) (hv : VssRep suite .Ed25519Sha512 Cs v) :
    high.frost.SigningPackage.verify_share p share v ⦃ r =>
      (Cs.headD 0 ≠ P → r = .Err (.KeyRejected .MismatchedPublicKey)) ∧
      (Cs.headD 0 = P →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (∀ c ∈ l, c.1 = i →
          (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg → r = .Ok ()) ∧
          (¬ (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg) → r = .Err .BadSignature))) ⦄ := by
  apply Frost.verify_share_spec h (lawful h sha hmsm hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::aggregate`: section 5.3's `aggregate` of the shares
`zs`, `(identifier, z)` pairs, if they name the package's signers. -/
theorem aggregate (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .Ed25519Sha512 P l msg p) (hsort : Sorted suite l)
    (zs : List (Nat × Nat)) (shares : Slice high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep suite .Ed25519Sha512 iz.1 iz.2 s) zs shares.val) :
    high.frost.SigningPackage.aggregate p shares ⦃ r =>
      (zs.length ≠ l.length → r = .Err .WrongLength) ∧ (zs.length = l.length → AggPost suite P l msg zs r) ⦄ := by
  apply Frost.aggregate_spec h (lawful h sha hmsm hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `PublicKey::new`: section 6's `DeserializeElement` of the bytes. -/
theorem public_key_new (h : Runs) (hmul : Edwards25519.MulAvx2) (bytes : Slice U8) :
    high.frost.PublicKey.new { id := .Ed25519Sha512 } bytes ⦃ r =>
      (∀ P, suite.deserialize bytes.val = some P → ∃ pk, r = .Ok pk ∧ PkRep suite .Ed25519Sha512 P pk) ∧
      (suite.deserialize bytes.val = none → ∃ e, r = .Err e) ⦄ := by
  apply Frost.public_key_new_spec h (decodeLawful h hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `VssCommitment::new`: the VSS commitment the bytes encode, as Appendix
C.2's `vss_verify` takes it. -/
theorem vss_new (h : Runs) (hmul : Edwards25519.MulAvx2) (bytes : Slice U8) :
    high.frost.VssCommitment.new { id := .Ed25519Sha512 } bytes ⦃ r =>
      (VssOk suite bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep suite .Ed25519Sha512 Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk suite bytes.val → ∃ e, r = .Err e) ⦄ := by
  apply Frost.vss_new_spec h (decodeLawful h hmul) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningShare::from_scalar`: participant `i`'s signing share, if the
scalar passes Appendix C.2's `vss_verify` against the VSS commitment. -/
theorem from_scalar (h : Runs) (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (Cs : List suite.E) (v : high.frost.VssCommitment)
    (hv : VssRep suite .Ed25519Sha512 Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep suite .Ed25519Sha512 i id) (scalar : Slice U8) :
    high.frost.SigningShare.from_scalar id scalar v ⦃ r =>
      (∀ sk, suite.deserializeScalar scalar.val = some sk → sk ≠ 0 → suite.vssVerify i sk Cs →
        ∃ share, r = .Ok share ∧ ShareRep suite .Ed25519Sha512 i sk (Cs.headD 0) Cs.length share) ∧
      ((¬ ∃ sk, suite.deserializeScalar scalar.val = some sk ∧ sk ≠ 0 ∧ suite.vssVerify i sk Cs) → ∃ e, r = .Err e) ⦄ := by
  apply Frost.from_scalar_spec h (vssLawful h hmul hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-! ## Verification -/

theorem encode_mod (Q : EdPoint) (hQ : edOnCurve Q) : edEncode Q % 2 ^ 255 = Q.2.toNat := by
  obtain ⟨-, -, hy0, hy1, -⟩ := hQ
  have hy := edModEncode_of_onCurve Q.2 hy0 hy1
  unfold edEncode
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (edModEncode_lt_pow Q.2)]
  omega

/-- An element other than the identity is not of small order, so its
encoding's `y` is not on libsodium's list. -/
theorem not_small (X : Pt) (hX : X ≠ 0) : leNat (suite.serialize X) % 2 ^ 255 ∉ edSmallOrderY := by
  intro hm
  rw [suite_serialize, Edwards25519.leNat_edPointToString, encode_mod _ (pt X).2,
    ← edPow_8_eq_id_iff (pt X).2] at hm
  have h8 : pt X ^ 8 = 1 := Subtype.ext (by rw [EdG.pow_val, hm]; rfl)
  exact hX (pt_eq_one.1 ((pow_eq_one_iff_of_coprime (by norm_num [n25519])).1 ⟨h8, pt_mem X⟩))

open Classical in
/-- `PublicKey::verify` on FROST(Ed25519, SHA-512): RFC 8032's Ed25519
verification of the signature under the group key's encoding, by which
section 6.1 has this suite's signatures verified, on CPUs that run
s2n-bignum's Ed25519 routines. -/
theorem verify (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (hi : NoCurveIfma) (ha : NoAvxIfma) (P : suite.E)
    (pk : high.frost.PublicKey) (hpk : Frost.PkRep suite .Ed25519Sha512 P pk) (msg sig : Slice U8)
    (hm : msg.length ≤ 2 ^ 33) :
    high.frost.PublicKey.verify pk msg sig ⦃ r =>
      r = if ed25519Verifies (pt P).1 (suite.serialize P) msg.val sig.val then .Ok () else .Err .BadSignature ⦄ := by
  unfold high.frost.PublicKey.verify high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step with new_public_spec h
  simp only [high.frost.PublicKey.impl.suite, hpk.1, Frost.suite_id, bind_ok]
  step with Frost.as_ref_spec pk.bytes (suite.serialize P) (Frost.padded_holds hpk.2.1 ((serialize_len P).trans_le (by decide)))
    as ⟨s, hs⟩
  step with high_from_bytes_spec h sha hi ha s as ⟨r, hr⟩
  have hl : ¬s.length ≠ 32 := by simp only [Slice.length, hs, serialize_len P, ne_eq, not_true_eq_false, not_false_eq_true]
  have hso : leNat s.val % 2 ^ 255 ∉ edSmallOrderY := hs ▸ not_small P hpk.2.2
  have hv : edValidEncode (leNat s.val) := by rw [hs]; exact Edwards25519.valid_string (pt P).2
  simp only [hl, hso, hv, ↓reduceIte] at hr
  obtain ⟨vk, rfl, hvb, hvp⟩ := hr
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hd : edDecode (leNat s.val) = (pt P).1 := by rw [hs]; exact Edwards25519.decode_string (pt P).2
  rw [hd] at hvp
  apply WP.spec_mono (high_verify_spec h hmsm sha vk _ (pt P).2 hvp sig msg (by simp [Slice.length] at hm ⊢; omega))
  intro r hr
  rw [hr, hvb, hs]

/-- `Commitments::new`: participant `c.1`'s commitments `c`, if the bytes
encode them, in the form `package_new` takes. -/
theorem commitments_new (h : Runs) (hmul : Edwards25519.MulAvx2) (bytes : Slice U8) :
    high.frost.Commitments.new { id := .Ed25519Sha512 } bytes ⦃ r =>
      (∀ c, bytes.val = Frost.comBytes suite c → 0 < c.1 → c.1 < suite.order → c.2.1 ≠ 0 → c.2.2 ≠ 0 →
        ∃ x, r = .Ok x ∧ ComRep suite .Ed25519Sha512 c x) ∧
      (¬ Frost.ComOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.commitments_new_spec h (decodeLawful h hmul) bytes rfl

/-- `SignatureShare::new`: participant `i`'s share `z`, if the bytes encode
it, in the form `verify_share` and `aggregate` take. -/
theorem share_new (h : Runs) (hmul : Edwards25519.MulAvx2) (bytes : Slice U8) :
    high.frost.SignatureShare.new { id := .Ed25519Sha512 } bytes ⦃ r =>
      (∀ i z, bytes.val = suite.serializeScalar i ++ suite.serializeScalar z → 0 < i → i < suite.order →
        z < suite.order → ∃ s, r = .Ok s ∧ SigShareRep suite .Ed25519Sha512 i z s) ∧
      (¬ Frost.SigShareOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.share_new_spec h (decodeLawful h hmul) bytes (Frost.scalar_from_bytes_isSome (decodeLawful h hmul))

end rind.x86_64.FrostEd25519
