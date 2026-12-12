module
public import Rind.X86_64.FrostApi
public import Rind.X86_64.OprfRistretto
public import Proofs.Curve25519.Edwards.Order
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.frost curve25519 curve25519.Ristretto TwistedEdwardsModel

/-!
# FROST(ristretto255, SHA-512) on x86_64

`high::frost`'s `Ristretto255` group meets `Rind.X86_64.FrostGroup`'s
`Lawful` contract against RFC 9591 section 6.2's ciphersuite, so the generic
protocol theorems hold of it. The wire decoders (`public_key_new`, `vss_new`,
`commitments_new`, `share_new`) are proven over `decodeLawful` and
`from_scalar` over `vssLawful`, neither of which takes `RunsSha512`.

The suite's group is edwards25519's subgroup of prime order `L`: each class of
even points under `curve25519.edwards.Rel`, a ristretto255 element, holds exactly one of
its points, the one `proj` picks. An implementation element holds a point of
its class, as in `Rind.X86_64.OprfRistretto`.
-/

namespace rind.x86_64.FrostRistretto

open OprfRistretto
open Msm (Rep)

/-- edwards25519's subgroup of prime order `L`. -/
abbrev Pt := ↥(AddSubgroup.torsionBy curve25519.edwards.Point (L : ℕ))

theorem mem_pt {P : curve25519.edwards.Point} : P ∈ AddSubgroup.torsionBy curve25519.edwards.Point (L : ℕ) ↔ L • P = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

theorem val_nsmul_L (X : Pt) : L • X.val = 0 := mem_pt.1 X.property

theorem even_val (X : Pt) : Even X.val := by
  rw [even_iff_four_mul_L_nsmul, ← smul_smul, val_nsmul_L, smul_zero]

/-- `3L + 1` is a multiple of 8 and 1 more than a multiple of `L`. -/
theorem k_eq : ∃ q, 3 * L + 1 = 8 * q := ⟨(3 * L + 1) / 8, by rw [L_eq]; unfold n25519; norm_num⟩

/-- The point of a class in the subgroup of prime order: `(3L + 1)P`. -/
noncomputable def proj (P : curve25519.edwards.Point) : Pt :=
  ⟨(3 * L + 1) • P, mem_pt.2 (by
    obtain ⟨q, hq⟩ := k_eq
    rw [smul_smul, hq, show L * (8 * q) = q * (8 * L) by ring, ← smul_smul, eight_mul_L_nsmul, smul_zero])⟩

theorem proj_val (X : Pt) : proj X.val = X := by
  apply Subtype.ext
  show (3 * L + 1) • X.val = X.val
  rw [add_nsmul, one_nsmul, ← smul_smul, val_nsmul_L, smul_zero, zero_add]

theorem four_sub {P Q : curve25519.edwards.Point} (h : curve25519.edwards.Rel P Q) : 4 • (P - Q) = 0 := by
  rw [rel_iff_sub_mem, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, AddSubgroup.torsionBy.nsmul_iff] at h
  exact h

theorem proj_rel {P Q : curve25519.edwards.Point} (h : curve25519.edwards.Rel P Q) : proj P = proj Q := by
  apply Subtype.ext
  show (3 * L + 1) • P = (3 * L + 1) • Q
  obtain ⟨q, hq⟩ := k_eq
  rw [← sub_eq_zero, ← smul_sub, hq, show 8 * q = (2 * q) * 4 by ring, ← smul_smul, four_sub h, smul_zero]

theorem rel_proj {P : curve25519.edwards.Point} (hP : Even P) : curve25519.edwards.Rel P (proj P).val := by
  rw [rel_iff_sub_mem, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, AddSubgroup.torsionBy.nsmul_iff]
  show 4 • (P - (3 * L + 1) • P) = 0
  rw [smul_sub, smul_smul, show 4 * (3 * L + 1) = 3 * (4 * L) + 4 by ring, add_nsmul, ← smul_smul,
    (even_iff_four_mul_L_nsmul P).1 hP, smul_zero, zero_add, sub_self]

theorem proj_zero : proj 0 = 0 := Subtype.ext (smul_zero _)

theorem rel_zero_iff_eq (X : Pt) : curve25519.edwards.Rel X.val 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [← proj_val X, proj_rel h, proj_zero]
  · rintro rfl
    exact rel_refl _

theorem val_add (X Y : Pt) : (X + Y).val = X.val + Y.val := rfl

theorem val_nsmul (n : Nat) (X : Pt) : (n • X).val = n • X.val := rfl

theorem val_foldl (terms : List (Pt × Nat)) (a : Pt) :
    (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) a).val =
      (terms.map fun (pn : Pt × Nat) => (pn.1.val, pn.2)).foldl
        (fun (M : curve25519.edwards.Point) (pn : curve25519.edwards.Point × Nat) => pn.2 • pn.1 + M) a.val := by
  induction terms generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, ih]; rfl

/-- An element holds a point of every point's class it holds. -/
theorem erep_rel {P Q : curve25519.edwards.Point} {e : mid.ristretto255.Element} (he : ERep P e) (h : curve25519.edwards.Rel P Q) :
    ERep Q e := by
  obtain ⟨hP, R, hPR, hR⟩ := he
  exact ⟨even_of_rel hP h, R, rel_trans (rel_symm h) hPR, hR⟩

/-! ## The suite -/

/-- `"FROST-RISTRETTO255-SHA512-v1"`. -/
def contextString : List U8 := [70#u8, 82#u8, 79#u8, 83#u8, 84#u8, 45#u8, 82#u8, 73#u8, 83#u8, 84#u8,
  82#u8, 69#u8, 84#u8, 84#u8, 79#u8, 50#u8, 53#u8, 53#u8, 45#u8, 83#u8, 72#u8, 65#u8, 53#u8, 49#u8, 50#u8,
  45#u8, 118#u8, 49#u8]

/-- `"chal"`. -/
def chalTag : List U8 := [99#u8, 104#u8, 97#u8, 108#u8]

theorem basepoint_mem : L • basepoint = 0 := by
  rw [← addOrderOf_basepoint]; exact addOrderOf_nsmul_eq_zero _

/-- RFC 9591 section 6.2's FROST(ristretto255, SHA-512): an element encodes
as RFC 9496's encoding of its class, and `DeserializeElement` is RFC 9496's
`Decode`, refusing the identity. -/
noncomputable def suite : Suite where
  E := Pt
  contextString := contextString
  order := n25519
  generator := ⟨basepoint, mem_pt.2 basepoint_mem⟩
  serialize X := oprf.ristretto255.serialize X.val
  deserialize b := (oprf.ristretto255.deserialize b).map proj
  littleEndian := true
  hash := sha512
  hashToScalar tag m := leNat (sha512 (contextString ++ tag ++ m)) % n25519
  H2 m := leNat (sha512 (contextString ++ chalTag ++ m)) % n25519

abbrev FG := high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context

/-- The generator. -/
noncomputable def gen : Pt := ⟨basepoint, mem_pt.2 basepoint_mem⟩

theorem order_nsmul (X : Pt) : n25519 • X = 0 := by
  rw [← L_eq]; exact AddSubgroup.torsionBy.nsmul X

theorem gen_ne : gen ≠ 0 := fun h => basepoint_not_rel ((rel_zero_iff_eq gen).2 h)

open Classical in
theorem deserialize_serialize (b : List U8) (X : Pt) (hd : suite.deserialize b = some X) :
    suite.serialize X = b ∧ X ≠ 0 := by
  change (oprf.ristretto255.deserialize b).map proj = some X at hd
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨hs, hn⟩ := OprfRistretto.deserialize_serialize b P hP
  have hev : Even P := by
    change (if b.length = 32 then (decodeRepNat (leNat b)).filter
      (fun P => decide ¬curve25519.edwards.Rel P 0) else none) = some P at hP
    split_ifs at hP
    exact even_decodeRepNat (Option.filter_eq_some_iff.mp hP).1
  refine ⟨?_, fun h0 => hn (rel_trans (rel_proj hev) ((rel_zero_iff_eq _).2 h0))⟩
  show leBytesOf 32 (encodeRepNat (proj P).val) = b
  rw [← encodeRepNat_rel hev (rel_proj hev)]
  exact hs

open Classical in
theorem oprf_deserialize (b : List U8) (hb : b.length = 32) (P : curve25519.edwards.Point)
    (hd : decodeRepNat (leNat b) = some P) (hn : ¬curve25519.edwards.Rel P 0) :
    oprf.ristretto255.deserialize b = some P := by
  change (if b.length = 32 then (decodeRepNat (leNat b)).filter
    (fun P => decide ¬curve25519.edwards.Rel P 0) else none) = some P
  simp [hb, hd, hn]

theorem suite_deserialize (b : List U8) : suite.deserialize b = (oprf.ristretto255.deserialize b).map proj := rfl

theorem suite_serialize (X : Pt) : suite.serialize X = oprf.ristretto255.serialize X.val := rfl

theorem deserialize_of_ne (X : Pt) (hX : X ≠ 0) : suite.deserialize (suite.serialize X) = some X := by
  obtain ⟨Q, hQ, hXQ⟩ := decodeRepNat_encodeRepNat (even_val X)
  have hn : ¬curve25519.edwards.Rel Q 0 := fun h => hX ((rel_zero_iff_eq X).1 (rel_trans hXQ h))
  have hl : (oprf.ristretto255.serialize X.val).length = 32 := length_leBytesOf 32 _
  have hv : leNat (oprf.ristretto255.serialize X.val) = encodeRepNat X.val := by
    show leNat (leBytesOf 32 (encodeRepNat X.val)) = _
    rw [Edwards25519.leNat_leBytesOf, Nat.mod_eq_of_lt (encodeRepNat_lt_two_pow_256 _)]
  rw [suite_serialize, suite_deserialize, oprf_deserialize _ hl Q (by rw [hv]; exact hQ) hn, Option.map_some, ← proj_rel hXQ, proj_val]

/-! ## Scalars -/

theorem is_zero (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.is_zero s ⦃ b => b = decide (n = 0) ⦄ := by
  have h := OprfRistretto.is_zero n s hs
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.is_zero at h
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.is_zero
  exact h

theorem invert (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) (hn : n ≠ 0) :
    FG.invert s ⦃ t => SRep ((n : ZMod suite.order)⁻¹).val t ⦄ := by
  have h := OprfRistretto.invert n s hs hn
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.invert at h
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.invert
  exact h

theorem neg (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    FG.neg s ⦃ t => SRep ((suite.order - n) % suite.order) t ⦄ := by
  have h := OprfRistretto.neg n s hs
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.neg at h
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.neg
  exact h

theorem mul_add (h : Runs) (a b c : Nat) (sa sb sc : mid.edwards25519.Scalar) (ha : SRep a sa) (hb : SRep b sb)
    (hc : SRep c sc) : FG.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % suite.order) t ⦄ := by
  have h := OprfRistretto.mul_add a b c sa sb sc ha hb hc h
  dsimp only [FG, OprfRistretto.G] at h ⊢
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.mul_add at h
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.mul_add
  exact h

theorem scalar_from_bytes (b : Std.Array U8 32#usize) :
    FG.scalar_from_bytes b ⦃ o =>
      match suite.deserializeScalar b.val with
      | some n => ∃ s, o = some s ∧ SRep n s
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.scalar_from_bytes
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
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.scalar_to_bytes
  apply WP.spec_mono (Edwards25519.scalar_to_bytes_spec s)
  intro a ha
  simp only [Suite.serializeScalar, suite, ↓reduceIte]
  exact (leBytesOf_of_leNat (by simp) (ha.trans hs.1)).symm

/-! ## Elements -/

theorem elementLen_ok : FG.ELEMENT_LEN = ok 32#usize := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.ELEMENT_LEN
  rfl

theorem serialize_len (X : Pt) : (suite.serialize X).length = 32 := length_leBytesOf 32 _

/-- `not_identity`: the element unless its class is the identity's. -/
theorem not_identity_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (P : curve25519.edwards.Point)
    (e : mid.ristretto255.Element) (he : ERep P e) :
    high.frost.Ristretto255.not_identity e ⦃ o =>
      (curve25519.edwards.Rel P 0 → o = none) ∧ (¬curve25519.edwards.Rel P 0 → o = some e) ⦄ := by
  have hw := OprfRistretto.not_identity_spec h held P e he
  unfold high.oprf.not_identity at hw
  unfold high.frost.Ristretto255.not_identity
  exact hw

theorem element_to_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (X : Pt)
    (e : mid.ristretto255.Element) (he : ERep X.val e) :
    FG.element_to_bytes e ⦃ b => Frost.Padded b (suite.serialize X) ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.element_to_bytes
  rw [show high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.ELEMENT_LEN = 32#usize
    by unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.ELEMENT_LEN; rfl]
  unfold high.frost.Bytes.zeroed
  simp only [bind_ok]
  step with Frost.as_mut_spec { bytes := Std.Array.repeat 33#usize 0#u8, len := 32#usize } (by simp)
    as ⟨s, back, hs, hback⟩
  step with to_bytes_spec h held X.val e he as ⟨a, ha⟩
  simp only [lift, bind_ok]
  have hal : a.val.length = 32 := a.property
  step with core.slice.Slice.copy_from_slice.step_spec _ s a.to_slice (by simp [hs, Slice.length, hal])
    as ⟨o, ho⟩
  have hol : o.length = 32 := by simp [Slice.length, ho, hal]
  obtain ⟨h1, h2⟩ := hback o (by simpa using hol)
  refine ⟨by rw [h1]; simpa using (serialize_len X).symm, ?_⟩
  rw [h2, ho, Array.val_to_slice, ha]
  simp only [suite, Array.repeat]
  rw [show (oprf.ristretto255.serialize X.val).length = 32 from serialize_len X]
  rfl

open Classical in
theorem element_from_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (b : Slice U8)
    (hb : b.length = 32) :
    FG.element_from_bytes b ⦃ o =>
      match suite.deserialize b.val with
      | some X => ∃ e, o = some e ∧ ERep X.val e
      | none => o = none ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.element_from_bytes
  step with try_from_shared_ok 32#usize b hb as ⟨r, a, hr, ha⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  rw [ristretto255_from_bytes h held a, ha, bind_ok]
  have hbl : b.val.length = 32 := hb
  change _ ⦃ o => match ((if b.val.length = 32 then (decodeRepNat (leNat b.val)).filter
    (fun P => decide ¬curve25519.edwards.Rel P 0) else none)).map proj with
      | some X => ∃ e, o = some e ∧ ERep X.val e
      | none => o = none ⦄
  simp only [hbl, ↓reduceIte]
  cases hd : decodeRepNat (leNat b.val) with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some P =>
    have hev := even_decodeRepNat hd
    have hrep : ERep P (Fe25519.pack (Fe25519.repr P.x) (Fe25519.repr P.y) (Fe25519.repr 1)
        (Fe25519.repr (P.x * P.y))) := ⟨hev, P, rel_refl P, decoded_rep P⟩
    simp only [Option.map_some, bind_ok]
    apply WP.spec_mono (not_identity_spec h held P _ hrep)
    rintro o ⟨h1, h2⟩
    by_cases hn : curve25519.edwards.Rel P 0
    · simp [Option.filter_some, hn, h1 hn]
    · simp only [Option.filter_some, hn, not_false_eq_true, decide_true, ↓reduceIte, Option.map_some]
      exact ⟨_, h2 hn, erep_rel hrep (rel_proj hev)⟩

theorem element_from_checked (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (X : Pt) (b : Slice U8)
    (hb : b.val = suite.serialize X) (hX : X ≠ 0) :
    FG.element_from_checked b ⦃ o => ∃ e, o = some e ∧ ERep X.val e ⦄ := by
  dsimp only [FG]
  have hl : b.length = 32 := by simp [Slice.length, hb, serialize_len]
  apply WP.spec_mono (element_from_bytes h held b hl)
  intro o ho
  rw [hb, deserialize_of_ne X hX] at ho
  exact ho

theorem mul_base (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (n : Nat) (s : mid.edwards25519.Scalar)
    (hs : SRep n s) : FG.mul_base s ⦃ e => ERep (n • gen).val e ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.mul_base
  apply WP.spec_mono (ristretto255_mul_base h held s)
  intro q hq
  rw [hq, hs.1]
  exact ⟨even_nsmul even_basepoint n, n • basepoint, rel_refl _, decoded_rep _⟩

theorem public_mul_base_add (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns)
    (g : Nat) (X : Pt) (e : mid.ristretto255.Element) (p : Nat) (sg sp : mid.edwards25519.Scalar)
    (he : ERep X.val e) (hg : SRep g sg) (hp : SRep p sp) :
    FG.public_mul_base_add sg e sp ⦃ o =>
      (g • gen + p • X = 0 → o = none) ∧
      (g • gen + p • X ≠ 0 → ∃ e', o = some e' ∧ ERep (g • gen + p • X).val e') ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.public_mul_base_add
    mid.ristretto255.Element.public_mul_base_add
  obtain ⟨hP, Q, hPQ, hQ⟩ := he
  step with Edwards25519.public_mul_base_add_spec h hmsm e (toG Q) hQ sg sp
    -- BEGIN mux
    (by rw [hp.1]; exact lt_trans hp.2 (by decide))
    -- END mux
    as ⟨r, hr⟩
  rw [hg.1, hp.1, ← toG_basepoint, ← toG_nsmul, ← toG_nsmul, ← toG_add] at hr
  have he' : ERep (g • gen + p • X).val r :=
    ⟨even_val _, _, rel_add (rel_refl _) (rel_nsmul p hPQ), hr⟩
  apply WP.spec_mono (not_identity_spec h held _ r he')
  rintro o ⟨h1, h2⟩
  rw [rel_zero_iff_eq] at h1 h2
  exact ⟨h1, fun hn => ⟨r, h2 hn, he'⟩⟩

theorem public_mul_sum (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns)
    {T I : Type} (ii : core.iter.traits.collect.IntoIterator T (mid.ristretto255.Element × mid.edwards25519.Scalar) I)
    (t : T) (it : I) (hit : ii.into_iter t = ok it) (xs : List (mid.ristretto255.Element × mid.edwards25519.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (Pt × Nat))
    (hF : List.Forall₂ (fun (pn : Pt × Nat) (es : mid.ristretto255.Element × mid.edwards25519.Scalar) =>
      ERep pn.1.val es.1 ∧ SRep pn.2 es.2) terms xs) :
    FG.public_mul_sum ii t ⦃ o =>
      (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
      (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0 ≠ 0 →
        ∃ e, o = some e ∧ ERep (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0).val e) ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.public_mul_sum
  have hF' : List.Forall₂ (fun (pn : curve25519.edwards.Point × Nat) (es : mid.ristretto255.Element × mid.edwards25519.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) (terms.map fun (pn : Pt × Nat) => (pn.1.val, pn.2)) xs := by
    rw [List.forall₂_map_left_iff]; exact hF
  obtain ⟨Qs, hl, hreps, hev, hrel, hin⟩ := sum_reps _ xs hF'
  step with Ed25519Sum.ristretto_mul_sum_spec h hmsm ii t it hit xs hy (Qs.map toG) (by simp [hl]) hreps
    -- BEGIN mux
    (scalars_lt (fun pn es => ERep pn.1 es.1) _ xs hF')
    -- END mux
    as ⟨r, hr⟩
  rw [hin] at hr
  have hval := val_foldl terms 0
  rw [foldl_sum, show ((0 : Pt) : curve25519.edwards.Point) = 0 from rfl, zero_add] at hval
  have he' : ERep (terms.foldl (fun (M : Pt) (pn : Pt × Nat) => pn.2 • pn.1 + M) 0).val r := by
    rw [hval]; exact ⟨hev, _, hrel, hr⟩
  apply WP.spec_mono (not_identity_spec h held _ r he')
  rintro o ⟨h1, h2⟩
  rw [rel_zero_iff_eq] at h1 h2
  exact ⟨h1, fun hn => ⟨r, h2 hn, he'⟩⟩

/-! ## Hashing -/

theorem context_val :
    high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.CONTEXT.val = contextString := by
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.CONTEXT
  rfl

theorem into_iter_next {T : Type} {N : Usize} (l : List T) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N) ⟨l⟩ ⦃ o it =>
      o = l.head? ∧ it = ⟨l.tail⟩ ⦄ := by
  cases l <;> simp [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, WP.spec_ok]

/-- `sha512`'s loop absorbs each part in turn. -/
theorem sha512_loop_spec (sha : RunsSha512) {N : Usize} (parts : List (Slice U8)) (c : mid.sha2.Sha512Context)
    (m : List U8) (hc : Hashed sha512Iv c m) (hl : m.length + (parts.map (·.val)).flatten.length < 2 ^ 64) :
    high.frost.sha512_loop (N := N) ⟨parts⟩ c ⦃ c' => Hashed sha512Iv c' (m ++ (parts.map (·.val)).flatten) ⦄ := by
  unfold high.frost.sha512_loop
  apply loop.spec_decr_nat (fun x => x.1.rest.length)
    (fun x => ∃ pre, parts = pre ++ x.1.rest ∧ Hashed sha512Iv x.2 (m ++ (pre.map (·.val)).flatten))
  · rintro ⟨⟨rest⟩, c1⟩ ⟨pre, hpre, hc1⟩
    simp only at hpre hc1
    unfold high.frost.sha512_loop.body
    step with into_iter_next rest as ⟨o, it', ho, hit⟩
    subst ho hit
    cases rest with
    | nil =>
      simp only [List.head?_nil, WP.spec_ok]
      rw [hpre, List.append_nil]
      exact hc1
    | cons x xs =>
      simp only [List.head?_cons, List.tail_cons]
      have hlx : (m ++ (pre.map (·.val)).flatten).length + x.length < 2 ^ 64 := by
        rw [hpre] at hl
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.length_append]
          at hl ⊢
        simp only [Slice.length]
        omega
      step with context_update_spec sha sha512Iv c1 _ x hc1 hlx as ⟨c2, hc2⟩
      refine ⟨⟨pre ++ [x], by rw [hpre]; simp, ?_⟩, by simp⟩
      simpa [List.append_assoc] using hc2
  · exact ⟨[], rfl, by simpa using hc⟩

/-- `sha512`: SHA-512 of the prefix, the tag and the parts. -/
theorem sha512_spec (sha : RunsSha512) {N : Usize} (pre tag : Slice U8) (msg : Std.Array (Slice U8) N)
    (hl : pre.length + tag.length + (msg.val.map (·.val)).flatten.length < 2 ^ 64) :
    high.frost.sha512 pre tag msg ⦃ a => a.val = sha512 (pre.val ++ tag.val ++ (msg.val.map (·.val)).flatten) ⦄ := by
  unfold high.frost.sha512
  step with context_new_spec as ⟨c0, hc0⟩
  step with context_update_spec sha sha512Iv c0 [] pre hc0 (by simp [Slice.length] at hl ⊢; omega) as ⟨c1, hc1⟩
  step with context_update_spec sha sha512Iv c1 _ tag hc1 (by simp [Slice.length] at hl ⊢; omega) as ⟨c2, hc2⟩
  rw [array_into_iter, bind_ok]
  step with sha512_loop_spec sha msg.val c2 _ hc2 (by simp [Slice.length] at hl ⊢; omega) as ⟨c3, hc3⟩
  apply WP.spec_mono (context_finish_spec sha sha512Iv c3 _ hc3)
  intro r hr
  rw [hr]
  simp only [List.nil_append]
  rfl

theorem hash_to_scalar (sha : RunsSha512) (tag : Slice U8) (htl : tag.length ≤ 5) (msg : Std.Array (Slice U8) 4#usize)
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
    FG.hash_to_scalar tag msg ⦃ r =>
      ∃ s, r = .Ok s ∧ SRep (suite.hashToScalar tag.val (msg.val.map (·.val)).flatten) s ⦄ := by
  dsimp only [FG]
  unfold high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.hash_to_scalar
  have hcl : high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.CONTEXT.length = 28 := by
    simp [Slice.length, context_val, contextString]
  step with sha512_spec sha high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.CONTEXT
    tag msg (by omega) as ⟨a, ha⟩
  step with ristretto255_scalar_from_uniform_bytes a as ⟨s, hs⟩
  refine ⟨s, rfl, ?_, Nat.mod_lt _ (by simp [n25519])⟩
  rw [hs, ha, context_val]
  rfl

theorem hash_challenge (sha : RunsSha512) (msg : Std.Array (Slice U8) 3#usize)
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34) :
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
  apply WP.spec_mono (hash_to_scalar sha
    (Array.to_slice (Std.Array.make 4#usize [99#u8, 104#u8, 97#u8, 108#u8])) (by simp [Slice.length])
    (Std.Array.make 4#usize [a, b, c, Array.to_slice (Std.Array.empty U8)]) (by simpa using hm))
  intro r hr
  obtain ⟨s, rfl, hs⟩ := hr
  refine ⟨s, rfl, ?_⟩
  simpa [suite, chalTag, Std.Array.make, Array.val_to_slice, Frost.empty_val] using hs

/-! ## The contract -/

theorem identifier_new (h : Runs) (b : Slice U8) :
    high.frost.Identifier.new { id := .Ristretto255Sha512 } b ⦃ r =>
      (∀ i, suite.deserializeScalar b.val = some i → i ≠ 0 →
        ∃ id, r = .Ok id ∧ Frost.IdRep suite .Ristretto255Sha512 i id) ∧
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

/-- `Ristretto255` meets `DecodeLawful` against its FROST suite, under none of
the hashing or multi-scalar multiplication hypotheses `lawful` takes. -/
noncomputable def decodeLawful (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    Frost.DecodeLawful FG suite .Ristretto255Sha512 where
  Rep X e := ERep X.val e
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
    apply WP.spec_mono (element_from_bytes h held b (by simpa using hb))
    intro o
    cases suite.deserialize b.val <;> exact id
  identifier_new := identifier_new h

/-- `Ristretto255` meets `VssLawful` against its FROST suite, under none of the
hashing hypotheses `lawful` takes. -/
noncomputable def vssLawful (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns) :
    Frost.VssLawful FG suite .Ristretto255Sha512 where
  toDecodeLawful := decodeLawful h held
  little_ok := by with_unfolding_all rfl
  order_prime := n25519_prime
  order_nsmul := order_nsmul
  generator_ne := gen_ne
  scRep_lt := fun _ _ (hs : SRep _ _) => hs.2
  is_zero := is_zero
  mul_add := mul_add h
  element_from_checked := element_from_checked h held
  element_to_bytes := element_to_bytes h held
  mul_base := fun n s hs _ => mul_base h held n s hs
  public_mul_sum := fun ii t it hit xs hy terms hF _ => public_mul_sum h held hmsm ii t it hit xs hy terms hF

/-- `Ristretto255` meets `Lawful` against FROST(ristretto255, SHA-512). -/
noncomputable def lawful (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) :
    Frost.Lawful FG suite .Ristretto255Sha512 where
  toVssLawful := vssLawful h sha.2.1 hmsm
  context := high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.CONTEXT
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
  public_mul_base_add := fun g P e p sg sp he _ hg hp => public_mul_base_add h sha.2.1 hmsm g P e p sg sp he hg hp

/-! ## The public API -/

open Frost (PkRep ComRep PackRep Sorted ShareRep NoncesRep SigShareRep VssRep VssOk SigOk AggPost IdRep)

/-- Appendix C's `trusted_dealer_keygen` with the polynomial's coefficients
`ns`, none zero, the group's signing key first, which `deal` draws from the
system source: the VSS commitment and the shares of identifiers 1 to
`max_signers`. -/
theorem deal_with (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (coeffs : Slice mid.edwards25519.Scalar) (ns : List Nat)
    (hF : List.Forall₂ SRep ns coeffs.val) (hne : ∀ n ∈ ns, n ≠ 0) (h2 : 2 ≤ ns.length)
    (h16 : ns.length < 2 ^ 16) (maxS : U16) :
    high.frost.deal_with FG coeffs maxS ⦃ r =>
      VssRep suite .Ristretto255Sha512 (suite.deal ns maxS.val).2 r.2 ∧
      List.Forall₂ (fun d sh => ShareRep suite .Ristretto255Sha512 d.1 d.2 ((suite.deal ns maxS.val).2.headD 0) ns.length sh)
        (suite.deal ns maxS.val).1 r.1.val ⦄ :=
  Frost.deal_with_spec (lawful h sha hmsm) coeffs ns hF hne h2 h16 maxS

/-- Section 5.1's `commit` by participant `i` with share `sk` and the
nonces' random bytes, which `SigningNonces::commit` draws from the system
source: `none` when a nonce is zero. -/
theorem commit_with (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns)
    (i sk : Nat) (P : suite.E) (t : Nat) (share : high.frost.SigningShare) (hs : ShareRep suite .Ristretto255Sha512 i sk P t share)
    (random : Std.Array (Std.Array U8 32#usize) 2#usize) :
    high.frost.SigningNonces.commit_with FG share random ⦃ r =>
      (suite.nonceGenerate random.val[0]!.val sk = 0 ∨ suite.nonceGenerate random.val[1]!.val sk = 0 →
        r = .Ok none) ∧
      (suite.nonceGenerate random.val[0]!.val sk ≠ 0 → suite.nonceGenerate random.val[1]!.val sk ≠ 0 →
        ∃ n, r = .Ok (some n) ∧ NoncesRep suite .Ristretto255Sha512 i sk P (suite.nonceGenerate random.val[0]!.val sk)
          (suite.nonceGenerate random.val[1]!.val sk) n) ⦄ :=
  Frost.commit_with_spec (lawful h sha hmsm) i sk P t share hs random

/-- `SigningPackage::new`: the package of section 5.2's signers for the
group key `P`, sorting their commitments `l` by identifier, the order of
section 4.3's commitment list. -/
theorem package_new (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns)
    (P : suite.E) (pk : high.frost.PublicKey) (hpk : PkRep suite .Ristretto255Sha512 P pk)
    (l : List (Nat × suite.E × suite.E)) (cs : Slice high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep suite .Ristretto255Sha512) l cs.val) (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.SigningPackage.new pk cs msg ⦃ r =>
      (l.length = 0 ∨ 65535 < l.length → r = .Err .WrongLength) ∧
      (0 < l.length → l.length ≤ 65535 → ¬(l.map (·.1)).Nodup →
        r = .Err (.KeyRejected .DuplicateIdentifier)) ∧
      (0 < l.length → l.length ≤ 65535 → (l.map (·.1)).Nodup →
        Sorted suite (l.mergeSort fun a b => decide (a.1 ≤ b.1)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val = 0 →
          r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
        (suite.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val ≠ 0 →
          ∃ p, r = .Ok p ∧ PackRep suite .Ristretto255Sha512 P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val p)) ⦄ := by
  apply Frost.new_spec h (lawful h sha hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningNonces::sign`: section 5.2's `sign` with participant `i`'s
share `sk` and the nonces `d` and `e` it committed to, if the package has at
least the threshold `t` of signers. -/
theorem sign (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (held : low.entry.Entry.assert_held = ok ())
    (i sk : Nat) (P : suite.E) (t d e : Nat) (n : high.frost.SigningNonces) (hn : NoncesRep suite .Ristretto255Sha512 i sk P d e n)
    (share : high.frost.SigningShare) (hs : ShareRep suite .Ristretto255Sha512 i sk P t share)
    (l : List (Nat × suite.E × suite.E)) (msg : List U8) (p : high.frost.SigningPackage)
    (hp : PackRep suite .Ristretto255Sha512 P l msg p) (hsort : Sorted suite l) :
    high.frost.SigningNonces.sign n share p ⦃ r =>
      (l.length < t → r = .Err .WrongLength) ∧
      (t ≤ l.length →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (i ∈ l.map (·.1) → (i, d • suite.generator, e • suite.generator) ∉ l →
          r = .Err (.KeyRejected .MismatchedCommitments)) ∧
        ((i, d • suite.generator, e • suite.generator) ∈ l →
          ∃ z s, suite.sign i sk P d e msg l = some z ∧ r = .Ok s ∧ SigShareRep suite .Ristretto255Sha512 i z s)) ⦄ := by
  apply Frost.sign_spec h held (lawful h sha hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::verify_share`: section 5.4's `verify_signature_share`
of participant `i`'s share `z`, whose public key share the VSS commitment
`Cs` of the package's group key gives. -/
theorem verify_share (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .Ristretto255Sha512 P l msg p) (hsort : Sorted suite l)
    (i z : Nat) (share : high.frost.SignatureShare) (hs : SigShareRep suite .Ristretto255Sha512 i z share)
    (Cs : List suite.E) (v : high.frost.VssCommitment) (hv : VssRep suite .Ristretto255Sha512 Cs v) :
    high.frost.SigningPackage.verify_share p share v ⦃ r =>
      (Cs.headD 0 ≠ P → r = .Err (.KeyRejected .MismatchedPublicKey)) ∧
      (Cs.headD 0 = P →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (∀ c ∈ l, c.1 = i →
          (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg → r = .Ok ()) ∧
          (¬ (suite.publicShare Cs i ≠ 0 ∧ c.2.1 + ((suite.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              suite.verifyShare i (suite.publicShare Cs i) c.2.1 c.2.2 z P l msg) → r = .Err .BadSignature))) ⦄ := by
  apply Frost.verify_share_spec h (lawful h sha hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningPackage::aggregate`: section 5.3's `aggregate` of the shares
`zs`, `(identifier, z)` pairs, if they name the package's signers. -/
theorem aggregate (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (P : suite.E) (l : List (Nat × suite.E × suite.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep suite .Ristretto255Sha512 P l msg p) (hsort : Sorted suite l)
    (zs : List (Nat × Nat)) (shares : Slice high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep suite .Ristretto255Sha512 iz.1 iz.2 s) zs shares.val) :
    high.frost.SigningPackage.aggregate p shares ⦃ r =>
      (zs.length ≠ l.length → r = .Err .WrongLength) ∧ (zs.length = l.length → AggPost suite P l msg zs r) ⦄ := by
  apply Frost.aggregate_spec h (lawful h sha hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `PublicKey::verify` on a prime-order suite: Appendix B's
`prime_order_verify` of the signature's encoding. -/
theorem verify (h : Runs) (sha : RunsSha512) (hmsm : Msm.MsmRuns) (P : suite.E)
    (pk : high.frost.PublicKey) (hpk : PkRep suite .Ristretto255Sha512 P pk) (msg sig : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.PublicKey.verify pk msg sig ⦃ r =>
      (SigOk suite msg.val sig.val P → r = .Ok ()) ∧ (¬ SigOk suite msg.val sig.val P → r = .Err .BadSignature) ⦄ := by
  apply Frost.verify_spec h (lawful h sha hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `PublicKey::new`: section 6's `DeserializeElement` of the bytes. -/
theorem public_key_new (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) :
    high.frost.PublicKey.new { id := .Ristretto255Sha512 } bytes ⦃ r =>
      (∀ P, suite.deserialize bytes.val = some P → ∃ pk, r = .Ok pk ∧ PkRep suite .Ristretto255Sha512 P pk) ∧
      (suite.deserialize bytes.val = none → ∃ e, r = .Err e) ⦄ := by
  apply Frost.public_key_new_spec h (decodeLawful h held) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `VssCommitment::new`: the VSS commitment the bytes encode, as Appendix
C.2's `vss_verify` takes it. -/
theorem vss_new (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) :
    high.frost.VssCommitment.new { id := .Ristretto255Sha512 } bytes ⦃ r =>
      (VssOk suite bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep suite .Ristretto255Sha512 Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk suite bytes.val → ∃ e, r = .Err e) ⦄ := by
  apply Frost.vss_new_spec h (decodeLawful h held) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `SigningShare::from_scalar`: participant `i`'s signing share, if the
scalar passes Appendix C.2's `vss_verify` against the VSS commitment. -/
theorem from_scalar (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns)
    (Cs : List suite.E) (v : high.frost.VssCommitment)
    (hv : VssRep suite .Ristretto255Sha512 Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep suite .Ristretto255Sha512 i id) (scalar : Slice U8) :
    high.frost.SigningShare.from_scalar id scalar v ⦃ r =>
      (∀ sk, suite.deserializeScalar scalar.val = some sk → sk ≠ 0 → suite.vssVerify i sk Cs →
        ∃ share, r = .Ok share ∧ ShareRep suite .Ristretto255Sha512 i sk (Cs.headD 0) Cs.length share) ∧
      ((¬ ∃ sk, suite.deserializeScalar scalar.val = some sk ∧ sk ≠ 0 ∧ suite.vssVerify i sk Cs) → ∃ e, r = .Err e) ⦄ := by
  apply Frost.from_scalar_spec h (vssLawful h held hmsm) <;> first | rfl | decide | assumption | exact fun _ => rfl

/-- `Commitments::new`: participant `c.1`'s commitments `c`, if the bytes
encode them, in the form `package_new` takes. -/
theorem commitments_new (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) :
    high.frost.Commitments.new { id := .Ristretto255Sha512 } bytes ⦃ r =>
      (∀ c, bytes.val = Frost.comBytes suite c → 0 < c.1 → c.1 < suite.order → c.2.1 ≠ 0 → c.2.2 ≠ 0 →
        ∃ x, r = .Ok x ∧ ComRep suite .Ristretto255Sha512 c x) ∧
      (¬ Frost.ComOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.commitments_new_spec h (decodeLawful h held) bytes rfl

/-- `SignatureShare::new`: participant `i`'s share `z`, if the bytes encode
it, in the form `verify_share` and `aggregate` take. -/
theorem share_new (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) :
    high.frost.SignatureShare.new { id := .Ristretto255Sha512 } bytes ⦃ r =>
      (∀ i z, bytes.val = suite.serializeScalar i ++ suite.serializeScalar z → 0 < i → i < suite.order →
        z < suite.order → ∃ s, r = .Ok s ∧ SigShareRep suite .Ristretto255Sha512 i z s) ∧
      (¬ Frost.SigShareOk suite bytes.val → ∃ e, r = .Err e) ⦄ :=
  Frost.share_new_spec h (decodeLawful h held) bytes (Frost.scalar_from_bytes_isSome (decodeLawful h held))

end rind.x86_64.FrostRistretto
