module
public import Rind.X86_64.OprfGroup
public import Rind.X86_64.RistrettoHash
public import Rind.X86_64.VrfEdwards
public import Rind.OprfSuites
public import Proofs.Curve25519.Ristretto.Even
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.oprf rind.spec.xmd curve25519 curve25519.Ristretto
  TwistedEdwardsModel

/-!
# RFC 9497's ristretto255-SHA512 on x86_64

`high::oprf`'s `Ristretto255` group meets `Rind.X86_64.OprfGroup`'s `Lawful`
contract against `Rind.OprfSuites`' `ristretto255`, so the generic protocol
theorems hold of it. An element holds a point of its class in `Msm.Rep`'s
extended coordinates, and a scalar its number below the order.

`admin/prove` writes the aarch64 copy by renaming the target and dropping the
AVX2 and multi-scalar multiplication hypotheses, as for `VrfEdwards`.
-/

namespace rind.x86_64.OprfRistretto

open Msm (Rep)

/-- A dalek point as a point of `edwards25519_group`. -/
def toG (P : curve25519.edwards.Point) : EdG := ⟨ofDalek P, edOnCurve_ofDalek P⟩

theorem toG_add (P Q : curve25519.edwards.Point) : toG (P + Q) = toG P * toG Q := Subtype.ext (ofDalek_add P Q)

theorem toG_nsmul (n : Nat) (P : curve25519.edwards.Point) : toG (n • P) = toG P ^ n :=
  Subtype.ext (by rw [EdG.pow_val]; exact ofDalek_nsmul n P)

theorem toG_zero : toG 0 = 1 := by simpa using toG_nsmul 0 basepoint

theorem toG_basepoint : toG basepoint = Msm.gB := Subtype.ext ofDalek_basepoint

/-- An element holds a point of `P`'s class, which is even. -/
def ERep (P : curve25519.edwards.Point) (e : mid.ristretto255.Element) : Prop :=
  Even P ∧ ∃ Q, curve25519.edwards.Rel P Q ∧ Rep (toG Q) e.val

/-- A scalar holds its number, below the order. -/
def SRep (n : Nat) (s : mid.edwards25519.Scalar) : Prop := wordsNat s.val = n ∧ n < n25519

abbrev G := high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement

theorem even_nsmul {P : curve25519.edwards.Point} (h : Even P) (n : Nat) : Even (n • P) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨n • r, nsmul_add r r n⟩

theorem even_add {P Q : curve25519.edwards.Point} (hP : Even P) (hQ : Even Q) : Even (P + Q) := by
  obtain ⟨r, rfl⟩ := hP
  obtain ⟨s, rfl⟩ := hQ
  exact ⟨r + s, by abel⟩

/-! ## Bytes -/

theorem leNat_lt (l : List U8) : leNat l < 256 ^ l.length := by
  have := Edwards25519.leNat_leBytesOf l.length (leNat l)
  rw [leBytesOf_leNat] at this
  rw [this]
  exact Nat.mod_lt _ (by positivity)

theorem leBytesOf_inj {a b : Nat} (ha : a < 256 ^ 32) (hb : b < 256 ^ 32) (h : leBytesOf 32 a = leBytesOf 32 b) :
    a = b := by
  have := congrArg leNat h
  rwa [Edwards25519.leNat_leBytesOf, Edwards25519.leNat_leBytesOf, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem leBytesOf_of_leNat {l : List U8} {n : Nat} (hl : l.length = 32) (h : leNat l = n) : leBytesOf 32 n = l := by
  rw [← h, ← hl, leBytesOf_leNat]

theorem n25519_lt : n25519 < 256 ^ 32 := by simp [n25519]

theorem zeros_iff (l : List U8) (hl : l.length = 32) :
    l = (Std.Array.repeat 32#usize 0#u8).val ↔ leNat l = 0 := by
  constructor
  · rintro rfl
    simp [leNat, Std.Array.repeat, Nat.ofDigits]
  · intro h
    rw [← leBytesOf_of_leNat hl h]
    decide

theorem array_u8_eq_spec {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a.to_slice b.to_slice
    (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

/-! ## Scalars -/

theorem order_val : wordsNat mid.edwards25519.Scalar.ORDER.val = n25519 := by
  have : mid.edwards25519.Scalar.ORDER = mid.ed25519.ORDER := by
    unfold mid.edwards25519.Scalar.ORDER mid.ed25519.ORDER; rfl
  rw [this, wordsNat_ORDER]

theorem zeros_val : wordsNat (Std.Array.repeat 4#usize 0#u64).val = 0 := by
  simp [wordsNat, Std.Array.repeat, Nat.ofDigits]

theorem is_zero (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    G.is_zero s ⦃ b => b = decide (n = 0) ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.is_zero
    mid.edwards25519.Scalar.is_zero
  simp only [lift, bind_ok]
  apply WP.spec_mono (bignum_eq_spec _ _)
  intro b hb
  rw [hb, Array.val_to_slice, Array.val_to_slice, zeros_val, hs.1]

theorem neg (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) :
    G.neg s ⦃ t => SRep ((n25519 - n) % n25519) t ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.neg
    mid.edwards25519.Scalar.neg
  simp only [Array.to_slice_mut, lift, bind_ok]
  have h2 := hs.2
  step with bignum_modsub_spec (Std.Array.repeat 4#usize 0#u64).to_slice (Std.Array.repeat 4#usize 0#u64).to_slice
    s.to_slice mid.edwards25519.Scalar.ORDER.to_slice (by simp) (by simp) (by simp)
    (by simp only [Array.val_to_slice, zeros_val, order_val]; simp [n25519])
    (by simp only [Array.val_to_slice, order_val, hs.1]; exact h2) as ⟨r, hl, hr⟩
  simp only [Array.val_to_slice, zeros_val, order_val, hs.1] at hr
  refine ⟨?_, Nat.mod_lt _ (by simp [n25519])⟩
  have hv : (Std.Array.from_slice (Std.Array.repeat 4#usize 0#u64) r).val = r.val := by
    simp [Std.Array.from_slice, hl]
  rw [hv]
  have key : ((0 : Int) - n) % (n25519 : Int) = (((n25519 - n) % n25519 : Nat) : Int) := by
    rw [Int.natCast_mod, Nat.cast_sub h2.le, show ((n25519 : Int) - n) = (0 - n) + n25519 by ring,
      Int.add_emod_right]
  rw [Nat.cast_zero, key] at hr
  exact_mod_cast hr

theorem mul_add (a b c : Nat) (sa sb sc : mid.edwards25519.Scalar) (ha : SRep a sa) (hb : SRep b sb)
    (hc : SRep c sc) (h : Runs) :
    G.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % n25519) t ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.mul_add
  apply WP.spec_mono (Edwards25519.scalar_mul_add_spec h sa sb sc)
  intro t ht
  rw [ha.1, hb.1, hc.1] at ht
  exact ⟨ht, Nat.mod_lt _ (by simp [n25519])⟩

theorem invert (n : Nat) (s : mid.edwards25519.Scalar) (hs : SRep n s) (hn : n ≠ 0) :
    G.invert s ⦃ t => SRep (ristretto255.inverse n) t ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.invert
    mid.edwards25519.Scalar.invert
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with bignum_eq_spec as ⟨b, hb⟩
  simp only [Array.val_to_slice, zeros_val, hs.1, hn, decide_false] at hb
  subst hb
  simp only [low.ct.into_public, bind_ok, Bool.false_eq_true, ↓reduceIte]
  step with bignum_modinv_spec (Std.Array.repeat 4#usize 0#u64).to_slice s.to_slice
    mid.edwards25519.Scalar.ORDER.to_slice (Std.Array.repeat 12#usize 0#u64).to_slice
    (by simp) (by simp) (by simp) (by simp) as ⟨r, hl, hr⟩
  simp only [Array.val_to_slice, order_val, hs.1] at hr
  have hco : Nat.Coprime n n25519 :=
    Nat.Coprime.symm ((n25519_prime.coprime_iff_not_dvd).mpr fun hd => hn (Nat.eq_zero_of_dvd_of_lt hd hs.2))
  obtain ⟨hlt, hmod⟩ := hr hco (by simp [n25519]) (by simp [n25519])
  obtain ⟨r1, r2⟩ := r
  simp only at hl hlt hmod
  simp only [uncurry_apply_pair, bind_ok, core.option.Option.expect, Result.ofOption, WP.spec_ok]
  have hv : (Std.Array.from_slice (Std.Array.repeat 4#usize 0#u64) r1).val = r1.val := by
    simp [Std.Array.from_slice, hl]
  refine ⟨?_, ?_⟩
  · rw [hv]
    show wordsNat r1.val = ((n : ZMod n25519)⁻¹).val
    have hz : (n : ZMod n25519) * (wordsNat r1.val : ZMod n25519) = 1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod, Nat.cast_one]
    have hinv : (n : ZMod n25519)⁻¹ = (wordsNat r1.val : ZMod n25519) := by
      calc (n : ZMod n25519)⁻¹ = (n : ZMod n25519)⁻¹ * ((n : ZMod n25519) * (wordsNat r1.val : ZMod n25519)) := by
            rw [hz, mul_one]
        _ = ((n : ZMod n25519) * (n : ZMod n25519)⁻¹) * (wordsNat r1.val : ZMod n25519) := by ring
        _ = _ := by rw [ZMod.coe_mul_inv_eq_one n hco, one_mul]
    rw [hinv, ZMod.val_natCast_of_lt hlt]
  · show ((n : ZMod n25519)⁻¹).val < n25519
    exact ZMod.val_lt _

theorem scalar_from_bytes (b : Slice U8) :
    G.scalar_from_bytes b ⦃ o =>
      match ristretto255.deserializeScalar b.val with
      | some n => ∃ s, o = some s ∧ SRep n s
      | none => o = none ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.scalar_from_bytes
  step with try_from_shared_spec 32#usize b as ⟨r, hr⟩
  by_cases hl : b.length = 32
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨a, rfl, ha⟩ := hr
    simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    apply WP.spec_mono (vrf_edwards_response a)
    intro o ho
    have hbl : b.val.length = 32 := hl
    rw [ha] at ho
    by_cases hlt : leNat b.val < n25519
    · simp only [hlt, ↓reduceIte] at ho
      obtain ⟨s, rfl, hs⟩ := ho
      simp only [ristretto255, hbl, hlt, and_self, ↓reduceIte]
      exact ⟨s, rfl, hs, hlt⟩
    · simp only [hlt, ↓reduceIte] at ho
      simp [ristretto255, hlt, ho]
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨e, rfl⟩ := hr
    have hbl : ¬b.val.length = 32 := hl
    simp [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, ristretto255, hbl]

theorem scalar_to_bytes (n : Nat) (s : mid.edwards25519.Scalar) (out : Slice U8) (hs : SRep n s)
    (hl : out.length = 32) :
    G.scalar_to_bytes s out ⦃ o => o.val = ristretto255.serializeScalar n ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.scalar_to_bytes
  step with Edwards25519.scalar_to_bytes_spec s as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ out a.to_slice (by simp [hl]) as ⟨o, ho⟩
  rw [ho, Array.val_to_slice]
  show a.val = leBytesOf 32 n
  rw [leBytesOf_of_leNat (by simp) (ha.trans hs.1)]

/-! ## Elements -/

/-- The only encoding of the identity's class is zero. -/
theorem decode_identity {s : Nat} {P : curve25519.edwards.Point} (h : decodeRepNat s = some P) :
    curve25519.edwards.Rel P 0 ↔ s = 0 := by
  constructor
  · intro hr
    rw [← encodeRepNat_decodeRepNat h, encodeRepNat_rel (even_decodeRepNat h) hr, encodeRepNat_zero]
  · rintro rfl
    rw [decodeRepNat_zero, Option.some.injEq] at h
    subst h
    exact rel_refl _

/-- An even point is in the identity's class exactly when it encodes to zero. -/
theorem encode_identity {P : curve25519.edwards.Point} (hP : Even P) :
    curve25519.edwards.Rel P 0 ↔ encodeRepNat P = 0 := by
  rw [← encodeRepNat_zero, encodeRepNat_eq_iff hP ⟨0, (add_zero 0).symm⟩]

/-- A point decoded at scale one holds itself. -/
theorem decoded_rep (P : curve25519.edwards.Point) :
    Rep (toG P) (Fe25519.pack (Fe25519.repr P.x) (Fe25519.repr P.y) (Fe25519.repr 1)
      (Fe25519.repr (P.x * P.y))).val :=
  Edwards25519.affine_rep P (toG P) rfl

/-- `Element::to_bytes`: RFC 9496's encoding of the class. -/
theorem to_bytes_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (P : curve25519.edwards.Point)
    (e : mid.ristretto255.Element) (he : ERep P e) :
    mid.ristretto255.Element.to_bytes e ⦃ b => b.val = ristretto255.serialize P ⦄ := by
  obtain ⟨hP, Q, hPQ, hQ⟩ := he
  obtain ⟨z, hz, rfl⟩ := pack_of_exProjective Q e hQ
  apply WP.spec_mono (ristretto255_to_bytes h held Q (even_of_rel hP hPQ) z hz)
  intro b hb
  show b.val = leBytesOf 32 (encodeRepNat P)
  rw [encodeRepNat_rel hP hPQ, leBytesOf_of_leNat (by simp) hb]

theorem serialize_eq_zeros (P : curve25519.edwards.Point) (hP : Even P) :
    ristretto255.serialize P = (Std.Array.repeat 32#usize 0#u8).val ↔ curve25519.edwards.Rel P 0 := by
  show leBytesOf 32 (encodeRepNat P) = _ ↔ _
  rw [zeros_iff _ (length_leBytesOf 32 _), Edwards25519.leNat_leBytesOf,
    Nat.mod_eq_of_lt (encodeRepNat_lt_two_pow_256 P), encode_identity hP]

open Classical in
theorem element_from_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (b : Slice U8)
    (hb : b.length = 32) :
    G.element_from_bytes b ⦃ o =>
      match ristretto255.deserialize b.val with
      | some P => ∃ e, o = some e ∧ ERep P e
      | none => o = none ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.element_from_bytes
  step with try_from_shared_ok 32#usize b hb as ⟨r, a, hr, ha⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  step with array_u8_eq_spec as ⟨z, hz⟩
  have hbl : b.val.length = 32 := hb
  have hzv : z = true ↔ leNat b.val = 0 := by rw [hz, ha]; exact zeros_iff _ hbl
  show _ ⦃ o => match (if b.val.length = 32 then (decodeRepNat (leNat b.val)).filter
    (fun P => decide ¬curve25519.edwards.Rel P 0) else none) with
      | some P => ∃ e, o = some e ∧ ERep P e
      | none => o = none ⦄
  simp only [hbl, ↓reduceIte]
  by_cases h0 : leNat b.val = 0
  · simp only [hzv.mpr h0, ↓reduceIte, WP.spec_ok, h0, decodeRepNat_zero, Option.filter_some]
    simp [rel_refl]
  · have hzf : z = false := by cases z; rfl; exact absurd (hzv.mp rfl) h0
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    rw [ristretto255_from_bytes h held a, ha]
    simp only [WP.spec_ok]
    cases hd : decodeRepNat (leNat b.val) with
    | none => simp
    | some P =>
      have hn : ¬curve25519.edwards.Rel P 0 := fun hr => h0 ((decode_identity hd).mp hr)
      simp only [Option.map_some, Option.filter_some, hn, decide_true, ↓reduceIte]
      exact ⟨_, rfl, even_decodeRepNat hd, P, rel_refl P, decoded_rep P⟩

theorem element_to_bytes (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (P : curve25519.edwards.Point)
    (e : mid.ristretto255.Element) (out : Slice U8) (he : ERep P e) (hl : out.length = 32) :
    G.element_to_bytes e out ⦃ o => o.val = ristretto255.serialize P ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.element_to_bytes
  step with to_bytes_spec h held P e he as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ out a.to_slice (by simp [hl]) as ⟨o, ho⟩
  rw [ho, Array.val_to_slice, ha]

/-- `not_identity`: the element unless its class is the identity's. -/
theorem not_identity_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (P : curve25519.edwards.Point)
    (e : mid.ristretto255.Element) (he : ERep P e) :
    high.oprf.not_identity e ⦃ o =>
      (curve25519.edwards.Rel P 0 → o = none) ∧ (¬curve25519.edwards.Rel P 0 → o = some e) ⦄ := by
  unfold high.oprf.not_identity
  step with to_bytes_spec h held P e he as ⟨a, ha⟩
  step with Edwards25519.array_u8_ne_spec as ⟨b, hb⟩
  rw [ha, Ne, serialize_eq_zeros P he.1] at hb
  by_cases hr : curve25519.edwards.Rel P 0
  · have : b = false := by cases b; rfl; exact absurd hr (hb.mp rfl)
    simp [this, core.bool.Bool.then_some, hr]
  · have : b = true := hb.mpr hr
    simp [this, core.bool.Bool.then_some, hr]

theorem public_representative (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (P : curve25519.edwards.Point)
    (e : mid.ristretto255.Element) (enc : Slice U8) (he : ERep P e) (henc : enc.val = ristretto255.serialize P)
    (hn : ¬curve25519.edwards.Rel P 0) :
    G.public_representative e enc ⦃ r => ∃ e', r = .Ok e' ∧ ERep P e' ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.public_representative
  have hl : enc.length = 32 := by
    show enc.val.length = 32
    rw [henc]; exact length_leBytesOf 32 _
  step with try_from_shared_ok 32#usize enc hl as ⟨r, a, hr, ha⟩
  subst hr
  simp only
  step with array_u8_eq_spec as ⟨z, hz⟩
  have hzf : z = false := by
    cases z; rfl
    exact absurd ((serialize_eq_zeros P he.1).mp (henc ▸ ha ▸ hz.mp rfl)) hn
  simp only [hzf, Bool.false_eq_true, ↓reduceIte]
  rw [ristretto255_from_bytes h held a, ha, henc]
  obtain ⟨Q, hQ, hPQ⟩ := decodeRepNat_encodeRepNat he.1
  have hle : leNat (ristretto255.serialize P) = encodeRepNat P := by
    show leNat (leBytesOf 32 (encodeRepNat P)) = _
    rw [Edwards25519.leNat_leBytesOf, Nat.mod_eq_of_lt (encodeRepNat_lt_two_pow_256 P)]
  simp only [hle, hQ, Option.map_some, bind_ok, WP.spec_ok]
  exact ⟨_, rfl, he.1, Q, hPQ, decoded_rep Q⟩

theorem mul (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmul : Edwards25519.MulAvx2)
    (P : curve25519.edwards.Point) (e : mid.ristretto255.Element) (n : Nat) (s : mid.edwards25519.Scalar)
    (he : ERep P e) (hs : SRep n s) :
    G.mul e s ⦃ e' => ERep (n • P) e' ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.mul
    mid.ristretto255.Element.mul
  simp only [held, bind_ok]
  obtain ⟨hP, Q, hPQ, hQ⟩ := he
  step with Edwards25519.mul_spec h hmul e s (toG Q) hQ (hs.1 ▸ hs.2) as ⟨r, hr⟩
  rw [hs.1, ← toG_nsmul] at hr
  exact ⟨even_nsmul hP n, n • Q, rel_nsmul n hPQ, hr⟩

theorem mul_base (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (n : Nat) (s : mid.edwards25519.Scalar)
    (hs : SRep n s) :
    G.mul_base s ⦃ e => ERep (n • basepoint) e ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.mul_base
  apply WP.spec_mono (ristretto255_mul_base h held s)
  intro q hq
  rw [hq, hs.1]
  exact ⟨even_nsmul even_basepoint n, n • basepoint, rel_refl _, decoded_rep _⟩

theorem public_mul_base_add (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns)
    (g : Nat) (P : curve25519.edwards.Point) (e : mid.ristretto255.Element) (p : Nat)
    (sg sp : mid.edwards25519.Scalar) (he : ERep P e) (hg : SRep g sg) (hp : SRep p sp) :
    G.public_mul_base_add sg e sp ⦃ o =>
      (curve25519.edwards.Rel (g • basepoint + p • P) 0 → o = none) ∧
      (¬curve25519.edwards.Rel (g • basepoint + p • P) 0 →
        ∃ e', o = some e' ∧ ERep (g • basepoint + p • P) e') ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.public_mul_base_add
    mid.ristretto255.Element.public_mul_base_add
  obtain ⟨hP, Q, hPQ, hQ⟩ := he
  step with Edwards25519.public_mul_base_add_spec h hmsm e (toG Q) hQ sg sp
    -- BEGIN mux
    (by rw [hp.1]; exact lt_trans hp.2 (by decide))
    -- END mux
    as ⟨r, hr⟩
  rw [hg.1, hp.1, ← toG_basepoint, ← toG_nsmul, ← toG_nsmul, ← toG_add] at hr
  have he' : ERep (g • basepoint + p • P) r :=
    ⟨even_add (even_nsmul even_basepoint g) (even_nsmul hP p), _,
      rel_add (rel_refl _) (rel_nsmul p hPQ), hr⟩
  apply WP.spec_mono (not_identity_spec h held _ r he')
  rintro o ⟨h1, h2⟩
  exact ⟨h1, fun hn => ⟨r, h2 hn, he'⟩⟩

/-! ## Sums -/

theorem foldl_sum (terms : List (curve25519.edwards.Point × Nat)) (a : curve25519.edwards.Point) :
    terms.foldl (fun M pn => pn.2 • pn.1 + M) a = a + (terms.map fun pn => pn.2 • pn.1).sum := by
  induction terms generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; abel

/-- The points the terms' elements hold, whose sum is in the class of the
terms' sum. -/
theorem sum_reps (terms : List (curve25519.edwards.Point × Nat)) (xs : List Ed25519Sum.Term)
    (hF : List.Forall₂ (fun (pn : curve25519.edwards.Point × Nat) (es : Ed25519Sum.Term) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) :
    ∃ Qs : List curve25519.edwards.Point, Qs.length = xs.length ∧
      (∀ n < xs.length, Rep (Qs.map toG)[n]! (xs[n]!).1.val) ∧
      Even (terms.map fun pn => pn.2 • pn.1).sum ∧
      curve25519.edwards.Rel (terms.map fun pn => pn.2 • pn.1).sum
        (List.zipWith (fun Q (es : Ed25519Sum.Term) => wordsNat es.2.val • Q) Qs xs).sum ∧
      Msm.inputs (Qs.map toG) xs =
        toG (List.zipWith (fun Q (es : Ed25519Sum.Term) => wordsNat es.2.val • Q) Qs xs).sum := by
  induction hF with
  | nil =>
    exact ⟨[], rfl, fun n hn => absurd hn (by simp), ⟨0, by simp⟩, by simpa using rel_refl _,
      by simp [Msm.inputs, toG_zero]⟩
  | cons hr _ ih =>
    rename_i pn es terms xs
    obtain ⟨Qs, hl, hreps, hev, hrel, hin⟩ := ih
    obtain ⟨⟨hP, Q, hPQ, hQ⟩, hs1, hs2⟩ := hr
    refine ⟨Q :: Qs, by simp [hl], ?_, ?_, ?_, ?_⟩
    · intro n hn
      cases n with
      | zero => simpa using hQ
      | succ n => simpa using hreps n (by simpa using hn)
    · simp only [List.map_cons, List.sum_cons]
      exact even_add (even_nsmul hP _) hev
    · simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons, hs1]
      exact rel_add (rel_nsmul _ hPQ) hrel
    · simp only [Msm.inputs, List.map_cons, List.zipWith_cons_cons, List.prod_cons, List.sum_cons] at hin ⊢
      rw [toG_add, toG_nsmul, ← hin]

-- BEGIN mux
/-- Each term's scalar is below `2^255`. -/
theorem scalars_lt {α : Type} (P : α × Nat → Ed25519Sum.Term → Prop) (terms : List (α × Nat))
    (xs : List Ed25519Sum.Term) (hF : List.Forall₂ (fun pn es => P pn es ∧ SRep pn.2 es.2) terms xs) :
    ∀ n < xs.length, wordsNat (xs[n]!).2.val < 2 ^ 255 := by
  induction hF with
  | nil => intro n hn; exact absurd hn (by simp)
  | cons hr _ ih =>
    intro n hn
    cases n with
    | zero =>
      rw [List.getElem!_cons_zero, hr.2.1]
      exact lt_trans hr.2.2 (by decide)
    | succ n =>
      rw [List.getElem!_cons_succ]
      exact ih n (by simpa using hn)
-- END mux

theorem public_mul_sum (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hmsm : Msm.MsmRuns)
    {T I : Type} (ii : core.iter.traits.collect.IntoIterator T (mid.ristretto255.Element × mid.edwards25519.Scalar) I)
    (t : T) (it : I) (hit : ii.into_iter t = ok it) (xs : List (mid.ristretto255.Element × mid.edwards25519.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (curve25519.edwards.Point × Nat))
    (hF : List.Forall₂ (fun (pn : curve25519.edwards.Point × Nat) (es : mid.ristretto255.Element × mid.edwards25519.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) :
    G.public_mul_sum ii t ⦃ o =>
      (curve25519.edwards.Rel (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) 0 → o = none) ∧
      (¬curve25519.edwards.Rel (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) 0 →
        ∃ e, o = some e ∧ ERep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄ := by
  dsimp only [G]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.public_mul_sum
  obtain ⟨Qs, hl, hreps, hev, hrel, hin⟩ := sum_reps terms xs hF
  step with Ed25519Sum.ristretto_mul_sum_spec h hmsm ii t it hit xs hy (Qs.map toG) (by simp [hl]) hreps
    -- BEGIN mux
    (scalars_lt (fun pn es => ERep pn.1 es.1) terms xs hF)
    -- END mux
    as ⟨r, hr⟩
  rw [hin] at hr
  rw [foldl_sum, zero_add]
  have he' : ERep (terms.map fun pn => pn.2 • pn.1).sum r := ⟨hev, _, hrel, hr⟩
  apply WP.spec_mono (not_identity_spec h held _ r he')
  rintro o ⟨h1, h2⟩
  exact ⟨h1, fun hn => ⟨r, h2 hn, he'⟩⟩

/-! ## Hashing -/

/-- `expand_message_xmd` to 64 bytes under a DST that is not empty. -/
theorem xmd_some (msg dst : List U8) (hd0 : dst ≠ []) :
    ∃ b, expand sha512Bytes 128 64 (bv msg) (bv dst) 64 = some b ∧ xmdSha512 msg dst = ofBv b := by
  have hv : valid 64 64 (bv dst).length := ⟨by norm_num, by simp [bv, hd0], by decide⟩
  cases e : expand sha512Bytes 128 64 (bv msg) (bv dst) 64 with
  | none => simp [expand, hv] at e
  | some b =>
    refine ⟨b, rfl, ?_⟩
    show ((expand sha512Bytes 128 64 (bv msg) (bv dst) 64).getD []).map _ = _
    rw [e]
    rfl

theorem hash_bounds (msg dst : List Byte) (hm : msg.length ≤ 2 ^ 20) (hd : dst.length ≤ 48) :
    rind.xmd.HashBounds (xmdTraitOps mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize)
      (2 ^ 64 - 1) msg dst := by
  refine ⟨fun h => absurd h (by omega), ?_⟩
  simp only [xmdTraitOps]
  split <;> simp <;> omega

theorem hash_to_group (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (h64 : System.Platform.numBits = 64)
    (sha : RunsSha512) (msg dst : Slice U8) (hm : msg.length ≤ 65535) (hd0 : 0 < dst.length) (hd : dst.length ≤ 48) :
    G.hash_to_group msg dst ⦃ r =>
      (curve25519.edwards.Rel (ristretto255.hashToGroup msg.val dst.val) 0 → r = .Err (.KeyRejected .SmallOrder)) ∧
      (¬curve25519.edwards.Rel (ristretto255.hashToGroup msg.val dst.val) 0 →
        ∃ e, r = .Ok e ∧ ERep (ristretto255.hashToGroup msg.val dst.val) e) ⦄ := by
  dsimp only [G]
  have hne : dst.val ≠ [] := fun he => by simp [Slice.length, he] at hd0
  obtain ⟨b, hb, hx⟩ := xmd_some msg.val dst.val hne
  apply WP.spec_mono (ristretto255_hash_to_group h held h64 sha msg dst
    (fun _ => hash_bounds _ _ (by simp [bv, Slice.length] at hm ⊢; omega) (by simp [bv, Slice.length] at hd ⊢; omega)))
  intro r hr
  rw [hb] at hr
  show (curve25519.edwards.Rel (fromUniformRepNat (leNat (xmdSha512 msg.val dst.val))) 0 → _) ∧
    (¬curve25519.edwards.Rel (fromUniformRepNat (leNat (xmdSha512 msg.val dst.val))) 0 →
      ∃ e, r = .Ok e ∧ ERep (fromUniformRepNat (leNat (xmdSha512 msg.val dst.val))) e)
  rw [hx]
  obtain ⟨h1, h2⟩ := hr
  refine ⟨h1, fun hn => ?_⟩
  obtain ⟨q, rfl, hq⟩ := h2 hn
  exact ⟨q, rfl, even_fromUniformRepNat _, _, rel_refl _, hq⟩

theorem hash_to_scalar (h64 : System.Platform.numBits = 64) (sha : RunsSha512) (msg : Slice (Slice U8))
    (dst : Slice U8) (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 20) (hd0 : 0 < dst.length)
    (hd : dst.length ≤ 48) :
    G.hash_to_scalar msg dst ⦃ r =>
      ∃ s, r = .Ok s ∧ SRep (ristretto255.hashToScalar (msg.val.map (·.val)).flatten dst.val) s ⦄ := by
  dsimp only [G]
  have hne : dst.val ≠ [] := fun he => by simp [Slice.length, he] at hd0
  have hflat : (xmdParts msg).flatten = bv (msg.val.map (·.val)).flatten := by
    simp only [xmdParts, bv, List.map_flatten, List.map_map]
    rfl
  obtain ⟨b, hb, hx⟩ := xmd_some (msg.val.map (·.val)).flatten dst.val hne
  apply WP.spec_mono (ristretto255_hash_to_scalar h64 sha msg dst
    (fun _ => hash_bounds _ _ (by rw [hflat, bv, List.length_map]; exact hm) (by simp [bv, Slice.length] at hd ⊢; omega)))
  intro r hr
  rw [hflat, hb] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  refine ⟨s, rfl, ?_, ?_⟩
  · show wordsNat s.val = leNat (xmdSha512 _ dst.val) % n25519
    rw [hx, hs]
  · exact Nat.mod_lt _ (by simp [n25519])

/-! ## The contract -/

open Classical in
theorem deserialize_serialize (b : List U8) (P : curve25519.edwards.Point)
    (hd : ristretto255.deserialize b = some P) :
    ristretto255.serialize P = b ∧ ¬curve25519.edwards.Rel P 0 := by
  change (if b.length = 32 then (decodeRepNat (leNat b)).filter
    (fun P => decide ¬curve25519.edwards.Rel P 0) else none) = some P at hd
  split_ifs at hd with hl
  obtain ⟨hdec, hn⟩ := Option.filter_eq_some_iff.mp hd
  refine ⟨?_, by simpa using hn⟩
  show leBytesOf 32 (encodeRepNat P) = b
  rw [encodeRepNat_decodeRepNat hdec, leBytesOf_of_leNat hl rfl]

theorem deserializeScalar_serialize (b : List U8) (n : Nat) (hd : ristretto255.deserializeScalar b = some n) :
    ristretto255.serializeScalar n = b := by
  change (if b.length = 32 ∧ leNat b < n25519 then some (leNat b) else none) = some n at hd
  split_ifs at hd with hl
  cases hd
  exact leBytesOf_of_leNat hl.1 rfl

/-! ## Prime order -/

theorem rel_zero_iff (X : curve25519.edwards.Point) : curve25519.edwards.Rel X 0 ↔ 4 • X = 0 := by
  rw [rel_iff_sub_mem, sub_zero, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, AddSubgroup.torsionBy.nsmul_iff]

/-- In ristretto255's group, of prime order, a multiple of an element other
than the identity is the identity only for a multiple of the order. -/
theorem nsmul_not_rel {P : curve25519.edwards.Point} (hP : Even P) (hP0 : ¬curve25519.edwards.Rel P 0)
    (n : Nat) (hn : n % n25519 ≠ 0) : ¬curve25519.edwards.Rel (n • P) 0 := by
  rw [rel_zero_iff] at hP0 ⊢
  intro h
  apply hP0
  have hL : (4 * curve25519.L) • P = 0 := (even_iff_four_mul_L_nsmul P).mp hP
  have hnQ : n • (4 • P) = 0 := by rw [smul_comm]; exact h
  have hLQ : curve25519.L • (4 • P) = 0 := by rw [smul_smul, mul_comm]; exact hL
  have hco : Nat.Coprime n curve25519.L := by
    rw [L_eq, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd n25519_prime]
    exact fun hd => hn (Nat.mod_eq_zero_of_dvd hd)
  have h1 : addOrderOf (4 • P) ∣ 1 := by
    rw [← hco.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hnQ) (addOrderOf_dvd_of_nsmul_eq_zero hLQ)
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)

theorem basepoint_not_rel : ¬curve25519.edwards.Rel basepoint 0 := by
  rw [rel_zero_iff]
  intro h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [addOrderOf_basepoint, L_eq] at hd
  have := Nat.le_of_dvd (by norm_num) hd
  simp [n25519] at this

/-- `Ristretto255` meets `Lawful` against ristretto255-SHA512. -/
noncomputable def lawful (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) : Oprf.Lawful G ristretto255 where
  Rep := ERep
  ScRep := SRep
  nameBytes := high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.NAME
  name_ok := rfl
  name_val := by
    unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.NAME
    rfl
  name_len := by
    unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.NAME
    simp [Slice.length]
  elementLen := 32#usize
  elementLen_ok := by with_unfolding_all rfl
  elementLen_le := by decide
  elementLen_pos := by decide
  zerosAreIdentity := true
  zeros_ok := by with_unfolding_all rfl
  scalarLen := 32#usize
  scalarLen_ok := by with_unfolding_all rfl
  scalarLen_le := by decide
  serialize_len := fun P => length_leBytesOf 32 _
  serializeScalar_len := fun n => length_leBytesOf 32 n
  deserialize_serialize := deserialize_serialize
  deserializeScalar_serialize := deserializeScalar_serialize
  serializeScalar_inj := fun a b ha hb hab => leBytesOf_inj (ha.trans n25519_lt) (hb.trans n25519_lt) hab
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
  clone := fun c => rfl
  hash_to_group := fun msg dst hm hd0 hd => hash_to_group h sha.2.1 h64 sha msg dst hm hd0 hd
  hash_to_scalar := fun msg dst hm hd0 hd => hash_to_scalar h64 sha msg dst hm hd0 hd
  scRep_lt := fun _ _ hs => hs.2
  hashToGroup_nsmul n _ _ h hn := nsmul_not_rel (even_fromUniformRepNat _) h n hn
  generator_nsmul n hn := nsmul_not_rel even_basepoint basepoint_not_rel n hn
  is_zero := is_zero
  invert := invert
  neg := neg
  mul_add := fun a b c sa sb sc ha hb hc => mul_add a b c sa sb sc ha hb hc h
  scalar_from_bytes := fun b => by
    apply WP.spec_mono (scalar_from_bytes b)
    intro o
    cases ristretto255.deserializeScalar b.val <;> exact id
  scalar_to_bytes := fun n s out hs hl => scalar_to_bytes n s out hs (by simpa using hl)
  element_from_bytes := fun b hb => by
    apply WP.spec_mono (element_from_bytes h sha.2.1 b (by simpa using hb))
    intro o
    cases ristretto255.deserialize b.val <;> exact id
  element_to_bytes := fun P e out he hl => element_to_bytes h sha.2.1 P e out he (by simpa using hl)
  public_representative := public_representative h sha.2.1
  mul := fun P e n s he _ hs => mul h sha.2.1 hmul P e n s he hs
  mul_base := mul_base h sha.2.1
  public_mul_base_add := fun g P e p sg sp he _ hg hp => public_mul_base_add h sha.2.1 hmsm g P e p sg sp he hg hp
  public_mul_sum := fun ii t it hit xs hy terms hF _ => public_mul_sum h sha.2.1 hmsm ii t it hit xs hy terms hF

/-! ## The OPRF's public API in ristretto255-SHA512 -/

/-- A server key holds the private key `n` of ristretto255-SHA512. -/
def KeyHolds (key : high.oprf.ServerKey) (n : Nat) : Prop :=
  ∃ k, key = .Ristretto255 k ∧ SRep n k.k

/-- A client's blind holds the scalar `b`, not zero, and has hashed the
input's length and the input, in ristretto255-SHA512. -/
def BlindHolds (blind : high.oprf.Blind) (input : List U8) (b : Nat) : Prop :=
  ∃ cs, blind = .Ristretto255 cs ∧ SRep b cs.blind ∧ b ≠ 0 ∧ Hashed sha512Iv cs.hash (framed input) ∧
    input.length ≤ 65534

/-- `ServerKey::derive`: `DeriveKeyPair(seed, info)`'s private key. -/
theorem server_derive (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (suite : high.oprf.Suite)
    (hs : suite.id = .Ristretto255Sha512) (seed info : Slice U8) (hseed : seed.length ≤ 2 ^ 19) :
    high.oprf.ServerKey.derive suite seed info ⦃ r =>
      if info.length ≤ 65534 then
        match ristretto255.deriveKeyPair (Oprf.modeByte .Oprf) seed.val info.val with
        | none => r = .Err (.KeyRejected .ScalarOutOfRange)
        | some n => ∃ key, r = .Ok key ∧ KeyHolds key n
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.ServerKey.derive
  step with new_secret_spec h
  simp only [hs]
  step with Oprf.derive_scalar_spec (lawful h h64 sha hmsm hmul) .Oprf seed info hseed as ⟨r, hr⟩
  by_cases hi : info.length ≤ 65534
  · simp only [hi, ↓reduceIte] at hr ⊢
    revert hr
    cases ristretto255.deriveKeyPair (Oprf.modeByte .Oprf) seed.val info.val with
    | none =>
      intro hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some n =>
      rintro ⟨sc, rfl, hk⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.convert.IntoFrom.into,
        high.oprf.KeyInner.Insts.CoreConvertFromKeyRistretto255Sha512ContextScalarElement.from, WP.spec_ok]
      exact ⟨_, rfl, { k := sc }, rfl, hk⟩
  · simp only [hi, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `ServerKey::blind_evaluate`: `BlindEvaluate(skS, blindedElement)`. -/
theorem server_blind_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (key : high.oprf.ServerKey) (n : Nat)
    (hk : KeyHolds key n) (blinded : Slice U8) :
    high.oprf.ServerKey.blind_evaluate key blinded ⦃ r =>
      if blinded.length = 32 then
        match ristretto255.blindEvaluate n blinded.val with
        | some Z => ∃ ev, r = .Ok ev ∧ Oprf.Holds ev (ristretto255.serialize Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨k, rfl, hk⟩ := hk
  unfold high.oprf.ServerKey.blind_evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_element_spec (lawful h h64 sha hmsm hmul) k n hk blinded)
  intro r
  show (if blinded.length = 32 then _ else _) → _
  split
  · cases ristretto255.blindEvaluate n blinded.val <;> exact id
  · exact id

/-- `ServerKey::evaluate`: `Evaluate(skS, input)`. -/
theorem server_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (key : high.oprf.ServerKey) (n : Nat)
    (hk : KeyHolds key n) (input : Slice U8) :
    high.oprf.ServerKey.evaluate key input ⦃ r =>
      if input.length ≤ 65534 then
        match ristretto255.evaluate (Oprf.modeByte .Oprf) n input.val with
        | some out => ∃ o, r = .Ok o ∧ Oprf.Holds o out
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨k, rfl, hk⟩ := hk
  unfold high.oprf.ServerKey.evaluate high.oprf.Key.evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_spec (lawful h h64 sha hmsm hmul) .Oprf k.k n hk input)
  intro r
  split
  · cases ristretto255.evaluate (Oprf.modeByte .Oprf) n input.val <;> exact id
  · exact id

/-- `Blind::finalize`: `Finalize(input, blind, evaluatedElement)`. -/
theorem blind_finalize (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (blind : high.oprf.Blind) (input : List U8) (b : Nat)
    (hb : BlindHolds blind input b) (evaluated : Slice U8) :
    high.oprf.Blind.finalize blind evaluated ⦃ r =>
      if evaluated.length = 32 then
        match ristretto255.deserialize evaluated.val with
        | some Z => ∃ o, r = .Ok o ∧ Oprf.Holds o (ristretto255.finalize input b Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨cs, rfl, hsr, hb0, ha, hin⟩ := hb
  unfold high.oprf.Blind.finalize
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.finalize_encoded_spec (lawful h h64 sha hmsm hmul) cs input b hsr hb0 ha hin evaluated)
  intro r
  show (if evaluated.length = 32 then _ else _) → _
  split
  · cases ristretto255.deserialize evaluated.val <;> exact id
  · exact id

/-! ## Random scalars -/

theorem range_i32_next (it : core.ops.range.Range I32) (hs : 0 ≤ it.start.val) (he : it.«end».val = 64) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 it ⦃ o it' =>
      (it.start.val < 64 → o.isSome ∧ it'.start.val = it.start.val + 1 ∧ it'.«end» = it.«end») ∧
      (¬it.start.val < 64 → o = none) ⦄ := by
  unfold core.iter.range.IteratorRange.next
  by_cases hlt : it.start.val < 64
  · have hlt' : it.start.val < it.«end».val := by omega
    have hmax : it.start.val < I32.max := by rw [I32.max_eq]; omega
    simp [core.iter.range.StepI32, core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked,
      core.cmp.impls.PartialOrdI32.lt, hlt', hmax, hlt, I32.ofInt_val_eq]
  · have hlt' : ¬it.start.val < it.«end».val := by omega
    simp [core.iter.range.StepI32, core.iter.range.IScalarStep, core.cmp.impls.PartialOrdI32.lt, hlt', hlt]

/-- What `Scalar::random` returns: `RngFailed`, or a nonzero scalar below L, the reduction of 64 bytes. -/
def RandomPost (res : core.result.Result mid.edwards25519.Scalar error.Error) : Prop :=
  Oprf.Sampled (fun b => 0 < b ∧ b < n25519) (fun b res => ∃ s, res = .Ok s ∧ SRep b s) res

/-- `Scalar::random_from`'s reading of a draw: its buffer's bytes,
little-endian, modulo L. -/
def drawNat (out : Slice U8) : Nat := leNat ((Std.Array.repeat 64#usize 0#u8).from_slice out).val % n25519

/-- What `Scalar::random_from` returns with `k` draws left from a source in
state `rng` whose fill of its zeroed buffer is `draw`: the first draw whose
bytes, read little-endian, are not a multiple of L, reduced modulo L, as
`Oprf.FirstDraw` says. -/
def RandomFrom {T : Type} (draw : T → core.result.Result Unit error.Error × T × Slice U8) (k : Nat)
    (rng : T) (res : core.result.Result mid.edwards25519.Scalar error.Error) : Prop :=
  Oprf.FirstDraw draw drawNat (fun b => 0 < b ∧ b < n25519) (fun b res => ∃ s, res = .Ok s ∧ SRep b s)
    k rng res

/-- `Scalar::random_from`'s loop, from a source whose fill of its zeroed buffer
is `draw`: each draw is the source's next, so a retry's bytes are fresh. -/
theorem random_from_loop {T : Type} (inst : mid.rng.RandomSource T)
    (draw : T → core.result.Result Unit error.Error × T × Slice U8)
    (hd : ∀ rng, inst.fill rng (Std.Array.repeat 64#usize 0#u8).to_slice = ok (draw rng))
    (it : core.ops.range.Range I32) (hs0 : 0 ≤ it.start.val) (hs64 : it.start.val ≤ 64)
    (he : it.«end».val = 64) (rng : T) :
    mid.edwards25519.Scalar.random_from_loop inst it rng ⦃ res =>
      RandomFrom draw (64 - it.start.val).toNat rng res.1 ⦄ := by
  unfold mid.edwards25519.Scalar.random_from_loop
  apply loop.spec_decr_nat (fun x => (64 - x.1.start.val).toNat)
    (fun x => 0 ≤ x.1.start.val ∧ x.1.start.val ≤ 64 ∧ x.1.«end».val = 64 ∧
      ∀ res, RandomFrom draw (64 - x.1.start.val).toNat x.2 res →
        RandomFrom draw (64 - it.start.val).toNat rng res)
  · rintro ⟨x, rng'⟩ ⟨hs0, hs64, hend, hinv⟩
    dsimp only at hs0 hs64 hend hinv ⊢
    unfold mid.edwards25519.Scalar.random_from_loop.body
    step with range_i32_next x hs0 hend as ⟨o, it1, hn1, hn2⟩
    by_cases hlt : x.start.val < 64
    · obtain ⟨hsome, hst, hen⟩ := hn1 hlt
      obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨k, hk⟩ : ∃ k, (64 - x.start.val).toNat = k + 1 := ⟨(64 - x.start.val).toNat - 1, by omega⟩
      rw [hk] at hinv
      simp only
      step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
      subst hback
      have hsl' : sl = (Std.Array.repeat 64#usize 0#u8).to_slice :=
        Slice.ext _ _ (by rw [Array.val_to_slice]; exact hsl)
      rw [hsl', hd rng', bind_ok]
      rcases hdr : draw rng' with ⟨r1, rng1, s1⟩
      simp only [RandomFrom, Oprf.FirstDraw, hdr] at hinv
      rcases r1 with _ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, low.ct.secret_slice] at hinv ⊢
        step with Std.Array.to_slice_mut_spec as ⟨sl2, back2, hsl2, hback2⟩
        subst hback2
        rw [Oprf.from_slice_self _ sl2 hsl2]
        step with ristretto255_scalar_from_uniform_bytes as ⟨sc, hsc⟩
        change wordsNat sc.val = drawNat s1 at hsc
        have hlt' : drawNat s1 < n25519 := Nat.mod_lt _ (by simp [n25519])
        unfold mid.edwards25519.Scalar.is_zero
        simp only [lift, bind_ok]
        step with bignum_eq_spec as ⟨b, hb⟩
        rw [Array.val_to_slice, Array.val_to_slice, zeros_val, hsc] at hb
        subst hb
        simp only [low.ct.into_public, bind_ok]
        split_ifs with hzero
        · simp only [decide_eq_true_eq] at hzero
          simp only [WP.spec_ok]
          refine ⟨by omega, by omega, by rw [hen]; exact hend, fun res h => hinv res ?_, by omega⟩
          rw [ite_eq_right (by omega)]
          rwa [show (64 - it1.start.val).toNat = k by omega, RandomFrom] at h
        · simp only [decide_eq_true_eq] at hzero
          simp only [WP.spec_ok]
          apply hinv
          rw [ite_eq_left ⟨Nat.pos_of_ne_zero hzero, hlt'⟩]
          exact ⟨sc, rfl, hsc, hlt'⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact hinv _ rfl
    · rw [hn2 hlt]
      simp only [WP.spec_ok]
      apply hinv
      rw [show (64 - x.start.val).toNat = 0 by omega]
      rfl
  · exact ⟨hs0, hs64, he, fun res h => h⟩

/-- `Scalar::random_from`, from a source whose fill of its zeroed buffer is
`draw`. -/
theorem random_from (h : Runs) {T : Type} (inst : mid.rng.RandomSource T)
    (draw : T → core.result.Result Unit error.Error × T × Slice U8)
    (hd : ∀ rng, inst.fill rng (Std.Array.repeat 64#usize 0#u8).to_slice = ok (draw rng)) (rng : T) :
    mid.edwards25519.Scalar.random_from inst rng ⦃ res => RandomFrom draw 64 rng res.1 ⦄ := by
  unfold mid.edwards25519.Scalar.random_from
  step with new_secret_spec h
  simpa using random_from_loop inst draw hd { start := 0#i32, «end» := 64#i32 } (by simp) (by simp)
    (by simp) rng

/-- `Scalar::random`, when the system source returns. The translation's
source gives the same draw from every state (`Oprf.system_random_draw`), so
this theorem says nothing of a refused first draw followed by one in range;
`random_from`'s theorem, over any source, covers that. -/
theorem scalar_random (h : Runs) (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    mid.edwards25519.Scalar.random ⦃ res => RandomPost res ⦄ := by
  obtain ⟨d, hd, herr⟩ := Oprf.system_random_draw hfill (Std.Array.repeat 64#usize 0#u8).to_slice
  unfold mid.edwards25519.Scalar.random
  step with random_from h mid.rng.SystemRandom.Insts.RindMidRngRandomSource (fun _ => d) hd () as ⟨res, hres⟩
  exact Oprf.FirstDraw.sampled (fun _ => herr) 64 () _ hres

/-- `Blind::new`: `Blind(input)` with the scalar the system source draws, as
`Oprf.Sampled` says. -/
theorem blind_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (suite : high.oprf.Suite)
    (hs : suite.id = .Ristretto255Sha512) (input : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.Blind.new suite input ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n25519) (fun b res =>
        if input.length ≤ 65534 then
          match ristretto255.blind (Oprf.modeByte .Oprf) input.val b with
          | some P => ∃ blind blinded, res = core.result.Result.Ok (blind, blinded) ∧
              BlindHolds blind input.val b ∧ Oprf.Holds blinded (ristretto255.serialize P)
          | none => res = core.result.Result.Err (error.Error.KeyRejected .SmallOrder)
        else res = core.result.Result.Err error.Error.WrongLength) res ⦄ := by
  unfold high.oprf.Blind.new
  step with new_secret_spec h
  simp only [hs]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with Oprf.blind_spec (lawful h h64 sha hmsm hmul) .Oprf input sc _ hsc as ⟨r1, hr1⟩
    by_cases hi : input.length ≤ 65534
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      revert hr1
      cases ristretto255.blind (Oprf.modeByte .Oprf) input.val b with
      | none =>
        intro hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some P =>
        rintro ⟨st, e, enc, rfl, -, henc, hbl, hab⟩
        simp only [bind_ok,
          high.oprf.BlindInner.Insts.CoreConvertFromClientStateRistretto255Sha512ContextScalarElement.from]
        simp only [uncurry_apply_pair, WP.spec_ok]
        exact ⟨_, enc, rfl, ⟨st, rfl, hbl ▸ hsc, hz0, hab, hi⟩, henc⟩
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

/-! ## The VOPRF's public API in ristretto255-SHA512 -/

theorem deriveKeyPair_ne_zero {mode : U8} {seed info : List U8} {n : Nat}
    (h : ristretto255.deriveKeyPair mode seed info = some n) : n ≠ 0 := by
  unfold Suite.deriveKeyPair at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hc
  split_ifs at hc with h0
  simp only [Option.some.injEq] at hc
  rw [← hc]
  exact h0

/-- A VOPRF server key holds the private key `n`, not zero, and its public
key `n G`. -/
def VKeyHolds (key : high.oprf.voprf.ServerKey) (n : Nat) : Prop :=
  ∃ k pub, key = { key := .Ristretto255 k, «public» := .Ristretto255 pub } ∧ SRep n k.k ∧ n ≠ 0 ∧
    ERep (n • basepoint) pub.element ∧ Oprf.Holds pub.bytes (ristretto255.serialize (n • basepoint))

/-- A VOPRF public key holds the element `B`, not the identity. -/
def PubHolds (pk : high.oprf.voprf.PublicKey) (B : curve25519.edwards.Point) : Prop :=
  ∃ pub, pk = .Ristretto255 pub ∧ ERep B pub.element ∧ Oprf.Holds pub.bytes (ristretto255.serialize B) ∧
    ¬curve25519.edwards.Rel B 0

/-- A VOPRF client's blind holds a request's input and blind `b`, not zero,
and its blinded element `C`, not the identity. -/
def VBlindHolds (blind : high.oprf.voprf.Blind) (input : List U8) (b : Nat) (C : curve25519.edwards.Point) :
    Prop :=
  ∃ vs, blind = .Ristretto255 vs ∧ SRep b vs.state.blind ∧ b ≠ 0 ∧
    Hashed sha512Iv vs.state.hash (framed input) ∧ input.length ≤ 65534 ∧ ERep C vs.blinded ∧
    Oprf.Holds vs.encoded (ristretto255.serialize C) ∧ ¬curve25519.edwards.Rel C 0

theorem server_key_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2)
    (k : high.oprf.Key high.oprf.Ristretto255 mid.sha2.Sha512Context mid.edwards25519.Scalar
      mid.ristretto255.Element) (n : Nat) (hk : SRep n k.k) (hn : n ≠ 0) :
    high.oprf.voprf.ServerKey.new G
      high.oprf.KeyInner.Insts.CoreConvertFromKeyRistretto255Sha512ContextScalarElement
      high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicRistretto255Sha512ContextScalarElement k ⦃ r =>
      ∃ key, r = .Ok key ∧ VKeyHolds key n ⦄ := by
  unfold high.oprf.voprf.ServerKey.new
  step with Oprf.public_of_spec (lawful h h64 sha hmsm hmul) k.k n hk hn as ⟨r, pub, hr, hpe, hpb⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicRistretto255Sha512ContextScalarElement.from,
    high.oprf.KeyInner.Insts.CoreConvertFromKeyRistretto255Sha512ContextScalarElement.from, WP.spec_ok]
  exact ⟨_, rfl, k, pub, rfl, hk, hn, hpe, hpb⟩

/-- VOPRF `ServerKey::derive`: `DeriveKeyPair(seed, info)` in the VOPRF
mode. -/
theorem voprf_server_derive (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (suite : high.oprf.Suite)
    (hs : suite.id = .Ristretto255Sha512) (seed info : Slice U8) (hseed : seed.length ≤ 2 ^ 19) :
    high.oprf.voprf.ServerKey.derive suite seed info ⦃ r =>
      if info.length ≤ 65534 then
        match ristretto255.deriveKeyPair (Oprf.modeByte .Voprf) seed.val info.val with
        | none => r = .Err (.KeyRejected .ScalarOutOfRange)
        | some n => ∃ key, r = .Ok key ∧ VKeyHolds key n
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.voprf.ServerKey.derive
  step with new_secret_spec h
  simp only [hs]
  step with Oprf.derive_scalar_spec (lawful h h64 sha hmsm hmul) .Voprf seed info hseed as ⟨r, hr⟩
  by_cases hi : info.length ≤ 65534
  · simp only [hi, ↓reduceIte] at hr ⊢
    revert hr
    rcases hd : ristretto255.deriveKeyPair (Oprf.modeByte .Voprf) seed.val info.val with _ | n
    · intro hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rintro ⟨sc, rfl, hk⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact server_key_new h h64 sha hmsm hmul { k := sc } n hk (deriveKeyPair_ne_zero hd)
  · simp only [hi, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- VOPRF `ServerKey::blind_evaluate`: `BlindEvaluate` over the batch of
encoded blinded elements, with the nonce the system source draws, as
`Oprf.Sampled` says. -/
theorem voprf_server_blind_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (key : high.oprf.voprf.ServerKey) (n : Nat)
    (hk : VKeyHolds key n) (blinded : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.voprf.ServerKey.blind_evaluate key blinded ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n25519) (fun b res =>
        if blinded.length = 0 ∨ blinded.length % 32 ≠ 0 ∨ 65536 < blinded.length / 32 then
          res = core.result.Result.Err error.Error.WrongLength
        else match ristretto255.blindEvaluateBatch n (n • basepoint)
            (Oprf.chunks 32 (blinded.length / 32) blinded.val) b with
          | some (ev, proof) => ∃ e p, res = core.result.Result.Ok (e, p) ∧ e.val = ev.flatten ∧
              Oprf.Holds p proof
          | none => ∃ e, res = core.result.Result.Err e) res ⦄ := by
  obtain ⟨k, pub, rfl, hk, hn, hpe, hpb⟩ := hk
  unfold high.oprf.voprf.ServerKey.blind_evaluate high.oprf.voprf.Key.blind_evaluate
  step with new_secret_spec h
  simp only [high.oprf.voprf.PublicInner.Insts.RindHighOprfPickPublicRistretto255Sha512ContextScalarElement.pick,
    core.option.Option.expect, Result.ofOption, bind_ok]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (Oprf.blind_evaluate_with_spec (lawful h h64 sha hmsm hmul) k n hk pub (n • basepoint)
      hpb blinded sc _ hsc)
    intro res hres
    rw [show (lawful h h64 sha hmsm hmul).elementLen.val = 32 by with_unfolding_all rfl] at hres
    exact hres
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

/-- VOPRF `ServerKey::evaluate`: `Evaluate(skS, input)` in the VOPRF mode. -/
theorem voprf_server_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (key : high.oprf.voprf.ServerKey) (n : Nat)
    (hk : VKeyHolds key n) (input : Slice U8) :
    high.oprf.voprf.ServerKey.evaluate key input ⦃ r =>
      if input.length ≤ 65534 then
        match ristretto255.evaluate (Oprf.modeByte .Voprf) n input.val with
        | some out => ∃ o, r = .Ok o ∧ Oprf.Holds o out
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨k, pub, rfl, hk, -, -, -⟩ := hk
  unfold high.oprf.voprf.ServerKey.evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_spec (lawful h h64 sha hmsm hmul) .Voprf k.k n hk input)
  intro r
  split
  · cases ristretto255.evaluate (Oprf.modeByte .Voprf) n input.val <;> exact id
  · exact id

/-- VOPRF `PublicKey::new`: `DeserializeElement`. -/
theorem public_key_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (suite : high.oprf.Suite)
    (hs : suite.id = .Ristretto255Sha512) (bytes : Slice U8) :
    high.oprf.voprf.PublicKey.new suite bytes ⦃ r =>
      if bytes.length = 32 then
        match ristretto255.deserialize bytes.val with
        | some B => ∃ pk, r = .Ok pk ∧ PubHolds pk B
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.oprf.voprf.PublicKey.new
  step with new_public_spec h
  simp only [hs]
  step with Oprf.decode_spec (lawful h h64 sha hmsm hmul) bytes as ⟨r1, hr1⟩
  change (if bytes.length = 32 then _ else _) at hr1
  by_cases hl : bytes.length = 32
  · simp only [hl, ↓reduceIte] at hr1 ⊢
    revert hr1
    rcases hd : ristretto255.deserialize bytes.val with _ | B
    · rintro ⟨kfe, rfl⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rintro ⟨e, rfl, he⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with Oprf.encode_spec (lawful h h64 sha hmsm hmul) B e he as ⟨b, hb⟩
      simp only [core.convert.IntoFrom.into,
        high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicRistretto255Sha512ContextScalarElement.from,
        bind_ok, WP.spec_ok]
      exact ⟨_, rfl, _, rfl, he, hb, (deserialize_serialize _ _ hd).2⟩
  · simp only [hl, ↓reduceIte] at hr1 ⊢
    subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- VOPRF `Blind::new`: `Blind(input)` in the VOPRF mode, with the scalar the
system source draws, as `Oprf.Sampled` says. -/
theorem voprf_blind_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (suite : high.oprf.Suite)
    (hs : suite.id = .Ristretto255Sha512) (input : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.voprf.Blind.new suite input ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n25519) (fun b res =>
        if input.length ≤ 65534 then
          match ristretto255.blind (Oprf.modeByte .Voprf) input.val b with
          | some P => ∃ blind blinded, res = core.result.Result.Ok (blind, blinded) ∧
              VBlindHolds blind input.val b P ∧ Oprf.Holds blinded (ristretto255.serialize P)
          | none => res = core.result.Result.Err (error.Error.KeyRejected .SmallOrder)
        else res = core.result.Result.Err error.Error.WrongLength) res ⦄ := by
  unfold high.oprf.voprf.Blind.new
  step with new_secret_spec h
  simp only [hs]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with Oprf.verifiable_state_new_spec (lawful h h64 sha hmsm hmul) input sc _ hsc hz0 as ⟨r1, hr1⟩
    by_cases hi : input.length ≤ 65534
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      revert hr1
      cases ristretto255.blind (Oprf.modeByte .Voprf) input.val b with
      | none =>
        intro hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some P =>
        rintro ⟨vs, enc, rfl, hv, henc⟩
        simp only [bind_ok, core.convert.IntoFrom.into,
          high.oprf.voprf.BlindInner.Insts.CoreConvertFromVerifiableStateRistretto255Sha512ContextScalarElement.from]
        simp only [uncurry_apply_pair, WP.spec_ok]
        exact ⟨_, enc, rfl, ⟨vs, rfl, hv⟩, henc⟩
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

theorem pick_states (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) {bls : List high.oprf.voprf.Blind}
    {reqs : List ((List U8 × Nat) × curve25519.edwards.Point)}
    (hb : List.Forall₂ (fun bl (x : (List U8 × Nat) × curve25519.edwards.Point) =>
      VBlindHolds bl x.1.1 x.1.2 x.2) bls reqs) :
    ∃ states, List.Forall₂ (fun bl st =>
        (high.oprf.voprf.BlindInner.Insts.RindHighOprfPickVerifiableStateRistretto255Sha512ContextScalarElement).pick
          bl = ok (some st)) bls states ∧
      List.Forall₂ (fun st (x : (List U8 × Nat) × curve25519.edwards.Point) =>
        Oprf.VHolds (lawful h h64 sha hmsm hmul) st x.1.1 x.1.2 x.2) states reqs := by
  induction hb with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hx _ ih =>
    obtain ⟨vs, rfl, hv⟩ := hx
    obtain ⟨sts, h1, h2⟩ := ih
    exact ⟨vs :: sts, .cons rfl h1, .cons hv h2⟩

/-- VOPRF `Blind::finalize_batch`: `Finalize` over the batch of the client's
requests, each its input and blind with the blinded element it sent. -/
theorem voprf_blind_finalize_batch (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (blinds : alloc.vec.Vec high.oprf.voprf.Blind)
    (reqs : List ((List U8 × Nat) × curve25519.edwards.Point))
    (hb : List.Forall₂ (fun bl (x : (List U8 × Nat) × curve25519.edwards.Point) =>
      VBlindHolds bl x.1.1 x.1.2 x.2) blinds.val reqs)
    (hcap : blinds.val.length * 32 ≤ Usize.max) (pk : high.oprf.voprf.PublicKey) (B : curve25519.edwards.Point)
    (hpk : PubHolds pk B) (evaluated proof : Slice U8) :
    high.oprf.voprf.Blind.finalize_batch blinds evaluated proof pk ⦃ r =>
      match (if evaluated.length = reqs.length * 32 ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
          proof.length = 64 then
          (ristretto255.deserializeScalar (proof.val.take 32)).bind fun c =>
          (ristretto255.deserializeScalar (proof.val.drop 32)).bind fun s =>
          ristretto255.finalizeBatch B (reqs.map (·.1)) (reqs.map (·.2)) (Oprf.chunks 32 reqs.length evaluated.val)
            c s
        else none) with
      | some outs => ∃ v, r = .Ok v ∧ List.Forall₂ Oprf.Holds v.val outs
      | none => ∃ e, r = .Err e ⦄ := by
  obtain ⟨pub, rfl, hpe, hpb, hB0⟩ := hpk
  obtain ⟨states, hpick, hst⟩ := pick_states h h64 sha hmsm hmul hb
  unfold high.oprf.voprf.Blind.finalize_batch
  step with new_secret_spec h
  have hdv : (alloc.vec.Vec.deref blinds).val = blinds.val := by simp [alloc.vec.Vec.deref]
  rw [← hdv] at hpick hcap
  apply WP.spec_mono (Oprf.finalize_batch_spec (lawful h h64 sha hmsm hmul) _ (alloc.vec.Vec.deref blinds) states
    hpick reqs hst hcap pub B hpe hpb hB0 evaluated proof)
  intro r hr
  rw [show (lawful h h64 sha hmsm hmul).elementLen.val = 32 by with_unfolding_all rfl,
    show (lawful h h64 sha hmsm hmul).scalarLen.val = 32 by with_unfolding_all rfl] at hr
  exact hr

/-- VOPRF `Blind::finalize`: `Finalize` of one request, its input and blind
with the blinded element `C` it sent. -/
theorem voprf_blind_finalize (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (hmsm : Msm.MsmRuns) (hmul : Edwards25519.MulAvx2) (blind : high.oprf.voprf.Blind) (input : List U8)
    (b : Nat) (C : curve25519.edwards.Point) (hb : VBlindHolds blind input b C) (pk : high.oprf.voprf.PublicKey)
    (B : curve25519.edwards.Point) (hpk : PubHolds pk B) (evaluated proof : Slice U8) :
    high.oprf.voprf.Blind.finalize blind evaluated proof pk ⦃ r =>
      match (if evaluated.length = 32 ∧ proof.length = 64 then
          (ristretto255.deserializeScalar (proof.val.take 32)).bind fun c =>
          (ristretto255.deserializeScalar (proof.val.drop 32)).bind fun s =>
          ristretto255.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
        else none) with
      | some (out :: _) => ∃ o, r = .Ok o ∧ Oprf.Holds o out
      | _ => ∃ e, r = .Err e ⦄ := by
  unfold high.oprf.voprf.Blind.finalize
  simp only [lift, bind_ok]
  have hv : (alloc.slice.Slice.into_vec (Std.Array.to_slice
      (Array.make 1#usize [blind] : Array high.oprf.voprf.Blind 1#usize))).val = [blind] := rfl
  step with voprf_blind_finalize_batch h h64 sha hmsm hmul _ [((input, b), C)] (by rw [hv]; exact .cons hb .nil)
    (by rw [hv]; scalar_tac) pk B hpk evaluated proof as ⟨r1, hr1⟩
  have hcond : (if evaluated.length = [((input, b), C)].length * 32 ∧ [((input, b), C)].length ≠ 0 ∧
        [((input, b), C)].length ≤ 65536 ∧ proof.length = 64 then
        (ristretto255.deserializeScalar (proof.val.take 32)).bind fun c =>
        (ristretto255.deserializeScalar (proof.val.drop 32)).bind fun s =>
        ristretto255.finalizeBatch B ([((input, b), C)].map (·.1)) ([((input, b), C)].map (·.2))
          (Oprf.chunks 32 [((input, b), C)].length evaluated.val) c s
      else none) = (if evaluated.length = 32 ∧ proof.length = 64 then
        (ristretto255.deserializeScalar (proof.val.take 32)).bind fun c =>
        (ristretto255.deserializeScalar (proof.val.drop 32)).bind fun s =>
        ristretto255.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
      else none) := by
    by_cases hc : evaluated.length = 32 ∧ proof.length = 64
    · have hl : evaluated.val.length = 32 := hc.1
      have hch : Oprf.chunks 32 1 evaluated.val = [evaluated.val.take 32] := rfl
      rw [List.take_of_length_le hl.le] at hch
      rw [if_pos ⟨by simpa using hc.1, by simp, by simp, hc.2⟩, if_pos hc]
      simp only [List.map_cons, List.map_nil, List.length_singleton, hch] <;> rfl
    · rw [if_neg hc, if_neg (by simpa using hc)]
  rw [hcond] at hr1
  generalize (if evaluated.length = 32 ∧ proof.length = 64 then
      (ristretto255.deserializeScalar (proof.val.take 32)).bind fun c =>
      (ristretto255.deserializeScalar (proof.val.drop 32)).bind fun s =>
      ristretto255.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
    else none) = O at hr1 ⊢
  rcases O with _ | outs
  · obtain ⟨e, rfl⟩ := hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨v, rfl, hvo⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.first]
    rcases outs with _ | ⟨out, outs⟩
    · have hhd : (alloc.vec.Vec.deref v).val.head? = none := by
        simp [alloc.vec.Vec.deref, List.forall₂_nil_right_iff.mp hvo]
      simp [hhd, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · obtain ⟨o, os, hho, -, hvv⟩ := List.forall₂_cons_right_iff.mp hvo
      have hhd : (alloc.vec.Vec.deref v).val.head? = some o := by
        simp [alloc.vec.Vec.deref, hvv]
      simp only [hhd, core.option.Option.ok_or, bind_ok]
      step with Oprf.bytes_clone_spec o as ⟨o', ho'⟩
      exact ⟨o, by rw [ho'], hho⟩

end rind.x86_64.OprfRistretto
