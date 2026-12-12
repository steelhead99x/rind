module
public import Rind.X86_64.OprfGroup
public import Rind.Frost
public import Rind.FrostSort
import all Aeneas.Std.Core.Cmp -- Unfold PartialEq.ne.default in lagrange_loop_spec and sign_with_spec.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.frost
open rind.x86_64.Oprf (forall₂_zip_zip extend_u8_spec)

/-!
# RFC 9591 over any group rind's FROST runs

`Lawful inst S sid` is what FROST needs of the `high::frost::Group`
implementation `inst` of the suite `sid`: its constants, and each
operation's contract against the suite `S`, with `Rep` relating `S`'s
elements to the implementation's and `ScRep` its scalars. The theorems here
prove the generic protocol code against `Rind.Frost` from those contracts
alone, so each suite's proof is its instance's. `Lawful` extends
`VssLawful`, what `SigningShare::from_scalar`'s VSS check needs, which extends
`DecodeLawful`, what decoding FROST's wire values needs, so a theorem over a
smaller contract holds of each suite under only the hypotheses that contract's
instance takes.
-/

namespace rind.x86_64.Frost

/-- A FROST byte buffer holds `l`: its first `len` bytes. -/
def Holds {N : Usize} (b : high.frost.Bytes N) (l : List U8) : Prop :=
  b.len.val ≤ N.val ∧ b.bytes.val.take b.len.val = l ∧ l.length = b.len.val

/-- A FROST byte buffer holds `l` and zeros after it, as `Bytes::zeroed`
and a copy leave it. -/
def Padded {N : Usize} (b : high.frost.Bytes N) (l : List U8) : Prop :=
  b.len.val = l.length ∧ b.bytes.val = l ++ List.replicate (N.val - l.length) 0#u8

/-- `pk` is the group public key `P`. -/
def PkRep (S : Suite) (sid : high.frost.SuiteId) (P : S.E) (pk : high.frost.PublicKey) : Prop :=
  pk.suite = sid ∧ Padded pk.bytes (S.serialize P) ∧ P ≠ 0

/-- `id` is the identifier `i`, from 1 to the order less one. -/
def IdRep (S : Suite) (sid : high.frost.SuiteId) (i : Nat) (id : high.frost.Identifier) : Prop :=
  id.suite = sid ∧ id.bytes.val = S.serializeScalar i ∧ 0 < i ∧ i < S.order

/-- What decoding FROST's wire values needs of the group implementation `inst`
of the suite `sid` against the suite `S`: the element length, the order's
bounds, and canonical decoding of elements, scalars, and identifiers.
`PublicKey::new`, `VssCommitment::new`, `Commitments::new`, and
`SignatureShare::new` are proven from it alone, so they carry no hypothesis
that only hashing or multiplication uses. -/
structure DecodeLawful {G Sc E H : Type} (inst : high.frost.Group G Sc E H) (S : Suite)
    (sid : high.frost.SuiteId) where
  /-- An implementation element represents a suite element. -/
  Rep : S.E → E → Prop
  /-- An implementation scalar represents a number below the order. -/
  ScRep : Nat → Sc → Prop
  elementLen : Usize
  elementLen_ok : inst.ELEMENT_LEN = ok elementLen
  elementLen_le : elementLen.val ≤ 33
  elementLen_pos : 0 < elementLen.val
  suite_ok : inst.suite = ok { id := sid }
  order_gt : 2 ^ 16 < S.order
  order_le : S.order ≤ 2 ^ 256
  serialize_len : ∀ P, (S.serialize P).length = elementLen.val
  deserialize_serialize : ∀ b P, S.deserialize b = some P → S.serialize P = b ∧ P ≠ 0
  deserialize_of_ne : ∀ P, P ≠ 0 → S.deserialize (S.serialize P) = some P
  scalar_from_bytes : ∀ b : Std.Array U8 32#usize, inst.scalar_from_bytes b ⦃ o =>
    match S.deserializeScalar b.val with
    | some n => ∃ s, o = some s ∧ ScRep n s
    | none => o = none ⦄
  element_from_bytes : ∀ b : Slice U8, b.length = elementLen.val → inst.element_from_bytes b ⦃ o =>
    match S.deserialize b.val with
    | some P => ∃ e, o = some e ∧ Rep P e
    | none => o = none ⦄
  /-- `Identifier::new` on the suite: a nonzero scalar's encoding. -/
  identifier_new : ∀ b : Slice U8, high.frost.Identifier.new { id := sid } b ⦃ r =>
    (∀ i, S.deserializeScalar b.val = some i → i ≠ 0 → ∃ id, r = .Ok id ∧ IdRep S sid i id) ∧
    ((∀ i, S.deserializeScalar b.val = some i → i = 0) → ∃ e, r = .Err e) ⦄

/-- What Appendix C.2's `vss_verify`, which `SigningShare::from_scalar` runs,
needs beyond decoding: scalar arithmetic, encoding elements, multiplying the
base point, and the public sum of the commitment's terms. -/
structure VssLawful {G Sc E H : Type} (inst : high.frost.Group G Sc E H) (S : Suite)
    (sid : high.frost.SuiteId) extends DecodeLawful inst S sid where
  little_ok : inst.LITTLE_ENDIAN = ok S.littleEndian
  order_prime : S.order.Prime
  order_nsmul : ∀ P : S.E, S.order • P = 0
  generator_ne : S.generator ≠ 0
  scRep_lt : ∀ n s, ScRep n s → n < S.order
  is_zero : ∀ n s, ScRep n s → inst.is_zero s ⦃ b => b = decide (n = 0) ⦄
  mul_add : ∀ a b c sa sb sc, ScRep a sa → ScRep b sb → ScRep c sc →
    inst.mul_add sa sb sc ⦃ t => ScRep ((a * b + c) % S.order) t ⦄
  element_from_checked : ∀ P (b : Slice U8), b.val = S.serialize P → P ≠ 0 →
    inst.element_from_checked b ⦃ o => ∃ e, o = some e ∧ Rep P e ⦄
  element_to_bytes : ∀ P e, Rep P e → inst.element_to_bytes e ⦃ b => Padded b (S.serialize P) ⦄
  mul_base : ∀ n s, ScRep n s → n ≠ 0 → inst.mul_base s ⦃ e => Rep (n • S.generator) e ⦄
  public_mul_sum : ∀ {T I : Type} (ii : core.iter.traits.collect.IntoIterator T (E × Sc) I) (t : T) (it : I),
    ii.into_iter t = ok it → ∀ xs, rind.publicSum.Yields ii.iteratorInst.next it xs →
    ∀ terms : List (S.E × Nat),
      List.Forall₂ (fun (pn : S.E × Nat) (es : E × Sc) => Rep pn.1 es.1 ∧ ScRep pn.2 es.2) terms xs →
      (∀ pn ∈ terms, pn.1 ≠ 0) →
      inst.public_mul_sum ii t ⦃ o =>
        (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
        (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 ≠ 0 →
          ∃ e, o = some e ∧ Rep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄

/-- What FROST needs of the group implementation `inst` of the suite `sid`
against the suite `S`. -/
structure Lawful {G Sc E H : Type} (inst : high.frost.Group G Sc E H) (S : Suite)
    (sid : high.frost.SuiteId) extends VssLawful inst S sid where
  context : Slice U8
  context_ok : inst.CONTEXT = ok context
  context_val : context.val = S.contextString
  context_len : context.length ≤ 32
  outputLen : Usize
  output_ok : inst.midhash_to_curveXmdInst.OUTPUT = ok outputLen
  output_le : outputLen.val ≤ 64
  hash_len : ∀ m, (S.hash m).length = outputLen.val
  /-- A hash context has absorbed the bytes. -/
  Absorbed : List U8 → H → Prop
  new : inst.midhash_to_curveXmdInst.new ⦃ c => Absorbed [] c ⦄
  update : ∀ m c (b : Slice U8), Absorbed m c → m.length + b.length ≤ 2 ^ 34 →
    inst.midhash_to_curveXmdInst.update c b ⦃ c' => Absorbed (m ++ b.val) c' ⦄
  finish_into : ∀ m c (buf : Std.Array U8 64#usize), Absorbed m c → m.length ≤ 2 ^ 34 →
    inst.midhash_to_curveXmdInst.finish_into c buf ⦃ out => out.val.take outputLen.val = S.hash m ⦄
  hash_to_scalar : ∀ (tag : Slice U8) (msg : Std.Array (Slice U8) 4#usize),
    (tag.val = rhoTag ∨ tag.val = nonceTag) → (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34 →
    inst.hash_to_scalar tag msg ⦃ r =>
      ∃ s, r = .Ok s ∧ ScRep (S.hashToScalar tag.val (msg.val.map (·.val)).flatten) s ⦄
  hash_challenge : ∀ msg : Std.Array (Slice U8) 3#usize, (msg.val.map (·.val)).flatten.length ≤ 2 ^ 34 →
    inst.hash_challenge msg ⦃ r => ∃ s, r = .Ok s ∧ ScRep (S.H2 (msg.val.map (·.val)).flatten) s ⦄
  invert : ∀ n s, ScRep n s → n ≠ 0 → inst.invert s ⦃ t => ScRep ((n : ZMod S.order)⁻¹).val t ⦄
  neg : ∀ n s, ScRep n s → inst.neg s ⦃ t => ScRep ((S.order - n) % S.order) t ⦄
  scalar_to_bytes : ∀ n s, ScRep n s → inst.scalar_to_bytes s ⦃ a => a.val = S.serializeScalar n ⦄
  public_mul_base_add : ∀ g P e p sg sp, Rep P e → P ≠ 0 → ScRep g sg → ScRep p sp →
    inst.public_mul_base_add sg e sp ⦃ o =>
      (g • S.generator + p • P = 0 → o = none) ∧
      (g • S.generator + p • P ≠ 0 → ∃ e', o = some e' ∧ Rep (g • S.generator + p • P) e') ⦄

/-! ## Byte buffers -/

theorem repeat_drop (N : Usize) (k : Nat) :
    (Std.Array.repeat N 0#u8).val.drop k = List.replicate (N.val - k) 0#u8 := by
  rw [Array.repeat_val, List.drop_replicate]

theorem padded_holds {N : Usize} {b : high.frost.Bytes N} {l : List U8} (h : Padded b l)
    (hl : l.length ≤ N.val) : Holds b l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_, h1.symm⟩
  rw [h2, h1, List.take_left]

theorem as_ref_spec {N : Usize} (b : high.frost.Bytes N) (l : List U8) (hb : Holds b l) :
    high.frost.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ s => s.val = l ⦄ := by
  obtain ⟨hle, htake, hlen⟩ := hb
  unfold high.frost.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨s, hs⟩
  rw [hs, ← htake]
  simp [List.slice, Array.val_to_slice]

theorem as_mut_spec {N : Usize} (b : high.frost.Bytes N) (hb : b.len.val ≤ N.val) :
    high.frost.Bytes.as_mut b ⦃ s back => s.length = b.len.val ∧
      ∀ s' : Slice U8, s'.length = b.len.val →
        (back s').len = b.len ∧ (back s').bytes.val = s'.val ++ b.bytes.val.drop b.len.val ⦄ := by
  have hN := b.bytes.property
  unfold high.frost.Bytes.as_mut
  step as ⟨s, back, hs, hsl, hback⟩
  refine ⟨hsl, fun s' hs' => ?_⟩
  simp only [Slice.length] at hs'
  simp only [hback]
  rw [setSlice!_zero _ _ (by omega), hs']

/-- A buffer of `len` zeros with `src` copied in. -/
theorem zeroed_copy_padded {α : Type} (N : Usize) (src : Slice U8) (hl : src.length ≤ N.val)
    (f : high.frost.Bytes N → α) :
    (do
      let out ← high.frost.Bytes.zeroed N src.len
      let (s, back) ← high.frost.Bytes.as_mut out
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s src
      ok (f (back s1))) ⦃ x => ∃ b, x = f b ∧ Padded b src.val ⦄ := by
  unfold high.frost.Bytes.zeroed
  simp only [bind_ok]
  step with as_mut_spec { bytes := Std.Array.repeat N 0#u8, len := src.len }
    (by simpa [Slice.len] using hl) as ⟨s, back, hs, hback⟩
  have hss : s.length = src.length := by simp only [Slice.length] at hs ⊢; simp [hs, Slice.len]
  step with core.slice.Slice.copy_from_slice.step_spec _ s src hss as ⟨s1, hs1⟩
  rw [hs1]
  obtain ⟨h1, h2⟩ := hback src (by simp [Slice.length, Slice.len])
  refine ⟨_, rfl, by rw [h1]; simp [Slice.len], ?_⟩
  rw [h2]
  simp [Array.repeat, Slice.len]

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

theorem padded_eq {N : Usize} {a b : high.frost.Bytes N} {l m : List U8} (ha : Padded a l) (hb : Padded b m)
    (hlm : l.length = m.length) :
    high.frost.Bytes.Insts.CoreCmpPartialEqBytes.eq a b ⦃ r => r = decide (l = m) ⦄ := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold high.frost.Bytes.Insts.CoreCmpPartialEqBytes.eq
  step with array_u8_eq_spec a.bytes b.bytes as ⟨r, hr⟩
  have hab : a.bytes.val = b.bytes.val ↔ l = m := by
    rw [ha2, hb2, hlm]
    constructor
    · exact List.append_cancel_right
    · intro h; rw [h]
  have hlen : a.len = b.len ↔ True := by
    simp only [iff_true]
    exact UScalar.eq_of_val_eq (by rw [ha1, hb1, hlm])
  by_cases h : l = m
  · have : r = true := by simpa [hab.mpr h] using hr
    simp [this, h, hlen]
  · have : r = false := by simpa [mt hab.mp h] using hr
    simp [this, h]

/-! ## Scalars -/

theorem leBytesOf_succ' (k n : Nat) :
    leBytesOf (k + 1) n = @UScalar.mk UScalarTy.U8 (BitVec.ofNat 8 n) :: leBytesOf k (n / 256) := by
  simp only [leBytesOf, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem leNat_leBytesOf' : ∀ k n : Nat, leNat (leBytesOf k n) = n % 256 ^ k
  | 0, n => by simp [leBytesOf, leNat, Nat.mod_one]
  | k + 1, n => by
    rw [leBytesOf_succ']
    simp only [leNat, List.map_cons, Nat.ofDigits_cons]
    rw [show Nat.ofDigits 256 ((leBytesOf k (n / 256)).map (·.val)) = leNat (leBytesOf k (n / 256)) from rfl,
      leNat_leBytesOf' k, pow_succ', Nat.mod_mul]
    simp [UScalar.val, BitVec.toNat_ofNat]

@[simp]
theorem length_leBytesOf' (k n : Nat) : (leBytesOf k n).length = k := by
  simp [leBytesOf]

theorem leBytesOf_leNat' : ∀ b : List U8, leBytesOf b.length (leNat b) = b
  | [] => rfl
  | x :: xs => by
    have h : leNat (x :: xs) = x.val + 256 * leNat xs := by simp [leNat, Nat.ofDigits_cons]
    have hx : x.val < 256 := x.hBounds
    rw [List.length_cons, leBytesOf_succ', h, show (x.val + 256 * leNat xs) / 256 = leNat xs by omega,
      leBytesOf_leNat' xs]
    congr 1
    cases x with
    | mk bv =>
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat] at hx ⊢
      simp only [UScalar.val] at hx ⊢
      omega

theorem leBytesOf_zero (k : Nat) : leBytesOf k 0 = List.replicate k 0#u8 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leBytesOf_succ', Nat.zero_div, ih]; rfl

/-- A number below `2^16` in 32 little-endian bytes. -/
theorem leBytesOf_small (v : Nat) (hv : v < 65536) :
    leBytesOf 32 v = leBytesOf 2 v ++ List.replicate 30 0#u8 := by
  rw [leBytesOf_succ' 31 v, leBytesOf_succ' 30 (v / 256), leBytesOf_succ' 1 v, leBytesOf_succ' 0 (v / 256),
    show v / 256 / 256 = 0 by omega, leBytesOf_zero]
  rfl

theorem le16 (n : U16) : (n.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) = leBytesOf 2 n.val := by
  have hc : n.bv.toNat = n.val := UScalar.bv_toNat n
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes, leBytesOf_succ', leBytesOf_succ']
  rw [ite_eq_left (by decide : (16:Nat) > 0), ite_eq_left (by decide : (16:Nat) - 8 > 0),
    ite_eq_right (by decide : ¬ ((16:Nat) - 8 - 8 > 0))]
  simp only [List.map_cons, List.map_nil]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, ?_⟩⟩
  · congr 1
  · congr 1
    apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (BitVec.setWidth (16 - 8) (n.bv >>> 8))).toNat =
      (BitVec.ofNat 8 (n.val / 256)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hc, BitVec.toNat_ofNat]
    have := n.hBounds
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  · rfl

theorem be16' (n : U16) : (n.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) = (leBytesOf 2 n.val).reverse := by
  rw [rind.spec.toBEBytes_eq 2 rfl, UScalar.bv_toNat]
  generalize n.val = v
  simp [leBytesOf, List.range_succ]

variable {G Sc E H : Type} {inst : high.frost.Group G Sc E H} {S : Suite} {sid : high.frost.SuiteId}

theorem scalar_len_eq : high.frost.SCALAR_LEN = 32#usize := by unfold high.frost.SCALAR_LEN; rfl

theorem serializeScalar_len (S : Suite) (n : Nat) : (S.serializeScalar n).length = 32 := by
  unfold Suite.serializeScalar; split <;> simp [leBytesOf]

theorem scalarNum_serialize (S : Suite) (n : Nat) : S.scalarNum (S.serializeScalar n) = n % 2 ^ 256 := by
  unfold Suite.scalarNum Suite.serializeScalar
  by_cases h : S.littleEndian <;> simp [h, beNat, leNat_leBytesOf']

theorem deserialize_serializeScalar (S : Suite) (n : Nat) (hn : n < S.order) (ho : S.order ≤ 2 ^ 256) :
    S.deserializeScalar (S.serializeScalar n) = some n := by
  unfold Suite.deserializeScalar
  rw [scalarNum_serialize, Nat.mod_eq_of_lt (by omega), serializeScalar_len]
  simp [hn]

theorem serializeScalar_scalarNum (S : Suite) {b : List U8} (hb : b.length = 32) :
    S.serializeScalar (S.scalarNum b) = b := by
  unfold Suite.serializeScalar Suite.scalarNum
  by_cases h : S.littleEndian
  · simp only [h, ↓reduceIte]; rw [← hb, leBytesOf_leNat']
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [beNat, ← hb, ← List.length_reverse, leBytesOf_leNat', List.reverse_reverse]

theorem serialize_of_deserializeScalar {S : Suite} {b : List U8} {z : Nat} (h : S.deserializeScalar b = some z) :
    S.serializeScalar z = b ∧ z < S.order := by
  unfold Suite.deserializeScalar at h
  split at h
  · rename_i hc; cases h; exact ⟨serializeScalar_scalarNum S hc.1, hc.2⟩
  · cases h

/-- Bytes a scalar was checked from decode again. -/
theorem from_bytes_expect (L : DecodeLawful inst S sid) (a : Std.Array U8 32#usize) (n : Nat)
    (ha : a.val = S.serializeScalar n) (hn : n < S.order) (msg : Str) :
    (do let o ← inst.scalar_from_bytes a; core.option.Option.expect o msg) ⦃ s => L.ScRep n s ⦄ := by
  have hd := deserialize_serializeScalar S n hn L.order_le
  apply WP.spec_bind (L.scalar_from_bytes a)
  intro o ho
  rw [ha, hd] at ho
  obtain ⟨s, rfl, hs⟩ := ho
  simpa [core.option.Option.expect] using hs

theorem scalar_spec (L : DecodeLawful inst S sid) (a : Std.Array U8 32#usize) (n : Nat)
    (ha : a.val = S.serializeScalar n) (hn : n < S.order) :
    high.frost.scalar inst a ⦃ s => L.ScRep n s ⦄ :=
  from_bytes_expect L a n ha hn _

theorem scalar_from_u16_spec (L : VssLawful inst S sid) (n : U16) :
    high.frost.scalar_from_u16 inst n ⦃ s => L.ScRep n.val s ⦄ := by
  have hn : n.val < 65536 := n.hBounds
  have ho := L.order_gt
  unfold high.frost.scalar_from_u16
  simp only [L.little_ok, bind_ok, lift]
  split
  · rename_i hle
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 32#usize 0#u8) { «end» := 2#usize }
      (by simp) as ⟨p, hs, hsl, hback⟩
    obtain ⟨s, back⟩ := p
    simp only at hs hsl hback ⊢
    have hb := core.num.U16.to_le_bytes.step_spec n
    simp only [lift, WP.spec_ok] at hb
    step with core.slice.Slice.copy_from_slice.step_spec _ s (core.num.U16.to_le_bytes n).to_slice
      (by simp [hsl, Slice.length]) as ⟨s2, hs2⟩
    apply from_bytes_expect L.toDecodeLawful _ n.val _ (by omega)
    rw [hback, hs2, Array.val_to_slice, hb, le16, Suite.serializeScalar, ite_eq_left hle, leBytesOf_small _ hn]
    simp [Array.repeat, List.setSlice!]
  · rename_i hle
    rw [scalar_len_eq]
    step as ⟨i, hi⟩
    step with index_mut_from_spec (Std.Array.repeat 32#usize 0#u8) i (by simp at hi ⊢; omega)
      as ⟨p, hsl, hback⟩
    obtain ⟨s, back⟩ := p
    simp only at hsl hback ⊢
    have hb := core.num.U16.to_be_bytes.step_spec n
    simp only [lift, WP.spec_ok] at hb
    have hi' : i.val = 30 := by simp at hi; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ s (core.num.U16.to_be_bytes n).to_slice
      (by simp [hsl, Slice.length, hi']) as ⟨s2, hs2⟩
    apply from_bytes_expect L.toDecodeLawful _ n.val _ (by omega)
    rw [hback s2 (by simp [Slice.length] at hs2 ⊢; simp [hs2, hi']), hs2, Array.val_to_slice, hb, be16',
      Suite.serializeScalar, ite_eq_right hle, leBytesOf_small _ hn, hi']
    simp [Array.repeat]

theorem add_spec (L : Lawful inst S sid) (a b : Nat) (sa sb : Sc) (ha : L.ScRep a sa) (hb : L.ScRep b sb) :
    high.frost.add inst sa sb ⦃ t => L.ScRep ((a + b) % S.order) t ⦄ := by
  unfold high.frost.add
  step with scalar_from_u16_spec L.toVssLawful 1#u16 as ⟨t, ht⟩
  step with L.mul_add a 1 b sa t sb ha ht hb as ⟨r, hr⟩
  simpa using hr

theorem mul_spec (L : VssLawful inst S sid) (a b : Nat) (sa sb : Sc) (ha : L.ScRep a sa) (hb : L.ScRep b sb) :
    high.frost.mul inst sa sb ⦃ t => L.ScRep (a * b % S.order) t ⦄ := by
  unfold high.frost.mul
  step with scalar_from_u16_spec L 0#u16 as ⟨t, ht⟩
  step with L.mul_add a b 0 sa sb t ha hb ht as ⟨r, hr⟩
  simpa using hr

/-! ## Elements -/

theorem serialize_inj (L : DecodeLawful inst S sid) {P Q : S.E} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : S.serialize P = S.serialize Q) : P = Q := by
  have h1 := L.deserialize_of_ne P hP
  rw [h, L.deserialize_of_ne Q hQ] at h1
  exact (Option.some.inj h1).symm

/-- `(order - c) % order` multiplies as `-c`. -/
theorem nsmul_neg (L : Lawful inst S sid) (c : Nat) (hc : c < S.order) (P : S.E) :
    ((S.order - c) % S.order) • P = -(c • P) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega)]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul, Nat.sub_add_cancel hc.le, L.order_nsmul]

theorem nsmul_ne_zero (L : VssLawful inst S sid) {P : S.E} (hP : P ≠ 0) {n : Nat} (hn : n % S.order ≠ 0) :
    n • P ≠ 0 := by
  have := Fact.mk L.order_prime
  have ho := addOrderOf_eq_prime (L.order_nsmul P) hP
  intro h
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho] at h
  exact hn (Nat.mod_eq_zero_of_dvd h)

theorem nsmul_mod (L : Lawful inst S sid) (n : Nat) (P : S.E) : (n % S.order) • P = n • P := by
  conv_rhs => rw [← Nat.mod_add_div n S.order]
  rw [add_nsmul, mul_nsmul, L.order_nsmul, nsmul_zero, add_zero]

theorem element_spec (L : VssLawful inst S sid) (P : S.E) (bytes : Slice U8) (hb : bytes.val = S.serialize P)
    (hP : P ≠ 0) :
    high.frost.element inst bytes ⦃ e => L.Rep P e ⦄ := by
  unfold high.frost.element
  step with L.element_from_checked P bytes hb hP as ⟨o, e, ho, he⟩
  subst ho
  simpa [core.option.Option.expect] using he

/-- `DeserializeElement`, refusing a wrong length, into a buffer of the
encoding. -/
theorem decode_element_spec (L : DecodeLawful inst S sid) (bytes : Slice U8) :
    high.frost.decode_element inst bytes ⦃ r =>
      if bytes.length = L.elementLen.val then
        match S.deserialize bytes.val with
        | some P => ∃ b, r = .Ok b ∧ Padded b (S.serialize P) ∧ P ≠ 0
        | none => r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  have hle := L.elementLen_le
  unfold high.frost.decode_element
  simp only [L.elementLen_ok, bind_ok]
  by_cases hl : bytes.length = L.elementLen.val
  · have hne : (bytes.len != L.elementLen) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hl)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hl]
    step with L.element_from_bytes bytes hl as ⟨o, ho⟩
    cases hd : S.deserialize bytes.val with
    | some P =>
      rw [hd] at ho; obtain ⟨e, rfl, he⟩ := ho
      obtain ⟨hs, hP⟩ := L.deserialize_serialize _ _ hd
      simp only
      have hz := zeroed_copy_padded 33#usize bytes (by have := hl; simp [Slice.length] at this ⊢; omega)
        (core.result.Result.Ok : high.frost.Bytes 33#usize → core.result.Result (high.frost.Bytes 33#usize) error.Error)
      apply WP.spec_mono hz
      rintro x ⟨b, rfl, hb⟩
      exact ⟨b, rfl, by rw [hs]; exact hb, hP⟩
    | none =>
      rw [hd] at ho; subst ho
      simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · have hne : (bytes.len != L.elementLen) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hl; rw [← Slice.len_val, h]
    simp [hne, hl, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-! ## Hashes -/

theorem hasher_spec (L : Lawful inst S sid) (tag : Slice U8) (ht : tag.length ≤ 3) :
    high.frost.hasher inst tag ⦃ h => L.Absorbed (S.contextString ++ tag.val) h ⦄ := by
  have hc := L.context_len
  unfold high.frost.hasher
  step with (Lawful.new L) as ⟨h0, h0a⟩
  simp only [L.context_ok, bind_ok]
  step with L.update [] h0 L.context h0a (by simp only [Slice.length, List.length_nil] at hc ⊢; omega)
    as ⟨h1, h1a⟩
  step with L.update _ h1 tag h1a (by simp only [Slice.length, List.nil_append] at hc ht ⊢; omega)
    as ⟨h2, h2a⟩
  simpa [L.context_val] using h2a

theorem digest_spec (L : Lawful inst S sid) (h : H) (m : List U8) (ha : L.Absorbed m h) (hm : m.length ≤ 2 ^ 34) :
    high.frost.digest inst h ⦃ d => Padded d (S.hash m) ⦄ := by
  have hol := L.output_le
  have hhl := L.hash_len m
  unfold high.frost.digest
  step with L.finish_into m h _ ha hm as ⟨out1, ho⟩
  simp only [L.output_ok, bind_ok]
  unfold high.frost.Bytes.zeroed
  simp only [bind_ok]
  step with as_mut_spec { bytes := Std.Array.repeat 64#usize 0#u8, len := L.outputLen } (by simp; omega)
    as ⟨s, back, hs, hback⟩
  step as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hs, hs1l]) as ⟨s2, hs2⟩
  rw [hs2]
  have hv : s1.val = S.hash m := by
    rw [hs1, ← ho]; simp [List.slice, Array.val_to_slice]
  obtain ⟨h1, h2⟩ := hback s1 (by rw [hs1l])
  refine ⟨by rw [h1, hhl], ?_⟩
  rw [h2, hv, hhl, show (Std.Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 from rfl,
    List.drop_replicate]
  rfl

/-- `H2(R || PK || message)`. -/
theorem challenge_spec (L : Lawful inst S sid) (R P : S.E) (gc : high.frost.Bytes 33#usize)
    (hgc : Padded gc (S.serialize R)) (pk : high.frost.PublicKey) (hpk : Padded pk.bytes (S.serialize P))
    (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.challenge inst gc pk msg ⦃ r => ∃ c, r = .Ok c ∧ L.ScRep (S.challenge R P msg.val) c ⦄ := by
  have hle := L.elementLen_le
  have hR := L.serialize_len R
  have hP := L.serialize_len P
  unfold high.frost.challenge high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step with as_ref_spec gc _ (padded_holds hgc (by simp; omega)) as ⟨s, hs⟩
  step with as_ref_spec pk.bytes _ (padded_holds hpk (by simp; omega)) as ⟨s1, hs1⟩
  step with L.hash_challenge (Std.Array.make 3#usize [s, s1, msg])
    (by simp [hs, hs1, Slice.length] at hm ⊢; omega) as ⟨r, c, hr, hc⟩
  refine ⟨c, hr, ?_⟩
  simpa [hs, hs1, Suite.challenge] using hc

/-- `z * G - c * public == r`. -/
theorem check_equation_spec (L : Lawful inst S sid) (z c : Nat) (sz sc : Sc) (hz : L.ScRep z sz)
    (hc : L.ScRep c sc) (P R : S.E) (eP eR : E) (hP : L.Rep P eP) (hP0 : P ≠ 0) (hR : L.Rep R eR)
    (hR0 : R ≠ 0) :
    high.frost.check_equation inst sz eP sc eR ⦃ r =>
      (z • S.generator = R + c • P → r = .Ok ()) ∧ (z • S.generator ≠ R + c • P → r = .Err .BadSignature) ⦄ := by
  have hco := L.scRep_lt c sc hc
  unfold high.frost.check_equation
  step with L.neg c sc hc as ⟨t, ht⟩
  step with L.public_mul_base_add z P eP _ sz t hP hP0 hz ht as ⟨o, ho1, ho2⟩
  rw [nsmul_neg L c hco] at ho1 ho2
  have hiff : z • S.generator = R + c • P ↔ z • S.generator + -(c • P) = R := by
    constructor
    · intro h; rw [h]; abel
    · intro h; rw [← h]; abel
  by_cases h0 : z • S.generator + -(c • P) = 0
  · rw [ho1 h0]
    have : ¬ z • S.generator = R + c • P := by rw [hiff, h0]; exact fun h => hR0 h.symm
    simp [this, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨e', rfl, he'⟩ := ho2 h0
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with L.element_to_bytes _ e' he' as ⟨b, hb⟩
    step with L.element_to_bytes R eR hR as ⟨b1, hb1⟩
    step with padded_eq hb hb1 (by rw [L.serialize_len, L.serialize_len]) as ⟨r, hr⟩
    subst hr
    have hd : S.serialize (z • S.generator + -(c • P)) = S.serialize R ↔ z • S.generator = R + c • P := by
      rw [hiff]
      exact ⟨serialize_inj L.toDecodeLawful h0 hR0, fun h => by rw [h]⟩
    by_cases he : z • S.generator = R + c • P
    · simp [he]
    · simp [he, mt hd.mp he]

/-! ## Verification -/

/-- `<&[T; N]>::try_from(&[T])`. -/
theorem try_from_shared_spec' {T : Type} (N : Usize) (s : Slice T) :
    core.array.TryFromSharedArraySlice.try_from N s ⦃ r =>
      if s.length = N.val then ∃ a, r = .Ok a ∧ a.val = s.val else ∃ e, r = .Err e ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hl : s.len = N ↔ s.length = N.val := by
    rw [← Slice.len_val]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  by_cases h : s.len = N
  · simp [h, hl.mp h]
  · simp [h, mt hl.mpr h]

/-- The bytes of a signature `(R, z)` that verifies `msg` under `P`. -/
def SigOk (S : Suite) (msg sig : List U8) (P : S.E) : Prop :=
  ∃ R z, sig = S.signature R z ∧ R ≠ 0 ∧ z < S.order ∧ S.verify msg R z P

theorem sigOk_decode (L : Lawful inst S sid) {msg sig : List U8} {P : S.E} (h : SigOk S msg sig P) :
    ∃ R z, sig.length = L.elementLen.val + 32 ∧ S.deserialize (sig.take L.elementLen.val) = some R ∧
      S.deserializeScalar (sig.drop L.elementLen.val) = some z ∧ S.verify msg R z P := by
  obtain ⟨R, z, rfl, hR, hz, hv⟩ := h
  have hl := L.serialize_len R
  refine ⟨R, z, by simp [Suite.signature, hl, serializeScalar_len], ?_, ?_, hv⟩
  · rw [Suite.signature, ← hl, List.take_left]; exact L.deserialize_of_ne R hR
  · rw [Suite.signature, ← hl, List.drop_left]; exact deserialize_serializeScalar S z hz L.order_le

theorem deserializeScalar_lt {S : Suite} {b : List U8} {z : Nat} (h : S.deserializeScalar b = some z) :
    z < S.order := by
  unfold Suite.deserializeScalar at h
  split at h
  · rename_i hc; cases h; exact hc.2
  · cases h

/-- Appendix B's `prime_order_verify` of a signature's bytes. -/
theorem verify_prime_order_spec (L : Lawful inst S sid) (P : S.E) (pk : high.frost.PublicKey)
    (hpk : Padded pk.bytes (S.serialize P)) (hP : P ≠ 0) (msg sig : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.PublicKey.verify_prime_order inst pk msg sig ⦃ r =>
      (SigOk S msg.val sig.val P → r = .Ok ()) ∧ (¬ SigOk S msg.val sig.val P → r = .Err .BadSignature) ⦄ := by
  have hle := L.elementLen_le
  have hPl := L.serialize_len P
  unfold high.frost.PublicKey.verify_prime_order
  simp only [L.elementLen_ok, bind_ok, core.slice.Slice.split_at_checked]
  by_cases hl1 : L.elementLen.val ≤ sig.length
  · simp only [hl1, ↓reduceIte, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with try_from_shared_spec' 32#usize _ as ⟨r2, hr2⟩
    by_cases hl2 : sig.length = L.elementLen.val + 32
    · rw [ite_eq_left (by simp [Slice.length] at hl2 ⊢; omega)] at hr2
      obtain ⟨a, rfl, ha⟩ := hr2
      simp only [core.result.Result.map_err, bind_ok]
      step with L.element_from_bytes (Slice.from (sig.val.take L.elementLen.val)
        (by have := sig.property; simp only [List.length_take]; omega)) (by simp [Slice.length] at hl1 ⊢; omega)
        as ⟨o1, ho1⟩
      simp only [Slice.from_val] at ho1 ha
      cases hd : S.deserialize (sig.val.take L.elementLen.val) with
      | none =>
        rw [hd] at ho1; subst ho1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        intro h
        obtain ⟨R, z, _, hR, _⟩ := sigOk_decode L h
        rw [hd] at hR; cases hR
      | some R =>
        rw [hd] at ho1; obtain ⟨e, rfl, he⟩ := ho1
        obtain ⟨hRs, hR0⟩ := L.deserialize_serialize _ _ hd
        simp only [bind_ok]
        step with L.scalar_from_bytes a as ⟨o2, ho2⟩
        rw [ha] at ho2
        cases hdz : S.deserializeScalar (sig.val.drop L.elementLen.val) with
        | none =>
          rw [hdz] at ho2; subst ho2
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          intro h
          obtain ⟨R, z, _, _, hz, _⟩ := sigOk_decode L h
          rw [hdz] at hz; cases hz
        | some z =>
          rw [hdz] at ho2; obtain ⟨sz, rfl, hsz⟩ := ho2
          simp only [bind_ok]
          step with L.element_to_bytes R e he as ⟨b, hb⟩
          step with challenge_spec L R P b hb pk hpk msg hm as ⟨r6, c, hr6, hc⟩
          subst hr6
          simp only [bind_ok]
          unfold high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
          step with as_ref_spec pk.bytes _ (padded_holds hpk (by simp; omega)) as ⟨s, hs⟩
          step with element_spec L.toVssLawful P s hs hP as ⟨t, ht⟩
          step with check_equation_spec L z _ sz c hsz hc P R t e ht hP he hR0 as ⟨r, hr1, hr2⟩
          have hiff : SigOk S msg.val sig.val P ↔ z • S.generator = R + S.challenge R P msg.val • P := by
            constructor
            · intro h
              obtain ⟨R', z', _, hR', hz', hv⟩ := sigOk_decode L h
              rw [hd] at hR'; rw [hdz] at hz'
              cases hR'; cases hz'
              exact hv
            · intro h
              refine ⟨R, z, ?_, hR0, deserializeScalar_lt hdz, h⟩
              have hzs := (serialize_of_deserializeScalar hdz).1
              rw [Suite.signature, hRs, hzs, List.take_append_drop]
          exact ⟨fun h => hr1 (hiff.mp h), fun h => hr2 (mt hiff.mpr h)⟩
    · rw [ite_eq_right (by simp [Slice.length] at hl2 ⊢; omega)] at hr2
      obtain ⟨err, rfl⟩ := hr2
      simp [core.result.Result.map_err, high.frost.PublicKey.verify_prime_order.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      intro h
      obtain ⟨R, z, hl, _⟩ := sigOk_decode L h
      exact absurd hl hl2
  · simp only [hl1, ↓reduceIte, core.option.Option.ok_or, bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro h
    obtain ⟨R, z, hl, _⟩ := sigOk_decode L h
    simp [Slice.length] at hl1; omega

/-! ## Keys and the VSS commitment -/

/-- `v` is the VSS commitment `Cs`: 2 to `2^16 - 1` elements, none the
identity, the first the group public key. -/
def VssRep (S : Suite) (sid : high.frost.SuiteId) (Cs : List S.E) (v : high.frost.VssCommitment) : Prop :=
  v.suite = sid ∧ v.bytes.val = (Cs.map S.serialize).flatten ∧ (∀ C ∈ Cs, C ≠ 0) ∧
    2 ≤ Cs.length ∧ Cs.length < 2 ^ 16 ∧ v.min_signers.val = Cs.length ∧ PkRep S sid (Cs.headD 0) v.public_key

theorem flatten_serialize_length (L : DecodeLawful inst S sid) (Cs : List S.E) :
    (Cs.map S.serialize).flatten.length = Cs.length * L.elementLen.val := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [L.serialize_len, Nat.succ_mul] at ih ⊢; omega

theorem from_checked_spec (L : DecodeLawful inst S sid) (Cs : List S.E) (bytes : alloc.vec.Vec U8)
    (hb : bytes.val = (Cs.map S.serialize).flatten) (hCs : ∀ C ∈ Cs, C ≠ 0) (hl : 2 ≤ Cs.length)
    (hl2 : Cs.length < 2 ^ 16) (m : U16) (hm : m.val = Cs.length) :
    high.frost.VssCommitment.from_checked inst bytes m ⦃ v => VssRep S sid Cs v ⦄ := by
  have hle := L.elementLen_le
  obtain ⟨C0, Cr, rfl⟩ : ∃ C0 Cr, Cs = C0 :: Cr := ⟨Cs.head (by rintro rfl; simp at hl), Cs.tail, by simp⟩
  have hC0 := L.serialize_len C0
  have hbl : L.elementLen.val ≤ (alloc.vec.Vec.deref bytes).length := by
    simp [alloc.vec.Vec.deref, Slice.length, hb, hC0]
  unfold high.frost.VssCommitment.from_checked high.frost.Bytes.zeroed
  simp only [L.elementLen_ok, bind_ok, core.slice.Slice.split_at_checked, hbl, ↓reduceIte,
    core.option.Option.expect, ofOption]
  step with as_mut_spec { bytes := Std.Array.repeat 33#usize 0#u8, len := L.elementLen } (by simp; omega)
    as ⟨s1, back, hs1, hback⟩
  have htake : (bytes.val.take L.elementLen.val) = S.serialize C0 := by
    rw [hb, List.map_cons, List.flatten_cons, ← hC0, List.take_left]
  step with core.slice.Slice.copy_from_slice.step_spec _ s1
    (Slice.from ((alloc.vec.Vec.deref bytes).val.take L.elementLen.val)
      (by have := (alloc.vec.Vec.deref bytes).property; simp only [List.length_take]; omega))
    (by simp [hs1, Slice.length] at hbl ⊢; omega) as ⟨s2, hs2⟩
  simp only [L.suite_ok, bind_ok, WP.spec_ok]
  obtain ⟨h1, h2⟩ := hback s2 (by rw [hs2]; simp [Slice.length] at hbl ⊢; omega)
  simp only [VssRep, PkRep, List.headD_cons]
  refine ⟨trivial, hb, hCs, hl, hl2, hm, trivial, ⟨by rw [h1, hC0], ?_⟩, hCs C0 (by simp)⟩
  rw [h2, hs2]
  simp only [Slice.from_val, alloc.vec.Vec.deref]
  rw [htake, hC0, repeat_drop]

theorem forall₂_take_succ {α β : Type _} {R : α → β → Prop} {l : List α} {xs : List β} {j : Nat}
    (h : List.Forall₂ R (l.take j) xs) (hj : j < l.length) {y : β} (hy : R l[j] y) :
    List.Forall₂ R (l.take (j + 1)) (xs ++ [y]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  exact List.rel_append h (by simpa using hy)

theorem foldl_sum {α A : Type _} [AddCommMonoid A] (f : α → A) : ∀ (l : List α) (M : A),
    l.foldl (fun M pn => f pn + M) M = M + (l.map f).sum
  | [], M => by simp
  | x :: xs, M => by
    rw [List.foldl_cons, foldl_sum f xs, List.map_cons, List.sum_cons]
    abel

/-- The powers `x^j` of the public share's sum. -/
def powers (S : Suite) (x n : Nat) : List Nat := (List.range n).map fun j => x ^ j % S.order

theorem publicShare_eq (S : Suite) (Cs : List S.E) (x : Nat) :
    (Cs.zip (powers S x Cs.length)).foldl (fun M pn => pn.2 • pn.1 + M) 0 = S.publicShare Cs x := by
  have hm : (Cs.zip (powers S x Cs.length)).map (fun pn => (pn.2 • pn.1 : S.E)) =
      Cs.mapIdx fun j C => (x ^ j % S.order) • C := by
    apply List.ext_getElem (by simp [powers])
    intro j h1 h2
    simp [powers]
  rw [foldl_sum (fun pn : S.E × Nat => pn.2 • pn.1), hm, zero_add, Suite.publicShare]

theorem flatten_drop (S : Suite) (Cs : List S.E) (j : Nat) (hj : j < Cs.length) :
    ((Cs.drop j).map S.serialize).flatten =
      S.serialize Cs[j] ++ ((Cs.drop (j + 1)).map S.serialize).flatten := by
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.flatten_cons]

/-- The public share loop's state after the first `j` coefficients. -/
def ShareInv (L : VssLawful inst S sid) (Cs : List S.E) (x : Nat) :
    Sc × alloc.vec.Vec E × alloc.vec.Vec Sc × Slice U8 → Prop
  | (power, points, pows, rest) => ∃ j ≤ Cs.length, rest.val = ((Cs.drop j).map S.serialize).flatten ∧
      L.ScRep (x ^ j % S.order) power ∧ List.Forall₂ L.Rep (Cs.take j) points.val ∧
      List.Forall₂ L.ScRep (powers S x j) pows.val

theorem public_share_loop_spec (L : VssLawful inst S sid) (Cs : List S.E) (hCs : ∀ C ∈ Cs, C ≠ 0)
    (hl : Cs.length < 2 ^ 16) (x : Nat) (sx : Sc) (hx : L.ScRep x sx)
    (power : Sc) (points : alloc.vec.Vec E) (pows : alloc.vec.Vec Sc) (rest : Slice U8)
    (hinv : ShareInv L Cs x (power, points, pows, rest)) :
    high.frost.VssCommitment.public_share_loop inst sx power points pows rest ⦃ r =>
      List.Forall₂ L.Rep Cs r.1.val ∧ List.Forall₂ L.ScRep (powers S x Cs.length) r.2.val ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.frost.VssCommitment.public_share_loop
  apply loop.spec_decr_nat (fun st => st.2.2.2.length) (ShareInv L Cs x)
  · rintro ⟨power, points, pows, rest⟩ ⟨j, hj, hrest, hp, hpts, hpws⟩
    unfold high.frost.VssCommitment.public_share_loop.body
    simp only [L.elementLen_ok, bind_ok, core.slice.Slice.split_at_checked]
    by_cases hlt : j < Cs.length
    · have hrj := flatten_drop S Cs j hlt
      have hsl := L.serialize_len Cs[j]
      have hrl : L.elementLen.val ≤ rest.length := by
        simp only [Slice.length, hrest, hrj, List.length_append, hsl]; omega
      simp only [hrl, ↓reduceIte]
      step with mul_spec L _ _ power sx hp hx as ⟨next, hnext⟩
      have hcoef : (Slice.from (rest.val.take L.elementLen.val)
          (by have := rest.property; simp only [List.length_take]; omega)).val = S.serialize Cs[j] := by
        simp only [Slice.from_val, hrest, hrj, ← hsl, List.take_left]
      step with element_spec L Cs[j] _ hcoef (hCs _ (List.getElem_mem hlt)) as ⟨t, ht⟩
      have hptl : points.val.length = j := by rw [← hpts.length_eq]; simp; omega
      have hpwl : pows.val.length = j := by rw [← hpws.length_eq]; simp [powers]
      step with alloc.vec.Vec.push_spec points t (by rw [hptl]; scalar_tac) as ⟨points1, hp1⟩
      step with alloc.vec.Vec.push_spec pows power (by rw [hpwl]; scalar_tac) as ⟨pows1, hpw1⟩
      refine ⟨⟨j + 1, hlt, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Slice.from_val, hrest, hrj, ← hsl, List.drop_left]
      · rw [Nat.mod_mul_mod, ← pow_succ] at hnext; exact hnext
      · rw [hp1]; exact forall₂_take_succ hpts hlt ht
      · rw [hpw1, powers, List.range_succ, List.map_append]; exact List.rel_append hpws (by simpa using hp)
      · simp only [Slice.length, Slice.from_val, List.length_drop] at hrl ⊢; omega
    · have hjl : j = Cs.length := by omega
      subst hjl
      have hrl : ¬ L.elementLen.val ≤ rest.length := by
        simp only [Slice.length, hrest, List.drop_length, List.map_nil, List.flatten_nil, List.length_nil]; omega
      simp only [hrl, ↓reduceIte, bind_ok, WP.spec_ok]
      rw [List.take_length] at hpts
      exact ⟨hpts, hpws⟩
  · exact hinv

/-- `S_i'`, the public key share of `identifier` that the commitment gives,
or `None` at the identity. -/
theorem public_share_spec (L : VssLawful inst S sid) (Cs : List S.E) (v : high.frost.VssCommitment)
    (hv : VssRep S sid Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep S sid i id) :
    high.frost.VssCommitment.public_share inst v id ⦃ o =>
      (S.publicShare Cs i = 0 → o = none) ∧
      (S.publicShare Cs i ≠ 0 → ∃ e, o = some e ∧ L.Rep (S.publicShare Cs i) e) ⦄ := by
  obtain ⟨-, hb, hCs, hl, hl2, hm, -⟩ := hv
  obtain ⟨-, hidb, -, hio⟩ := hid
  unfold high.frost.VssCommitment.public_share high.frost.Identifier.scalar
  step with scalar_spec L.toDecodeLawful id.bytes i hidb hio as ⟨sx, hx⟩
  step with scalar_from_u16_spec L 1#u16 as ⟨power, hp⟩
  simp only [lift, bind_ok, alloc.vec.Vec.deref]
  step with public_share_loop_spec L Cs hCs hl2 i sx hx power
    (alloc.vec.Vec.with_capacity E (core.convert.num.FromUsizeU16.from v.min_signers))
    (alloc.vec.Vec.with_capacity Sc (core.convert.num.FromUsizeU16.from v.min_signers))
    (Slice.from v.bytes.val v.bytes.property)
    ⟨0, by omega, by simp [hb], by simpa [Nat.mod_eq_of_lt (show 1 < S.order by have := L.order_gt; omega)] using hp,
      by simp [alloc.vec.Vec.with_capacity], by simp [powers, alloc.vec.Vec.with_capacity]⟩ as ⟨points1, pows1, hpts, hpws⟩
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref, bind_ok]
  have hlen : points1.val.length = pows1.val.length := by
    rw [← hpts.length_eq, ← hpws.length_eq]; simp [powers]
  have hy : publicSum.Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc))
      ⟨⟨Slice.from points1.val points1.property, 0⟩, ⟨Slice.from pows1.val pows1.property, 0⟩⟩
      (points1.val.zip pows1.val) := by
    simpa using rind.yields_zip_slice (Slice.from points1.val points1.property)
      (Slice.from pows1.val pows1.property) (by simpa using hlen) 0
  step with L.public_mul_sum (core.iter.traits.collect.IntoIterator.Blanket
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc)))
    _ _ rfl _ hy (Cs.zip (powers S i Cs.length)) (forall₂_zip_zip hpts hpws)
    (fun pn hpn => hCs _ (List.of_mem_zip hpn).1) as ⟨o, ho1, ho2⟩
  rw [publicShare_eq] at ho1 ho2
  exact ⟨ho1, ho2⟩

theorem contains_usize (lo hi x : Usize) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ⟨lo, hi, false⟩ x = ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  by_cases h1 : lo.val ≤ x.val <;>
    simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, h1]

/-- The `k`th of a concatenation of encodings. -/
theorem chunk_flatten (L : DecodeLawful inst S sid) : ∀ (Cs : List S.E) (k : Nat) (_ : k < Cs.length),
    ((Cs.map S.serialize).flatten.drop (k * L.elementLen.val)).take L.elementLen.val = S.serialize Cs[k]
  | [], _, h => by simp at h
  | C :: Cs, 0, _ => by simp [← L.serialize_len C]
  | C :: Cs, k + 1, h => by
    have hC := L.serialize_len C
    rw [List.map_cons, List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hC, List.drop_left, hC,
      chunk_flatten L Cs k (by simp at h; omega)]
    rfl

/-- Bytes that encode a VSS commitment: 2 to `2^16 - 1` elements, none the
identity. -/
def VssOk (S : Suite) (bytes : List U8) : Prop :=
  ∃ Cs : List S.E, bytes = (Cs.map S.serialize).flatten ∧ (∀ C ∈ Cs, C ≠ 0) ∧ 2 ≤ Cs.length ∧ Cs.length < 2 ^ 16

/-- The load loop's state after the first `k` coefficients. -/
def LoadInv (L : DecodeLawful inst S sid) (bytes : Slice U8) (count : Nat) (rest : Slice U8) : Prop :=
  ∃ k ≤ count, rest.val = bytes.val.drop (k * L.elementLen.val) ∧ ∃ Ps : List S.E, Ps.length = k ∧
    (∀ P ∈ Ps, P ≠ 0) ∧ bytes.val.take (k * L.elementLen.val) = (Ps.map S.serialize).flatten

theorem vssOk_length (L : DecodeLawful inst S sid) {bytes : List U8} {count : Nat}
    (hc : bytes.length = count * L.elementLen.val) {Cs : List S.E} (hb : bytes = (Cs.map S.serialize).flatten) :
    Cs.length = count := by
  have hn0 := L.elementLen_pos
  rw [hb, flatten_serialize_length L] at hc
  exact Nat.eq_of_mul_eq_mul_right hn0 hc

theorem load_loop_spec (L : DecodeLawful inst S sid) (bytes : Slice U8) (count : Usize)
    (hc : bytes.length = count.val * L.elementLen.val) (h2 : 2 ≤ count.val) (h16 : count.val < 2 ^ 16)
    (rest : Slice U8) (hinv : LoadInv L bytes count.val rest) :
    high.frost.VssCommitment.load_loop inst L.elementLen bytes count rest ⦃ r =>
      (VssOk S bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep S sid Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.frost.VssCommitment.load_loop
  apply loop.spec_decr_nat (fun rest => rest.length) (LoadInv L bytes count.val)
  · rintro rest ⟨k, hk, hrest, Ps, hPl, hPs, hPb⟩
    unfold high.frost.VssCommitment.load_loop.body
    simp only [core.slice.Slice.split_at_checked]
    by_cases hlt : k < count.val
    · have hrl : L.elementLen.val ≤ rest.length := by
        simp only [Slice.length, hrest, List.length_drop] at hc ⊢
        rw [hc, show count.val * L.elementLen.val - k * L.elementLen.val = (count.val - k) * L.elementLen.val by
          rw [Nat.sub_mul]]
        exact Nat.le_mul_of_pos_left _ (by omega)
      simp only [hrl, ↓reduceIte, bind_ok]
      step with decode_element_spec L _ as ⟨r, hr⟩
      have hel : (Slice.from (rest.val.take L.elementLen.val)
          (by have := rest.property; simp only [List.length_take]; omega)).length = L.elementLen.val := by
        simp [Slice.length]; omega
      rw [ite_eq_left hel] at hr
      simp only [Slice.from_val, hrest] at hr
      cases hd : S.deserialize ((bytes.val.drop (k * L.elementLen.val)).take L.elementLen.val) with
      | some P =>
        rw [hd] at hr; obtain ⟨b, rfl, -, hP0⟩ := hr
        obtain ⟨hs, -⟩ := L.deserialize_serialize _ _ hd
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        refine ⟨⟨k + 1, hlt, ?_, Ps ++ [P], by simp [hPl], ?_, ?_⟩, ?_⟩
        · simp only [Slice.from_val, hrest, List.drop_drop]; congr 1; ring
        · intro Q hQ; rcases List.mem_append.mp hQ with h | h
          · exact hPs Q h
          · simp at h; rw [h]; exact hP0
        · rw [Nat.succ_mul, List.take_add, hPb, List.map_append, List.flatten_append, ← hs]; simp
        · simp only [Slice.length, Slice.from_val, List.length_drop] at hrl ⊢; omega
      | none =>
        rw [hd] at hr; subst hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        rintro ⟨Cs, hb, hCs, -, -⟩
        have hCl := vssOk_length L hc hb
        rw [hb, chunk_flatten L Cs k (by omega), L.deserialize_of_ne _ (hCs _ (List.getElem_mem _))] at hd
        cases hd
    · have hkc : k = count.val := by omega
      subst hkc
      have hrl : ¬ L.elementLen.val ≤ rest.length := by
        simp only [Slice.length, hrest, List.length_drop] at hc ⊢; omega
      have hbP : bytes.val = (Ps.map S.serialize).flatten := by
        rw [← hPb, List.take_of_length_le (by simp only [Slice.length] at hc; omega)]
      simp only [hrl, ↓reduceIte, bind_ok]
      step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (fun x _ => rfl) as ⟨v, hv⟩
      simp only [lift, bind_ok]
      step with from_checked_spec L Ps v (by rw [show v.val = v.slice.val from rfl, ← hv]; exact hbP) hPs (by omega) (by omega)
        (UScalar.cast .U16 count) (by rw [UScalar.cast_val_eq]; simp; omega) as ⟨vc, hvc⟩
      have hok : VssOk S bytes.val := ⟨Ps, hbP, hPs, by omega, by omega⟩
      refine ⟨fun _ => ⟨vc, Ps, rfl, hvc, ?_⟩, fun h => absurd hok h⟩
      rw [hvc.2.1, hbP]
  · exact hinv

/-- `VssCommitment::new` on the group: 2 to `2^16 - 1` elements, none the
identity. -/
theorem load_spec (L : DecodeLawful inst S sid) (bytes : Slice U8) :
    high.frost.VssCommitment.load inst bytes ⦃ r =>
      (VssOk S bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep S sid Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.frost.VssCommitment.load
  simp only [L.elementLen_ok, bind_ok]
  step as ⟨count, hcount⟩
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok, Slice.len_val]
  by_cases hm : bytes.length % L.elementLen.val = 0
  · have hc : bytes.length = count.val * L.elementLen.val := by
      rw [hcount, Slice.len_val, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)]
    have hmax : core.convert.num.FromUsizeU16.from core.num.U16.MAX = 65535#usize :=
      UScalar.eq_of_val_eq (by rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl)
    simp only [hm, beq_self_eq_true, ↓reduceIte, lift, hmax, bind_ok, core.ops.range.RangeInclusive.new,
      contains_usize]
    by_cases hr : 2 ≤ count.val ∧ count.val ≤ 65535
    · simp only [show (2#usize).val = 2 from rfl, show (65535#usize).val = 65535 from rfl, hr]
      exact load_loop_spec L bytes count hc hr.1 (by omega) bytes ⟨0, by omega, by simp, [], rfl, by simp, by simp⟩
    · simp only [show (2#usize).val = 2 from rfl, show (65535#usize).val = 65535 from rfl, hr, decide_false,
        Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨fun ⟨Cs, hb, _, h1, h2⟩ => ?_, fun _ => ⟨_, rfl⟩⟩
      have := vssOk_length L hc hb
      omega
  · have hm' : (bytes.length % L.elementLen.val == 0) = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨fun ⟨Cs, hb, _⟩ => ?_, fun _ => ⟨_, rfl⟩⟩
    exfalso; apply hm
    rw [Slice.length, hb, flatten_serialize_length L, Nat.mul_mod_left]

/-! ## The trusted dealer -/

/-- `s` is participant `i`'s share `sk` of the group key `P`, of a
threshold `t`. -/
def ShareRep (S : Suite) (sid : high.frost.SuiteId) (i sk : Nat) (P : S.E) (t : Nat)
    (s : high.frost.SigningShare) : Prop :=
  s.suite = sid ∧ IdRep S sid i s.identifier ∧ s.secret.val = S.serializeScalar sk ∧ sk < S.order ∧
    PkRep S sid P s.public_key ∧ s.min_signers.val = t

theorem from_u16_spec (L : Lawful inst S sid) (n : U16) (hn : 0 < n.val) :
    high.frost.Identifier.from_u16 inst n ⦃ id => IdRep S sid n.val id ⦄ := by
  have h65 : n.val < 65536 := n.hBounds
  have hlt : n.val < S.order := by have := L.order_gt; omega
  unfold high.frost.Identifier.from_u16
  simp only [L.suite_ok, bind_ok]
  step with scalar_from_u16_spec L.toVssLawful n as ⟨t, ht⟩
  step with L.scalar_to_bytes _ t ht as ⟨a, ha⟩
  exact ⟨rfl, ha, hn, hlt⟩

/-- The commitment loop's state after the first `k` coefficients. -/
def CommitInv (S : Suite) (ns : List Nat) (coeffs : Slice Sc) :
    core.slice.iter.Iter Sc × alloc.vec.Vec U8 → Prop
  | (it, v) => ∃ k ≤ ns.length, it = ⟨coeffs, k⟩ ∧
      v.val = ((ns.take k).map fun n => S.serialize (n • S.generator)).flatten

theorem deal_commit_loop_spec (L : Lawful inst S sid) (ns : List Nat) (coeffs : Slice Sc)
    (hF : List.Forall₂ L.ScRep ns coeffs.val) (hne : ∀ n ∈ ns, n ≠ 0) (hl : ns.length < 2 ^ 16)
    (it : core.slice.iter.Iter Sc) (v : alloc.vec.Vec U8) (hinv : CommitInv S ns coeffs (it, v)) :
    high.frost.deal_with_loop0 inst it v ⦃ r =>
      r.val = ((ns.map (· • S.generator)).map S.serialize).flatten ⦄ := by
  have hle := L.elementLen_le
  have hcl : coeffs.val.length = ns.length := hF.length_eq.symm
  unfold high.frost.deal_with_loop0
  apply loop.spec_decr_nat (fun st => ns.length - st.1.i) (CommitInv S ns coeffs)
  · rintro ⟨it, v⟩ ⟨k, hk, rfl, hv⟩
    unfold high.frost.deal_with_loop0.body
    simp only
    by_cases hlt : k < ns.length
    · rw [rind.slice_next_some _ (by simp only; omega), bind_ok]
      simp only
      have hck : L.ScRep ns[k] coeffs.val[k] := hF.get (by omega) (by omega)
      step with L.mul_base _ _ hck (hne _ (List.getElem_mem hlt)) as ⟨t, ht⟩
      step with L.element_to_bytes _ t ht as ⟨b, hb⟩
      simp only [low.ct.into_public, bind_ok]
      have hsl := L.serialize_len (ns[k] • S.generator)
      step with as_ref_spec b _ (padded_holds hb (by simp; omega)) as ⟨s1, hs1⟩
      have hvl : v.val.length = k * L.elementLen.val := by
        have := flatten_serialize_length L.toDecodeLawful ((ns.take k).map (· • S.generator))
        simp only [List.map_map, Function.comp_def, List.length_map, List.length_take] at this
        rw [hv, this, Nat.min_eq_left hk]
      have hext : v.val.length + s1.val.length ≤ 2 ^ 16 * 33 := by
        rw [hvl, hs1, hsl]; nlinarith
      step with extend_u8_spec v s1 (by scalar_tac) as ⟨v1, hv1⟩
      refine ⟨⟨k + 1, hlt, rfl, ?_⟩, by omega⟩
      rw [hv1, hv, hs1, show ns.take (k + 1) = ns.take k ++ [ns[k]] by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl,
        List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    · have hkl : k = ns.length := by omega
      subst hkl
      rw [rind.slice_next_none _ (by simp only; omega), bind_ok]
      refine (WP.spec_ok _).2 ?_
      show v.val = _
      rw [hv, List.take_length, List.map_map]
      rfl
  · exact hinv

/-- The Horner loop's state after the last `ns.length - k` coefficients. -/
def HornerInv (L : Lawful inst S sid) (ns : List Nat) (coeffs : Slice Sc) (x : Nat) :
    core.iter.adapters.rev.Rev (core.slice.iter.Iter Sc) × Sc → Prop
  | (it, secret) => ∃ k ≤ ns.length, it.iter.slice.val = coeffs.val.take k ∧ it.iter.i = 0 ∧
      L.ScRep (S.polynomialEvaluate x (ns.drop k)) secret

theorem horner_loop_spec (L : Lawful inst S sid) (ns : List Nat) (coeffs : Slice Sc)
    (hF : List.Forall₂ L.ScRep ns coeffs.val) (x : Nat) (sx : Sc) (hx : L.ScRep x sx)
    (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter Sc)) (secret : Sc)
    (hinv : HornerInv L ns coeffs x (it, secret)) :
    high.frost.deal_with_loop1_loop0 inst it sx secret ⦃ r => L.ScRep (S.polynomialEvaluate x ns) r ⦄ := by
  have hcl : coeffs.val.length = ns.length := hF.length_eq.symm
  unfold high.frost.deal_with_loop1_loop0
  apply loop.spec_decr_nat (fun st => st.1.iter.slice.val.length) (HornerInv L ns coeffs x)
  · rintro ⟨⟨⟨sl, i⟩⟩, secret⟩ ⟨k, hk, hsl, hi, hs⟩
    simp only at hsl hi
    subst hi
    unfold high.frost.deal_with_loop1_loop0.body
    simp only
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back]
    by_cases hk0 : 0 < k
    · have hlen : 0 < sl.val.length := by rw [hsl]; simp; omega
      simp only [hlen, ↓reduceDIte, bind_ok]
      have hck : L.ScRep ns[k - 1] coeffs.val[k - 1] := hF.get (by omega) (by omega)
      have hget : sl[sl.val.length - 1]'(by omega) = coeffs.val[k - 1] := by
        rw [Slice.getElem_Nat_eq _ _ (by omega), List.getElem_of_eq hsl, List.getElem_take]
        congr 1
        rw [hsl, List.length_take]; omega
      rw [hget]
      step with L.mul_add _ _ _ secret sx _ hs hx hck as ⟨s1, hs1⟩
      refine ⟨⟨k - 1, by omega, ?_, rfl, ?_⟩, ?_⟩
      · simp only [Slice.from_val, hsl, List.take_take, List.length_take]; congr 1; omega
      · rw [show ns.drop (k - 1) = ns[k - 1] :: ns.drop k by rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega]
        simpa [Suite.polynomialEvaluate] using hs1
      · simp [hsl]; omega
    · have hkz : k = 0 := by omega
      subst hkz
      have hlen : ¬ 0 < sl.val.length := by rw [hsl]; simp
      simp only [hlen, ↓reduceDIte]
      simpa using hs
  · exact hinv

/-- The dealer's shares of the identifiers below `k`. -/
def dealt (S : Suite) (ns : List Nat) (k : Nat) : List (Nat × Nat) :=
  (List.range k).map fun j => (j + 1, S.polynomialEvaluate (j + 1) ns)

/-- The share loop's state: the shares of the identifiers it has passed. -/
def DealInv (S : Suite) (sid : high.frost.SuiteId) (ns : List Nat) (P : S.E) (maxS : U16) :
    core.ops.range.RangeInclusive U16 × alloc.vec.Vec high.frost.SigningShare → Prop
  | (it, shares) => it.«end» = maxS ∧ 1 ≤ it.start.val ∧ (it.exhausted = false → it.start.val ≤ maxS.val + 1) ∧
      List.Forall₂ (fun d sh => ShareRep S sid d.1 d.2 P ns.length sh)
        (dealt S ns ((if it.exhausted then maxS.val + 1 else it.start.val) - 1)) shares.val

theorem deal_share_loop_spec (L : Lawful inst S sid) (ns : List Nat) (coeffs : Slice Sc)
    (hF : List.Forall₂ L.ScRep ns coeffs.val) (hl : ns.length < 2 ^ 16) (P : S.E) (v : high.frost.VssCommitment)
    (hv : PkRep S sid P v.public_key) (maxS : U16) (it : core.ops.range.RangeInclusive U16)
    (shares : alloc.vec.Vec high.frost.SigningShare) (hinv : DealInv S sid ns P maxS (it, shares)) :
    high.frost.deal_with_loop1 inst it coeffs v shares ⦃ r =>
      List.Forall₂ (fun d sh => ShareRep S sid d.1 d.2 P ns.length sh) (dealt S ns maxS.val) r.val ⦄ := by
  have hcl : coeffs.val.length = ns.length := hF.length_eq.symm
  have hmax : maxS.val < 65536 := maxS.hBounds
  unfold high.frost.deal_with_loop1
  apply loop.spec_decr_nat (fun st => if st.1.exhausted then 0 else maxS.val + 1 - st.1.start.val)
    (DealInv S sid ns P maxS)
  · rintro ⟨it, shares⟩ ⟨hend, h1, hle, hsh⟩
    unfold high.frost.deal_with_loop1.body
    simp only
    step with core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U16_spec it as ⟨o, it1, ho⟩
    by_cases hex : it.exhausted = true ∨ it.«end».val < it.start.val
    · rw [ite_eq_left hex] at ho
      obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      by_cases hexh : it.exhausted = true
      · simpa [hexh] using hsh
      · have hne : it.exhausted = false := by simpa using hexh
        have hx : it.«end».val < it.start.val := by simpa [hexh] using hex
        have : it.start.val = maxS.val + 1 := by have := hle hne; rw [hend] at hx; omega
        simpa [hne, this] using hsh
    · rw [ite_eq_right hex] at ho
      have hne : it.exhausted = false := by simpa using (not_or.mp hex).1
      have hse : it.start.val ≤ maxS.val := by rw [← hend]; omega
      have hit : o = some it.start ∧ it1.«end» = it.«end» ∧ 1 ≤ it1.start.val ∧
          (it1.exhausted = false → it1.start.val ≤ maxS.val + 1) ∧
          (if it1.exhausted = true then maxS.val + 1 else it1.start.val) = it.start.val + 1 ∧
          (if it1.exhausted = true then 0 else maxS.val + 1 - it1.start.val) < maxS.val + 1 - it.start.val := by
        split at ho
        · obtain ⟨h1', h2, h3, h4⟩ := ho
          refine ⟨h1', h3, ?_, ?_, ?_, ?_⟩ <;> simp only [h2, h4, Bool.false_eq_true, ↓reduceIte] <;> omega
        · obtain ⟨h1', h2, h3, h4⟩ := ho
          refine ⟨h1', h3, ?_, ?_, ?_, ?_⟩ <;> simp only [h2, h4, ↓reduceIte] <;> rw [h3, hend] at * <;> omega
      obtain ⟨rfl, hend1, h11, hle1, hidx, hmeas⟩ := hit
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsh
      step with from_u16_spec L it.start (by omega) as ⟨id, hid⟩
      unfold high.frost.Identifier.scalar
      step with scalar_spec L.toDecodeLawful id.bytes it.start.val hid.2.1 hid.2.2.2 as ⟨sx, hx⟩
      step with scalar_from_u16_spec L.toVssLawful 0#u16 as ⟨z, hz⟩
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default, bind_ok]
      step with horner_loop_spec L ns coeffs hF it.start.val sx hx ⟨⟨coeffs, 0⟩⟩ z
        ⟨ns.length, le_rfl, by simp [hcl], rfl, by simpa [Suite.polynomialEvaluate] using hz⟩ as ⟨sk, hsk⟩
      simp only [L.suite_ok, bind_ok]
      step with L.scalar_to_bytes _ sk hsk as ⟨a, ha⟩
      simp only [high.frost.VssCommitment.impl.public_key, lift, bind_ok]
      step with alloc.vec.Vec.push_spec shares _ (by
        have := hsh.length_eq; simp [dealt] at this; scalar_tac) as ⟨shares1, hs1⟩
      refine ⟨⟨by rw [hend1, hend], h11, hle1, ?_⟩, ?_⟩
      · rw [hidx, hs1, show it.start.val + 1 - 1 = (it.start.val - 1) + 1 by omega, dealt, List.range_succ,
          List.map_append]
        refine List.rel_append hsh (List.Forall₂.cons ?_ List.Forall₂.nil)
        simp only [show it.start.val - 1 + 1 = it.start.val by omega]
        refine ⟨rfl, hid, ha, L.scRep_lt _ _ hsk, hv, ?_⟩
        rw [UScalar.cast_val_eq]; simp [hcl]; omega
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hmeas
  · exact hinv

/-- Appendix C's `trusted_dealer_keygen` with the coefficients `ns`, none
zero: the VSS commitment and the shares of identifiers 1 to `max_signers`. -/
theorem deal_with_spec (L : Lawful inst S sid) (coeffs : Slice Sc) (ns : List Nat)
    (hF : List.Forall₂ L.ScRep ns coeffs.val) (hne : ∀ n ∈ ns, n ≠ 0) (h2 : 2 ≤ ns.length)
    (h16 : ns.length < 2 ^ 16) (maxS : U16) :
    high.frost.deal_with inst coeffs maxS ⦃ r =>
      VssRep S sid (S.deal ns maxS.val).2 r.2 ∧
      List.Forall₂ (fun d sh => ShareRep S sid d.1 d.2 ((S.deal ns maxS.val).2.headD 0) ns.length sh)
        (S.deal ns maxS.val).1 r.1.val ⦄ := by
  have hle := L.elementLen_le
  have hcl : coeffs.val.length = ns.length := hF.length_eq.symm
  have hnz : ∀ C ∈ ns.map (· • S.generator), C ≠ 0 := by
    intro C hC
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hC
    have hlt : n < S.order := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      exact L.scRep_lt _ _ (hF.get hi (by omega))
    exact nsmul_ne_zero L.toVssLawful L.generator_ne (by rw [Nat.mod_eq_of_lt hlt]; exact hne n hn)
  unfold high.frost.deal_with
  simp only [L.elementLen_ok, bind_ok]
  step as ⟨i2, hi2⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  step with deal_commit_loop_spec L ns coeffs hF hne h16 ⟨coeffs, 0⟩ (alloc.vec.Vec.with_capacity U8 i2)
    ⟨0, by omega, rfl, by simp [alloc.vec.Vec.with_capacity]⟩ as ⟨c1, hc1⟩
  simp only [lift, bind_ok]
  step with from_checked_spec L.toDecodeLawful (ns.map (· • S.generator)) c1 hc1 hnz (by simpa using h2) (by simpa using h16)
    (UScalar.cast .U16 coeffs.len) (by rw [UScalar.cast_val_eq]; simp [hcl]; omega) as ⟨v, hv⟩
  step with core.ops.range.RangeInclusive.new_spec 1#u16 maxS as ⟨it, hs, he, hx⟩
  step with deal_share_loop_spec L ns coeffs hF h16 _ v hv.2.2.2.2.2.2 maxS it
    (alloc.vec.Vec.with_capacity high.frost.SigningShare (core.convert.num.FromUsizeU16.from maxS))
    ⟨he, by rw [hs]; rfl, fun _ => by rw [hs]; simp, by simp [hx, hs, dealt, alloc.vec.Vec.with_capacity]⟩
    as ⟨shares, hshares⟩
  exact ⟨hv, hshares⟩

/-! ## Shares and nonces -/

/-- `vss_verify` of the bytes `secret` as participant `i`'s share: they
encode a nonzero scalar whose public key the commitment gives. -/
theorem check_spec (L : VssLawful inst S sid) (Cs : List S.E) (v : high.frost.VssCommitment)
    (hv : VssRep S sid Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep S sid i id)
    (secret : Std.Array U8 32#usize) :
    high.frost.SigningShare.check inst id secret v ⦃ r =>
      r = .Ok () ↔ ∃ sk, S.deserializeScalar secret.val = some sk ∧ sk ≠ 0 ∧ S.vssVerify i sk Cs ⦄ := by
  unfold high.frost.SigningShare.check
  step with L.scalar_from_bytes secret as ⟨o, ho⟩
  cases hd : S.deserializeScalar secret.val with
  | none =>
    rw [hd] at ho; subst ho
    simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
  | some sk =>
    rw [hd] at ho; obtain ⟨ssk, rfl, hsk⟩ := ho
    have hlt := L.scRep_lt _ _ hsk
    simp only
    step with L.is_zero sk ssk hsk as ⟨b, hb⟩
    simp only [low.ct.into_public, bind_ok]
    by_cases h0 : sk = 0
    · subst h0
      simp [hb, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp only [hb, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with L.mul_base sk ssk hsk h0 as ⟨t, ht⟩
      step with L.element_to_bytes _ t ht as ⟨b2, hb2⟩
      step with public_share_spec L Cs v hv i id hid as ⟨o1, ho1, ho2⟩
      have hpk : sk • S.generator ≠ 0 := nsmul_ne_zero L L.generator_ne (by rw [Nat.mod_eq_of_lt hlt]; exact h0)
      by_cases hW : S.publicShare Cs i = 0
      · rw [ho1 hW]
        simp only [Suite.vssVerify, hW, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok,
          WP.spec_ok]
        simp [hpk]
      · obtain ⟨w, rfl, hw⟩ := ho2 hW
        simp only
        step with L.element_to_bytes _ w hw as ⟨b3, hb3⟩
        step with padded_eq hb3 hb2 (by rw [L.serialize_len, L.serialize_len]) as ⟨r, hr⟩
        subst hr
        have hiff : S.serialize (S.publicShare Cs i) = S.serialize (sk • S.generator) ↔
            S.vssVerify i sk Cs := by
          unfold Suite.vssVerify
          exact ⟨fun h => (serialize_inj L.toDecodeLawful hW hpk h).symm, fun h => by rw [h]⟩
        by_cases hvv : S.vssVerify i sk Cs
        · simp [hiff.mpr hvv, hvv, h0]
        · simp [mt hiff.mp hvv, hvv, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `x` is participant `c.1`'s commitments `(c.2.1, c.2.2)`. -/
def ComRep (S : Suite) (sid : high.frost.SuiteId) (c : Nat × S.E × S.E) (x : high.frost.Commitments) : Prop :=
  x.suite = sid ∧ Padded x.bytes (S.serializeScalar c.1 ++ S.serialize c.2.1 ++ S.serialize c.2.2) ∧
    0 < c.1 ∧ c.1 < S.order ∧ c.2.1 ≠ 0 ∧ c.2.2 ≠ 0

/-- `n` holds the nonces `d` and `e`, nonzero, of the share `sk` of
participant `i` in the group of key `P`, and their commitments. -/
def NoncesRep (S : Suite) (sid : high.frost.SuiteId) (i sk : Nat) (P : S.E) (d e : Nat)
    (n : high.frost.SigningNonces) : Prop :=
  n.suite = sid ∧ n.share.val = S.serializeScalar sk ∧ PkRep S sid P n.public_key ∧
    n.«hiding».val = S.serializeScalar d ∧ n.binding.val = S.serializeScalar e ∧ d < S.order ∧ e < S.order ∧
    ComRep S sid (i, d • S.generator, e • S.generator) n.commitments

theorem commitments_len_spec (L : DecodeLawful inst S sid) :
    high.frost.commitments_len inst ⦃ n => n.val = 32 + 2 * L.elementLen.val ⦄ := by
  have hle := L.elementLen_le
  unfold high.frost.commitments_len
  simp only [L.elementLen_ok, bind_ok, scalar_len_eq]
  step as ⟨i1, hi1⟩
  step as ⟨n, hn⟩
  omega

theorem empty_val : (Std.Array.empty U8).val = [] := rfl

/-- Section 5.1's `commit` with the nonces' random bytes: `none` when a
nonce is zero. -/
theorem commit_with_spec (L : Lawful inst S sid) (i sk : Nat) (P : S.E) (t : Nat)
    (share : high.frost.SigningShare) (hs : ShareRep S sid i sk P t share)
    (random : Std.Array (Std.Array U8 32#usize) 2#usize) :
    high.frost.SigningNonces.commit_with inst share random ⦃ r =>
      (S.nonceGenerate random.val[0]!.val sk = 0 ∨ S.nonceGenerate random.val[1]!.val sk = 0 → r = .Ok none) ∧
      (S.nonceGenerate random.val[0]!.val sk ≠ 0 → S.nonceGenerate random.val[1]!.val sk ≠ 0 →
        ∃ n, r = .Ok (some n) ∧ NoncesRep S sid i sk P (S.nonceGenerate random.val[0]!.val sk)
          (S.nonceGenerate random.val[1]!.val sk) n) ⦄ := by
  obtain ⟨-, hid, hsec, -, hpk, -⟩ := hs
  have hle := L.elementLen_le
  have hpos := L.elementLen_pos
  have hrl : random.val.length = 2 := random.property
  unfold high.frost.SigningNonces.commit_with
  simp only [lift, bind_ok]
  step as ⟨a, ha⟩
  have hflat0 : ((Std.Array.make 4#usize [a.to_slice, share.secret.to_slice, (Std.Array.empty U8).to_slice,
      (Std.Array.empty U8).to_slice]).val.map (·.val)).flatten = random.val[0]!.val ++ S.serializeScalar sk := by
    simp [ha, hsec, Array.val_to_slice, empty_val]
  step with L.hash_to_scalar (Std.Array.make 5#usize [110#u8, 111#u8, 110#u8, 99#u8, 101#u8]).to_slice
    (Std.Array.make 4#usize [a.to_slice, share.secret.to_slice, (Std.Array.empty U8).to_slice,
      (Std.Array.empty U8).to_slice])
    (Or.inr (by simp [nonceTag, Array.val_to_slice]))
    (by rw [hflat0]; simp [serializeScalar_len]) as ⟨rh, dh, hrh, hdh⟩
  subst hrh
  step as ⟨a1, ha1⟩
  have hflat1 : ((Std.Array.make 4#usize [a1.to_slice, share.secret.to_slice, (Std.Array.empty U8).to_slice,
      (Std.Array.empty U8).to_slice]).val.map (·.val)).flatten = random.val[1]!.val ++ S.serializeScalar sk := by
    simp [ha1, hsec, Array.val_to_slice, empty_val]
  step with L.hash_to_scalar (Std.Array.make 5#usize [110#u8, 111#u8, 110#u8, 99#u8, 101#u8]).to_slice
    (Std.Array.make 4#usize [a1.to_slice, share.secret.to_slice, (Std.Array.empty U8).to_slice,
      (Std.Array.empty U8).to_slice])
    (Or.inr (by simp [nonceTag, Array.val_to_slice]))
    (by rw [hflat1]; simp [serializeScalar_len]) as ⟨rb, eb, hrb, heb⟩
  subst hrb
  have htag : (Std.Array.make 5#usize [110#u8, 111#u8, 110#u8, 99#u8, 101#u8]).to_slice.val = nonceTag := by
    simp [nonceTag, Array.val_to_slice]
  rw [hflat0, htag, ← Suite.H3, ← Suite.nonceGenerate] at hdh
  rw [hflat1, htag, ← Suite.H3, ← Suite.nonceGenerate] at heb
  generalize S.nonceGenerate random.val[0]!.val sk = d at hdh ⊢
  generalize S.nonceGenerate random.val[1]!.val sk = e at heb ⊢
  have hdl := L.scRep_lt _ _ hdh
  have hel := L.scRep_lt _ _ heb
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with L.is_zero d dh hdh as ⟨b, hb⟩
  step with L.is_zero e eb heb as ⟨b1, hb1⟩
  simp only [low.ct.into_public, bind_ok, hb, hb1]
  by_cases hz : d = 0 ∨ e = 0
  · have : (decide (d = 0) || decide (e = 0)) = true := by simpa using hz
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨fun _ => trivial, fun hd he => absurd hz (by simp [hd, he])⟩
  · have hd0 : d ≠ 0 := fun h => hz (Or.inl h)
    have he0 : e ≠ 0 := fun h => hz (Or.inr h)
    simp only [hd0, he0, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [L.suite_ok, bind_ok]
    step with commitments_len_spec L.toDecodeLawful as ⟨cl, hcl⟩
    unfold high.frost.Bytes.zeroed
    simp only [bind_ok]
    step with as_mut_spec { bytes := Std.Array.repeat 98#usize 0#u8, len := cl } (by simp; omega)
      as ⟨s11, back, hs11, hback⟩
    rw [scalar_len_eq]
    step with core.slice.Slice.split_at_mut.spec s11 32#usize (by have := hs11; simp [Slice.length] at this ⊢; omega)
      as ⟨idp, elp, sb, hidl, hell, _, _, hsb⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ idp share.identifier.bytes.to_slice
      (by simp [hidl, Slice.length]) as ⟨id1, hid1⟩
    simp only [L.elementLen_ok, bind_ok]
    step with core.slice.Slice.split_at_mut.spec elp L.elementLen (by rw [hell, hs11, hcl]; omega)
      as ⟨hop, bop, sb1, hhol, hbol, _, _, hsb1⟩
    have hell' : elp.length = 2 * L.elementLen.val := by rw [hell, hs11, hcl]; simp
    have hbol' : bop.length = L.elementLen.val := by rw [hbol, hell']; omega
    have hdG := nsmul_ne_zero L.toVssLawful L.generator_ne (by rw [Nat.mod_eq_of_lt hdl]; exact hd0)
    have heG := nsmul_ne_zero L.toVssLawful L.generator_ne (by rw [Nat.mod_eq_of_lt hel]; exact he0)
    step with L.mul_base d dh hdh hd0 as ⟨t, ht⟩
    step with L.element_to_bytes _ t ht as ⟨b4, hb4⟩
    step with as_ref_spec b4 _ (padded_holds hb4 (by rw [L.serialize_len]; simp; omega)) as ⟨s13, hs13⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ hop s13
      (by simp [Slice.length] at hhol ⊢; rw [hs13, L.serialize_len]; omega) as ⟨ho1, hho1⟩
    step with L.mul_base e eb heb he0 as ⟨t1, ht1⟩
    step with L.element_to_bytes _ t1 ht1 as ⟨b6, hb6⟩
    step with as_ref_spec b6 _ (padded_holds hb6 (by rw [L.serialize_len]; simp; omega)) as ⟨s14, hs14⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ bop s14
      (by rw [hbol', Slice.length, hs14, L.serialize_len]) as ⟨bo1, hbo1⟩
    step with L.scalar_to_bytes d dh hdh as ⟨a2, ha2⟩
    step with L.scalar_to_bytes e eb heb as ⟨a3, ha3⟩
    refine ⟨fun h => by simp at h, fun _ _ => ⟨_, rfl, rfl, hsec, hpk, ha2, ha3, hdl, hel, rfl, ?_,
      hid.2.2.1, hid.2.2.2, hdG, heG⟩⟩
    have hdl' := L.serialize_len (d • S.generator)
    have hel' := L.serialize_len (e • S.generator)
    obtain ⟨hx1, hx1l⟩ := hsb1 ho1 bo1 (by rw [hho1, Slice.length, hs13, hdl'])
      (by rw [hbo1, Slice.length, hs14, hel', hell']; omega)
    obtain ⟨hx2, hx2l⟩ := hsb id1 (sb1 (ho1, bo1)) (by rw [hid1]; simp [Slice.length]) (by rw [hx1l, hell])
    obtain ⟨hb1', hb2'⟩ := hback (sb (id1, sb1 (ho1, bo1))) (by rw [hx2l, hs11])
    have hlen : (S.serializeScalar i ++ S.serialize (d • S.generator) ++ S.serialize (e • S.generator)).length =
        cl.val := by simp [serializeScalar_len, hdl', hel', hcl]; omega
    refine ⟨by rw [hb1', hlen], ?_⟩
    rw [hb2', hx2, hx1, hid1, hho1, hbo1, Array.val_to_slice, hs13, hs14, hid.2.1, repeat_drop, ← hlen]
    simp

/-! ## Commitments -/

/-- A participant's commitments' encoding. -/
def comBytes (S : Suite) (c : Nat × S.E × S.E) : List U8 :=
  S.serializeScalar c.1 ++ S.serialize c.2.1 ++ S.serialize c.2.2

/-- Bytes that encode a participant's commitments: a nonzero identifier and
two elements, neither the identity. -/
def ComOk (S : Suite) (b : List U8) : Prop :=
  ∃ c : Nat × S.E × S.E, b = comBytes S c ∧ 0 < c.1 ∧ c.1 < S.order ∧ c.2.1 ≠ 0 ∧ c.2.2 ≠ 0

theorem comBytes_parts (L : DecodeLawful inst S sid) (c : Nat × S.E × S.E) :
    (comBytes S c).length = 32 + 2 * L.elementLen.val ∧ (comBytes S c).take 32 = S.serializeScalar c.1 ∧
    ((comBytes S c).drop 32).take L.elementLen.val = S.serialize c.2.1 ∧
    ((comBytes S c).drop 32).drop L.elementLen.val = S.serialize c.2.2 := by
  have h1 := serializeScalar_len S c.1
  have h2 := L.serialize_len c.2.1
  have h3 := L.serialize_len c.2.2
  unfold comBytes
  refine ⟨by simp [h1, h2, h3]; omega, ?_, ?_, ?_⟩
  · rw [List.append_assoc, ← h1, List.take_left]
  · rw [List.append_assoc, ← h1, List.drop_left, ← h2, List.take_left]
  · rw [List.append_assoc, ← h1, List.drop_left, ← h2, List.drop_left]

/-- `Commitments::check`: a nonzero identifier and two elements, neither
the identity. -/
theorem commitments_check_spec (L : DecodeLawful inst S sid) (bytes : Slice U8) :
    high.frost.Commitments.check inst bytes ⦃ r =>
      (ComOk S bytes.val → r = .Ok ()) ∧ (¬ ComOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  have hle := L.elementLen_le
  have hpos := L.elementLen_pos
  unfold high.frost.Commitments.check
  step with commitments_len_spec L as ⟨cl, hcl⟩
  by_cases hl : bytes.length = 32 + 2 * L.elementLen.val
  · have hne : (bytes.len != cl) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [Slice.len_val, hl, hcl])
    simp only [hne, Bool.false_eq_true, ↓reduceIte, scalar_len_eq]
    step with core.slice.Slice.split_at.spec bytes 32#usize (by simp only [Slice.length] at hl ⊢; simp; omega) as ⟨idb, elb, hidl, hell, hidv, helv⟩
    simp only [L.suite_ok, bind_ok]
    step with L.identifier_new idb as ⟨r, hr1, hr2⟩
    rw [hidv] at hr1 hr2
    by_cases hid : ∃ i, S.deserializeScalar (bytes.val.take 32) = some i ∧ i ≠ 0
    · obtain ⟨i, hdi, hi0⟩ := hid
      obtain ⟨id, rfl, hidr⟩ := hr1 i hdi hi0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, L.elementLen_ok]
      step with core.slice.Slice.split_at.spec elb L.elementLen (by rw [hell]; simp at hl ⊢; omega)
        as ⟨hb, bb, hhl, hbl, hhv, hbv⟩
      step with decode_element_spec L hb as ⟨r1, hr1'⟩
      rw [ite_eq_left hhl, hhv, helv] at hr1'
      cases hd1 : S.deserialize ((bytes.val.drop 32).take L.elementLen.val) with
      | none =>
        rw [hd1] at hr1'; subst hr1'
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        rintro ⟨c, hc, -, -, hc1, -⟩
        rw [hc, (comBytes_parts L c).2.2.1, L.deserialize_of_ne _ hc1] at hd1; cases hd1
      | some P1 =>
        rw [hd1] at hr1'; obtain ⟨b1, rfl, -, hP1⟩ := hr1'
        simp only [bind_ok]
        step with decode_element_spec L bb as ⟨r2, hr2'⟩
        rw [ite_eq_left (by rw [hbl, hell]; simp at hl ⊢; omega), hbv, helv] at hr2'
        cases hd2 : S.deserialize ((bytes.val.drop 32).drop L.elementLen.val) with
        | none =>
          rw [hd2] at hr2'; subst hr2'
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          rintro ⟨c, hc, -, -, -, hc2⟩
          rw [hc, (comBytes_parts L c).2.2.2, L.deserialize_of_ne _ hc2] at hd2; cases hd2
        | some P2 =>
          rw [hd2] at hr2'; obtain ⟨b2, rfl, -, hP2⟩ := hr2'
          simp
          refine ⟨(i, P1, P2), ?_, hidr.2.2.1, hidr.2.2.2, hP1, hP2⟩
          obtain ⟨hs1, -⟩ := L.deserialize_serialize _ _ hd1
          obtain ⟨hs2, -⟩ := L.deserialize_serialize _ _ hd2
          obtain ⟨hs0, -⟩ := serialize_of_deserializeScalar hdi
          unfold comBytes; dsimp only
          rw [hs0, hs1, hs2, List.append_assoc, List.take_append_drop, List.take_append_drop]
    · simp only [not_exists, not_and, not_not] at hid
      obtain ⟨e, rfl⟩ := hr2 hid
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      rintro ⟨c, hc, hc0, hco, -⟩
      have := hid c.1 (by rw [hc, (comBytes_parts L c).2.1]; exact deserialize_serializeScalar S _ hco L.order_le)
      omega
  · have hne : (bytes.len != cl) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hl; rw [← Slice.len_val, h, hcl]
    simp only [hne, ↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
    refine ⟨fun ⟨c, hc, _⟩ => ?_, fun _ => ⟨_, rfl⟩⟩
    exact absurd (by rw [Slice.length, hc]; exact (comBytes_parts L c).1) hl

theorem comRep_padded (L : Lawful inst S sid) {c : Nat × S.E × S.E} {x : high.frost.Commitments}
    (hx : ComRep S sid c x) : Holds x.bytes (comBytes S c) :=
  padded_holds hx.2.1 (by rw [(comBytes_parts L.toDecodeLawful c).1]; have := L.elementLen_le; simp; omega)

theorem commitments_split_spec (L : Lawful inst S sid) (c : Nat × S.E × S.E) (x : high.frost.Commitments)
    (hx : ComRep S sid c x) :
    high.frost.Commitments.split x ⦃ a s => a.val = S.serializeScalar c.1 ∧
      s.val = S.serialize c.2.1 ++ S.serialize c.2.2 ⦄ := by
  have hp := comBytes_parts L.toDecodeLawful c
  unfold high.frost.Commitments.split
  step with as_ref_spec x.bytes _ (comRep_padded L hx) as ⟨s, hs⟩
  unfold core.slice.Slice.split_first_chunk
  rw [dite_eq_left (by simp only [Slice.length, hs, hp.1]; simp)]
  simp only [bind_ok, core.option.Option.expect, ofOption, WP.spec_ok, hs]
  refine ⟨by simpa using hp.2.1, ?_⟩
  simp only [Slice.from_val, show (32#usize).val = 32 from rfl]
  rw [← List.take_append_drop L.elementLen.val (List.drop 32 (comBytes S c)), hp.2.2.1, hp.2.2.2]

theorem commitments_identifier_spec (L : Lawful inst S sid) (c : Nat × S.E × S.E) (x : high.frost.Commitments)
    (hx : ComRep S sid c x) :
    high.frost.Commitments.identifier x ⦃ id => IdRep S sid c.1 id ∧ id.bytes.val = S.serializeScalar c.1 ⦄ := by
  unfold high.frost.Commitments.identifier
  step with commitments_split_spec L c x hx as ⟨a, s, ha, _⟩
  exact ⟨⟨hx.1, ha, hx.2.2.1, hx.2.2.2.1⟩, ha⟩

theorem commitments_elements_spec (L : Lawful inst S sid) (c : Nat × S.E × S.E) (x : high.frost.Commitments)
    (hx : ComRep S sid c x) :
    high.frost.Commitments.elements inst x ⦃ a =>
      ∃ D F, a = Std.Array.make 2#usize [D, F] ∧ L.Rep c.2.1 D ∧ L.Rep c.2.2 F ⦄ := by
  have h1 := L.serialize_len c.2.1
  unfold high.frost.Commitments.elements
  step with commitments_split_spec L c x hx as ⟨a, s, _, hs⟩
  simp only [L.elementLen_ok, bind_ok]
  step with core.slice.Slice.split_at.spec s L.elementLen (by simp [Slice.length, hs, h1])
    as ⟨hb, bb, _, _, hhv, hbv⟩
  step with element_spec L.toVssLawful c.2.1 hb (by rw [hhv, hs, ← h1, List.take_left]) hx.2.2.2.2.1 as ⟨t, ht⟩
  step with element_spec L.toVssLawful c.2.2 bb (by rw [hbv, hs, ← h1, List.drop_left]) hx.2.2.2.2.2 as ⟨t1, ht1⟩
  exact ⟨t, t1, rfl, ht, ht1⟩

/-! ## Signing packages -/

/-- A signing package of the group key `P`, the commitment list `l`, and the
message `msg`, whose group commitment is not the identity. -/
def PackRep (S : Suite) (sid : high.frost.SuiteId) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8)
    (p : high.frost.SigningPackage) : Prop :=
  p.suite = sid ∧ PkRep S sid P p.public_key ∧ List.Forall₂ (ComRep S sid) l p.commitments.val ∧
    List.Forall₂ (fun (b : Nat × Nat) (a : Std.Array U8 32#usize) => a.val = S.serializeScalar b.2 ∧ b.2 < S.order)
      (S.bindingFactors P l msg) p.binding_factors.val ∧
    S.groupCommitment P l msg ≠ 0 ∧ Padded p.group_commitment (S.serialize (S.groupCommitment P l msg)) ∧
    p.challenge.val = S.serializeScalar (S.challenge (S.groupCommitment P l msg) P msg) ∧
    S.challenge (S.groupCommitment P l msg) P msg < S.order

theorem forall₂_getElem {α β : Type _} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m)
    {i : Nat} (h1 : i < l.length) (h2 : i < m.length) : R l[i] m[i] := by
  simpa using h.get h1 h2

theorem comRep_ne {S : Suite} {sid : high.frost.SuiteId} : ∀ {l : List (Nat × S.E × S.E)}
    {xs : List high.frost.Commitments}, List.Forall₂ (ComRep S sid) l xs → ∀ c ∈ l, c.2.1 ≠ 0 ∧ c.2.2 ≠ 0
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · exact comRep_ne t c hc

theorem encodeCommitments_take_succ (S : Suite) (l : List (Nat × S.E × S.E)) (j : Nat) (hj : j < l.length) :
    S.encodeCommitments (l.take (j + 1)) = S.encodeCommitments (l.take j) ++ comBytes S l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, Suite.encodeCommitments,
    Suite.encodeCommitments, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem encodeCommitments_length (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) :
    (S.encodeCommitments l).length = l.length * (32 + 2 * L.elementLen.val) := by
  induction l with
  | nil => simp [Suite.encodeCommitments]
  | cons c l ih =>
    have h := (comBytes_parts L.toDecodeLawful c).1
    unfold comBytes at h
    simp only [Suite.encodeCommitments, List.flatMap_cons, List.length_append, List.length_cons] at ih h ⊢
    rw [ih, h]; ring

theorem length_flatMap_two {α β : Type _} (f : α → List β) (hf : ∀ x, (f x).length = 2) (xs : List α) :
    (xs.flatMap f).length = 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]; ring

theorem pack_sum (S : Suite) (xs : List ((Nat × S.E × S.E) × (Nat × Nat))) :
    ((xs.flatMap fun x => [x.1.2.1, x.1.2.2]).zip (xs.flatMap fun x => [1, x.2.2])).foldl
      (fun M pn => pn.2 • pn.1 + M) 0 = (xs.map fun x => x.1.2.1 + x.2.2 • x.1.2.2).sum := by
  rw [foldl_sum (fun pn : S.E × Nat => pn.2 • pn.1), zero_add]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zip_cons_cons, List.map_cons,
      List.sum_cons, one_smul, ih]
    abel

/-- The commitment hash loop: `H5`'s input after the context and tag. -/
theorem new_with_loop0_spec (L : Lawful inst S sid) (l : List (Nat × S.E × S.E))
    (cs : List high.frost.Commitments) (hcs : List.Forall₂ (ComRep S sid) l cs) (m : List U8)
    (hm : m.length + (S.encodeCommitments l).length ≤ 2 ^ 34)
    (it : core.slice.iter.Iter high.frost.Commitments) (hit : it.slice.val = cs) (hi : it.i ≤ l.length)
    (h : H) (ha : L.Absorbed (m ++ S.encodeCommitments (l.take it.i)) h) :
    high.frost.SigningPackage.new_with_loop0 inst it h ⦃ h' => L.Absorbed (m ++ S.encodeCommitments l) h' ⦄ := by
  have hlen := hcs.length_eq
  unfold high.frost.SigningPackage.new_with_loop0
  apply loop.spec_decr_nat (fun st => l.length - st.1.i)
    (fun st => st.1.slice.val = cs ∧ st.1.i ≤ l.length ∧ L.Absorbed (m ++ S.encodeCommitments (l.take st.1.i)) st.2)
  · rintro ⟨it, h⟩ ⟨hit, hi, ha⟩
    dsimp only at hit hi ha ⊢
    unfold high.frost.SigningPackage.new_with_loop0.body
    by_cases hlt : it.i < l.length
    · have hlt' : it.i < it.slice.val.length := by rw [hit, ← hlen]; exact hlt
      rw [rind.slice_next_some it hlt']
      simp only [bind_ok]
      have hc : ComRep S sid l[it.i] (it.slice.val[it.i]'hlt') := by
        have := forall₂_getElem hcs hlt (by rw [← hlen]; exact hlt)
        rwa [← List.getElem_of_eq hit hlt'] at this
      unfold high.frost.Commitments.Insts.CoreConvertAsRefSliceU8.as_ref
      step with as_ref_spec _ _ (comRep_padded L hc) as ⟨s, hs⟩
      have hp := encodeCommitments_take_succ S l it.i hlt
      have hpl : (S.encodeCommitments (l.take (it.i + 1))).length ≤ (S.encodeCommitments l).length := by
        rw [encodeCommitments_length L, encodeCommitments_length L]
        exact Nat.mul_le_mul_right _ (by simp)
      step with L.update _ h s ha (by
        rw [hp, List.length_append, ← hs] at hpl; simp only [List.length_append] at hpl ⊢
        simp only [Slice.length]; omega) as ⟨h1, ha1⟩
      refine ⟨hit, by omega, ?_, by omega⟩
      rw [hp, ← List.append_assoc, ← hs]; exact ha1
    · rw [rind.slice_next_none it (by rw [hit, ← hlen]; omega)]
      have : it.i = l.length := by omega
      rw [this, List.take_length] at ha
      simp only [bind_ok]
      refine (WP.spec_ok _).2 ?_
      exact ha
  · exact ⟨hit, hi, ha⟩

/-- The packing loop's state after the first `j` commitments. -/
def PackInv (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8)
    (cs : List high.frost.Commitments) :
    core.slice.iter.Iter high.frost.Commitments × alloc.vec.Vec (Std.Array U8 32#usize) ×
      alloc.vec.Vec E × alloc.vec.Vec Sc → Prop
  | (it, bfs, pts, scs) => it.slice.val = cs ∧ it.i ≤ l.length ∧
    List.Forall₂ (fun (b : Nat × Nat) (a : Std.Array U8 32#usize) => a.val = S.serializeScalar b.2 ∧ b.2 < S.order)
      ((S.bindingFactors P l msg).take it.i) bfs.val ∧
    List.Forall₂ L.Rep (((l.zip (S.bindingFactors P l msg)).take it.i).flatMap fun x => [x.1.2.1, x.1.2.2])
      pts.val ∧
    List.Forall₂ L.ScRep (((l.zip (S.bindingFactors P l msg)).take it.i).flatMap fun x => [1, x.2.2]) scs.val

theorem new_with_loop1_spec (L : Lawful inst S sid) (P : S.E) (pk : high.frost.PublicKey) (hpk : PkRep S sid P pk)
    (l : List (Nat × S.E × S.E)) (cv : alloc.vec.Vec high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep S sid) l cv.val) (hn : l.length < 2 ^ 16)
    (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33)
    (mh ch : high.frost.Bytes 64#usize) (hmh : Padded mh (S.H4 msg.val))
    (hch : Padded ch (S.H5 (S.encodeCommitments l)))
    (it : core.slice.iter.Iter high.frost.Commitments) (bfs : alloc.vec.Vec (Std.Array U8 32#usize))
    (pts : alloc.vec.Vec E) (scs : alloc.vec.Vec Sc) (hinv : PackInv L P l msg.val cv.val (it, bfs, pts, scs)) :
    high.frost.SigningPackage.new_with_loop1 inst it pk cv msg mh ch bfs pts scs ⦃ r =>
      (S.groupCommitment P l msg.val = 0 → r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
      (S.groupCommitment P l msg.val ≠ 0 → ∃ p, r = .Ok p ∧ PackRep S sid P l msg.val p) ⦄ := by
  have hlen := hcs.length_eq
  have hol := L.output_le
  have hle := L.elementLen_le
  have hH4 : (S.H4 msg.val).length = L.outputLen.val := L.hash_len _
  have hH5 : (S.H5 (S.encodeCommitments l)).length = L.outputLen.val := L.hash_len _
  have hPl := L.serialize_len P
  have hbl : (S.bindingFactors P l msg.val).length = l.length := by simp [Suite.bindingFactors]
  have hzl : (l.zip (S.bindingFactors P l msg.val)).length = l.length := by simp [hbl]
  unfold high.frost.SigningPackage.new_with_loop1
  apply loop.spec_decr_nat (fun st => l.length - st.1.i) (PackInv L P l msg.val cv.val)
  · rintro ⟨it, bfs, pts, scs⟩ ⟨hit, hi, hbf, hpts, hscs⟩
    simp only
    unfold high.frost.SigningPackage.new_with_loop1.body
    by_cases hlt : it.i < l.length
    · have hlt' : it.i < it.slice.val.length := by rw [hit, ← hlen]; exact hlt
      rw [rind.slice_next_some it hlt']
      simp only [bind_ok, lift]
      have hc : ComRep S sid l[it.i] (it.slice.val[it.i]'hlt') := by
        have := forall₂_getElem hcs hlt (by rw [← hlen]; exact hlt)
        rwa [← List.getElem_of_eq hit hlt'] at this
      unfold high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
      step with as_ref_spec pk.bytes _ (padded_holds hpk.2.1 (by simp; omega)) as ⟨s1, hs1⟩
      step with as_ref_spec mh _ (padded_holds hmh (by rw [hH4]; simpa using hol)) as ⟨s2, hs2⟩
      step with as_ref_spec ch _ (padded_holds hch (by rw [hH5]; simpa using hol)) as ⟨s3, hs3⟩
      step with commitments_identifier_spec L _ _ hc as ⟨id, hid, hidb⟩
      unfold high.frost.Identifier.Insts.CoreConvertAsRefSliceU8.as_ref
      simp only [bind_ok]
      step with L.hash_to_scalar (Array.to_slice (Std.Array.make 3#usize [114#u8, 104#u8, 111#u8]))
        (Std.Array.make 4#usize [s1, s2, s3, id.bytes.to_slice]) (Or.inl rfl)
        (by simp [hs1, hs2, hs3, hidb, Array.val_to_slice, serializeScalar_len, hH4, hH5, hPl]; omega)
        as ⟨r, rho, hr, hrho⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hbfi : (S.bindingFactors P l msg.val)[it.i]'(by rw [hbl]; exact hlt) =
          (l[it.i].1, S.hashToScalar (Array.to_slice (Std.Array.make 3#usize [114#u8, 104#u8, 111#u8])).val
            ((Std.Array.make 4#usize [s1, s2, s3, id.bytes.to_slice]).val.map (·.val)).flatten) := by
        simp [Suite.bindingFactors, Suite.H1, hs1, hs2, hs3, hidb, Array.val_to_slice, rhoTag]
      step with commitments_elements_spec L _ _ hc as ⟨a, D, F, ha, hD, hF⟩
      subst ha
      step as ⟨D', hD'⟩
      step as ⟨F', hF'⟩
      simp [Std.Array.make] at hD' hF'
      subst D' F'
      have hptl : pts.val.length = 2 * it.i := by
        rw [← hpts.length_eq, length_flatMap_two _ (fun _ => rfl)]; simp [hzl]; omega
      have hscl : scs.val.length = 2 * it.i := by
        rw [← hscs.length_eq, length_flatMap_two _ (fun _ => rfl)]; simp [hzl]; omega
      have hbfl : bfs.val.length = it.i := by rw [← hbf.length_eq]; simp [hbl]; omega
      step with alloc.vec.Vec.push_spec pts D (by rw [hptl]; scalar_tac) as ⟨pts1, hp1⟩
      step with scalar_from_u16_spec L.toVssLawful 1#u16 as ⟨one, hone⟩
      step with alloc.vec.Vec.push_spec scs one (by rw [hscl]; scalar_tac) as ⟨scs1, hsc1⟩
      step with L.scalar_to_bytes _ rho hrho as ⟨a1, ha1⟩
      step with alloc.vec.Vec.push_spec bfs a1 (by rw [hbfl]; scalar_tac) as ⟨bfs1, hb1⟩
      step with alloc.vec.Vec.push_spec pts1 F (by rw [hp1]; simp [hptl]; scalar_tac) as ⟨pts2, hp2⟩
      step with alloc.vec.Vec.push_spec scs1 rho (by rw [hsc1]; simp [hscl]; scalar_tac) as ⟨scs2, hsc2⟩
      have hzi : (l.zip (S.bindingFactors P l msg.val))[it.i]'(by rw [hzl]; exact hlt) =
          (l[it.i], (S.bindingFactors P l msg.val)[it.i]'(by rw [hbl]; exact hlt)) := by
        simp
      refine ⟨⟨hit, by simp only; omega, ?_, ?_, ?_⟩, by omega⟩
      · simp only
        rw [hb1]
        refine forall₂_take_succ hbf (by rw [hbl]; exact hlt) ?_
        rw [hbfi]; exact ⟨ha1, L.scRep_lt _ _ hrho⟩
      · simp only
        rw [hp2, hp1, List.take_add_one, List.getElem?_eq_getElem (by rw [hzl]; exact hlt), hzi]
        simp only [Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        exact List.rel_append hpts (by simp [hD, hF])
      · simp only
        rw [hsc2, hsc1, List.take_add_one, List.getElem?_eq_getElem (by rw [hzl]; exact hlt), hzi]
        simp only [Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        refine List.rel_append hscs ?_
        rw [hbfi]
        exact List.Forall₂.cons (by simpa using hone) (List.Forall₂.cons hrho List.Forall₂.nil)
    · have hil : it.i = l.length := by omega
      rw [rind.slice_next_none it (by rw [hit, ← hlen]; omega)]
      simp only [bind_ok, alloc.vec.Vec.deref, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
      rw [hil, List.take_of_length_le (by rw [hbl])] at hbf
      rw [hil, List.take_of_length_le (by rw [hzl])] at hpts hscs
      have hlen2 : pts.val.length = scs.val.length := by
        rw [← hpts.length_eq, ← hscs.length_eq, length_flatMap_two _ (fun _ => rfl),
          length_flatMap_two _ (fun _ => rfl)]
      have hy : publicSum.Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
          (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc))
          ⟨⟨Slice.from pts.val pts.property, 0⟩, ⟨Slice.from scs.val scs.property, 0⟩⟩
          (pts.val.zip scs.val) := by
        simpa using rind.yields_zip_slice (Slice.from pts.val pts.property)
          (Slice.from scs.val scs.property) (by simpa using hlen2) 0
      have hnz := comRep_ne hcs
      step with L.public_mul_sum (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
          (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc)))
        _ _ rfl _ hy _ (forall₂_zip_zip hpts hscs) (by
          intro pn hpn
          obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 (List.of_mem_zip hpn).1
          have := hnz x.1 (List.of_mem_zip hx).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
          rcases hpx with h | h <;> rw [h] <;> simp [this]) as ⟨o, ho1, ho2⟩
      rw [pack_sum] at ho1 ho2
      change S.groupCommitment P l msg.val = 0 → _ at ho1
      change S.groupCommitment P l msg.val ≠ 0 → _ at ho2
      by_cases hR : S.groupCommitment P l msg.val = 0
      · rw [ho1 hR]
        simp [hR, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          error.Error.Insts.CoreConvertFromKeyFormatError.from]
      · obtain ⟨e, rfl, he⟩ := ho2 hR
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with L.element_to_bytes _ e he as ⟨gc, hgc⟩
        step with challenge_spec L _ P gc hgc pk hpk.2.1 msg hm as ⟨r1, c, hr1, hc⟩
        subst hr1
        simp only [bind_ok]
        step with L.scalar_to_bytes _ c hc as ⟨chb, hchb⟩
        simp only [L.suite_ok, bind_ok, WP.spec_ok]
        refine ⟨fun h => absurd h hR, fun _ => ⟨_, rfl, ?_⟩⟩
        exact ⟨rfl, hpk, hcs, hbf, hR, hgc, hchb, L.scRep_lt _ _ hc⟩
  · exact hinv

/-- `SigningPackage::new_with`: the binding factors, group commitment, and
challenge of the commitment list `l` and the message. -/
theorem new_with_spec (L : Lawful inst S sid) (P : S.E) (pk : high.frost.PublicKey) (hpk : PkRep S sid P pk)
    (l : List (Nat × S.E × S.E)) (cv : alloc.vec.Vec high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep S sid) l cv.val) (hn : l.length < 2 ^ 16)
    (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33) :
    high.frost.SigningPackage.new_with inst pk cv msg ⦃ r =>
      (S.groupCommitment P l msg.val = 0 → r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
      (S.groupCommitment P l msg.val ≠ 0 → ∃ p, r = .Ok p ∧ PackRep S sid P l msg.val p) ⦄ := by
  have hlen := hcs.length_eq
  have hcl := L.context_len
  have hcv := L.context_val
  have hel := encodeCommitments_length L l
  have hle := L.elementLen_le
  have hct : S.contextString.length ≤ 32 := by rw [← hcv]; exact hcl
  have hel2 : (S.encodeCommitments l).length ≤ 2 ^ 16 * 98 := by
    rw [hel]; exact Nat.mul_le_mul (by omega) (by omega)
  unfold high.frost.SigningPackage.new_with
  simp only [lift, bind_ok]
  step with hasher_spec L (Array.to_slice (Std.Array.make 3#usize [109#u8, 115#u8, 103#u8])) (by simp)
    as ⟨h0, ha0⟩
  step with L.update _ h0 msg ha0 (by simp [Array.val_to_slice, Slice.length] at hm ⊢; omega) as ⟨h1, ha1⟩
  step with digest_spec L h1 _ ha1 (by simp [Array.val_to_slice, Slice.length] at hm ⊢; omega) as ⟨mh, hmh⟩
  step with hasher_spec L (Array.to_slice (Std.Array.make 3#usize [99#u8, 111#u8, 109#u8])) (by simp)
    as ⟨h2, ha2⟩
  simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref,
    core.slice.Slice.iter, bind_ok]
  step with new_with_loop0_spec L l cv.val hcs (S.contextString ++ comTag)
    (by simp [comTag]; omega) ⟨Slice.from cv.val cv.property, 0⟩ (by simp) (by simp) h2
    (by simpa [Suite.encodeCommitments, comTag, Array.val_to_slice] using ha2) as ⟨h3, ha3⟩
  step with digest_spec L h3 _ ha3 (by simp [comTag]; omega) as ⟨ch, hch⟩
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  exact new_with_loop1_spec L P pk hpk l cv hcs hn msg hm mh ch hmh hch _ _ _ _
    ⟨by simp, by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity]⟩

/-! ## Identifier order -/

/-- An encoded scalar's bytes, the most significant first, as `compare` reads them. -/
def msb (S : Suite) (l : List U8) : List U8 := if S.littleEndian then l.reverse else l

theorem msb_length (S : Suite) (l : List U8) : (msb S l).length = l.length := by
  unfold msb; split <;> simp

theorem msb_serializeScalar (S : Suite) (m : Nat) : msb S (S.serializeScalar m) = (leBytesOf 32 m).reverse := by
  unfold msb Suite.serializeScalar; by_cases h : S.littleEndian <;> simp [h]

theorem beNat_msb (m : Nat) (hm : m < 2 ^ 256) : beNat (leBytesOf 32 m).reverse = m := by
  rw [beNat, List.reverse_reverse, leNat_leBytesOf', Nat.mod_eq_of_lt (by norm_num; omega)]

theorem beNat_lt_of_lex {p xs ys : List U8} {x y : U8} (hl : xs.length = ys.length) (hxy : x.val < y.val) :
    beNat (p ++ x :: xs) < beNat (p ++ y :: ys) := by
  have hx : beNat [x] = x.val := by simp [beNat, leNat]
  have hy : beNat [y] = y.val := by simp [beNat, leNat]
  have h1 : beNat (x :: xs) < beNat (y :: ys) := by
    rw [← List.singleton_append, ← List.singleton_append (x := y), beNat_append, beNat_append, hx, hy, hl]
    have := beNat_lt xs
    rw [hl] at this
    calc x.val * 256 ^ ys.length + beNat xs < (x.val + 1) * 256 ^ ys.length := by rw [add_mul, one_mul]; omega
      _ ≤ y.val * 256 ^ ys.length := Nat.mul_le_mul_right _ hxy
      _ ≤ _ := Nat.le_add_right _ _
  rw [beNat_append, beNat_append]
  simp only [List.length_cons, hl]
  omega

theorem msb_bytes_spec {α : Type} (L : Lawful inst S sid) (a b : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val < 32) (k : U8 → U8 → Result α) (Q : α → Prop)
    (hk : ∀ x y, x = (msb S a.val)[i.val]'(by rw [msb_length]; simpa using hi) →
      y = (msb S b.val)[i.val]'(by rw [msb_length]; simpa using hi) → k x y ⦃ Q ⦄) :
    (do
      let b1 ← inst.LITTLE_ENDIAN
      let j ← if b1 then do let i1 ← high.frost.SCALAR_LEN - 1#usize; i1 - i else ok i
      let x ← Array.index_usize a j
      let y ← Array.index_usize b j
      k x y) ⦃ Q ⦄ := by
  simp only [L.little_ok, bind_ok]
  by_cases hle : S.littleEndian
  · simp only [hle, ↓reduceIte, scalar_len_eq]
    step as ⟨i1, hi1⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    apply hk
    · rw [hx]; simp only [msb, hle, ↓reduceIte, List.getElem_reverse]; congr 1; simp; omega
    · rw [hy]; simp only [msb, hle, ↓reduceIte, List.getElem_reverse]; congr 1; simp; omega
  · simp only [hle, Bool.false_eq_true, ↓reduceIte, bind_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    apply hk
    · rw [hx]; simp only [msb, hle, Bool.false_eq_true, ↓reduceIte]
    · rw [hy]; simp only [msb, hle, Bool.false_eq_true, ↓reduceIte]

/-- `compare` orders encoded scalars as the numbers. -/
theorem compare_spec (L : Lawful inst S sid) (a b : Std.Array U8 32#usize) (m n : Nat)
    (ha : a.val = S.serializeScalar m) (hb : b.val = S.serializeScalar n) (hm : m < 2 ^ 256) (hn : n < 2 ^ 256) :
    high.frost.compare inst a b ⦃ o => o = compare m n ⦄ := by
  have hA := msb_serializeScalar S m
  have hB := msb_serializeScalar S n
  rw [← ha] at hA; rw [← hb] at hB
  have hAl : (msb S a.val).length = 32 := by rw [msb_length]; simp
  have hBl : (msb S b.val).length = 32 := by rw [msb_length]; simp
  have hmA : beNat (msb S a.val) = m := by rw [hA, beNat_msb m hm]
  have hmB : beNat (msb S b.val) = n := by rw [hB, beNat_msb n hn]
  unfold high.frost.compare high.frost.compare_loop
  apply loop.spec_decr_nat (fun r => 32 - r.start.val)
    (fun r => r.end = high.frost.SCALAR_LEN ∧ r.start.val ≤ 32 ∧
      (msb S a.val).take r.start.val = (msb S b.val).take r.start.val)
  · rintro r ⟨hre, hrs, htake⟩
    unfold high.frost.compare_loop.body
    by_cases hlt : r.start.val < 32
    · step with core.iter.range.IteratorRange.next_Usize_some_spec r (by rw [hre, scalar_len_eq]; simpa using hlt)
        as ⟨o, r1, ho, hr1s, hr1e⟩
      subst ho
      simp only
      apply msb_bytes_spec L a b r.start hlt
      intro x y hx hy
      by_cases hxy : x = y
      · subst hxy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨hr1e.trans hre, by omega, ?_, by omega⟩
        rw [hr1s, List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem (show r.start.val < (msb S a.val).length by omega),
          List.getElem?_eq_getElem (show r.start.val < (msb S b.val).length by omega), ← hx, ← hy, htake]
      · have hsA : msb S a.val = (msb S a.val).take r.start.val ++ x :: (msb S a.val).drop (r.start.val + 1) := by
          rw [hx, ← List.drop_eq_getElem_cons, List.take_append_drop]
        have hsB : msb S b.val = (msb S a.val).take r.start.val ++ y :: (msb S b.val).drop (r.start.val + 1) := by
          rw [htake, hy, ← List.drop_eq_getElem_cons, List.take_append_drop]
        have hdl : ((msb S a.val).drop (r.start.val + 1)).length = ((msb S b.val).drop (r.start.val + 1)).length := by
          simp [hAl, hBl]
        have hne : (x != y) = true := by simpa using hxy
        simp only [hne, ↓reduceIte]
        by_cases hlt' : x < y
        · simp only [hlt', ↓reduceIte, WP.spec_ok]
          have := beNat_lt_of_lex (p := (msb S a.val).take r.start.val) hdl hlt'
          rw [← hsA, ← hsB, hmA, hmB] at this
          exact (Nat.compare_eq_lt.2 this).symm
        · simp only [hlt', ↓reduceIte, WP.spec_ok]
          have hyx : y.val < x.val := by
            have h1 : ¬ x.val < y.val := hlt'
            have h2 : x.val ≠ y.val := fun h => hxy (UScalar.eq_of_val_eq h)
            omega
          have := beNat_lt_of_lex (p := (msb S a.val).take r.start.val) hdl.symm hyx
          rw [← hsA, ← hsB, hmA, hmB] at this
          exact (Nat.compare_eq_gt.2 this).symm
    · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by rw [hre, scalar_len_eq]; simp; omega)
        as ⟨o, r1, ho, hr1⟩
      subst ho
      simp only [WP.spec_ok]
      have h32 : r.start.val = 32 := by omega
      rw [h32, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      have hmn : m = n := by rw [← hmA, ← hmB, htake]
      subst hmn
      exact (Nat.compare_eq_eq.2 rfl).symm
  · exact ⟨rfl, by simp, by simp⟩

/-- Commitments in strictly increasing identifier order, as `SigningPackage::new` sorts them. -/
def Sorted (S : Suite) (l : List (Nat × S.E × S.E)) : Prop := l.Pairwise fun a b => a.1 < b.1

/-- `SigningPackage::index`, a binary search: the place of the identifier
`i` in the sorted commitment list. -/
theorem index_spec (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) (p : high.frost.SigningPackage)
    (hcs : List.Forall₂ (ComRep S sid) l p.commitments.val) (hs : Sorted S l)
    (i : Nat) (id : high.frost.Identifier) (hid : IdRep S sid i id) :
    high.frost.SigningPackage.index inst p id ⦃ r =>
      (i ∈ l.map (·.1) → ∃ k : Usize, ∃ hk : k.val < l.length, r = .Ok k ∧ l[k.val].1 = i) ∧
      (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ⦄ := by
  have hlen := hcs.length_eq
  have ho := L.order_le
  have hio := hid.2.2.2
  have hsg : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → l[a].1 < l[b].1 :=
    fun a b ha hb hab => List.pairwise_iff_getElem.1 hs a b ha hb hab
  unfold high.frost.SigningPackage.index high.frost.SigningPackage.index_loop
  apply loop.spec_decr_nat (fun st => st.2.val - st.1.val)
    (fun st => st.1.val ≤ st.2.val ∧ st.2.val ≤ l.length ∧
      (∀ k (hk : k < l.length), k < st.1.val → l[k].1 < i) ∧ (∀ k (hk : k < l.length), st.2.val ≤ k → i < l[k].1))
  · rintro ⟨lo, hi⟩ ⟨hlh, hhl, hlo, hhi⟩
    simp only at hlh hhl hlo hhi ⊢
    unfold high.frost.SigningPackage.index_loop.body
    by_cases hlt : lo.val < hi.val
    · have hlt' : lo < hi := hlt
      simp only [hlt', ↓reduceIte]
      step as ⟨d, hd⟩
      step as ⟨h2, hh2⟩
      step as ⟨mid, hmid⟩
      have hml : mid.val < l.length := by omega
      have hml' : mid.val < p.commitments.val.length := by rw [← hlen]; exact hml
      step as ⟨c, hc⟩
      have hcr : ComRep S sid l[mid.val] c := by
        have := forall₂_getElem hcs hml hml'
        rw [hc]; simpa using this
      step with commitments_identifier_spec L _ c hcr as ⟨id2, hid2, hid2b⟩
      step with compare_spec L id2.bytes id.bytes l[mid.val].1 i hid2b hid.2.1 (by have := hcr.2.2.2.1; omega)
        (by omega) as ⟨o, ho'⟩
      subst ho'
      cases hcmp : compare l[mid.val].1 i
      · have hmi := Nat.compare_eq_lt.1 hcmp
        simp only
        step as ⟨lo1, hlo1⟩
        refine ⟨by omega, hhl, ?_, hhi, by omega⟩
        intro k hk hk'
        rcases (show k < mid.val ∨ k = mid.val by omega) with h | h
        · exact lt_trans (hsg _ _ hk hml h) hmi
        · subst h; exact hmi
      · have hmi := Nat.compare_eq_eq.1 hcmp
        simp only [WP.spec_ok]
        refine ⟨fun _ => ⟨mid, hml, rfl, hmi⟩, fun h => absurd (List.mem_map.2 ⟨l[mid.val], List.getElem_mem hml, hmi⟩) h⟩
      · have hmi := Nat.compare_eq_gt.1 hcmp
        simp only [WP.spec_ok]
        refine ⟨by omega, by omega, hlo, ?_, by omega⟩
        intro k hk hk'
        rcases (show mid.val < k ∨ k = mid.val by omega) with h | h
        · exact lt_trans hmi (hsg _ _ hml hk h)
        · subst h; exact hmi
    · have hlt' : ¬ lo < hi := hlt
      simp only [hlt', ↓reduceIte, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from,
        bind_ok, WP.spec_ok]
      refine ⟨fun hm => ?_, fun _ => trivial⟩
      obtain ⟨c, hc, hci⟩ := List.mem_map.1 hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rcases (show k < lo.val ∨ hi.val ≤ k by omega) with h | h
      · exact absurd hci (Nat.ne_of_lt (hlo k hk h))
      · exact absurd hci (Nat.ne_of_gt (hhi k hk h))
  · refine ⟨by simp, by simp [hlen], by simp, ?_⟩
    intro k hk h; simp at h; omega

/-! ## Interpolating values -/

theorem identifier_eq_spec (i j : Nat) (a b : high.frost.Identifier)
    (ha : IdRep S sid i a) (hb : IdRep S sid j b) (ho : S.order ≤ 2 ^ 256) :
    high.frost.Identifier.Insts.CoreCmpPartialEqIdentifier.eq a b ⦃ r => r = decide (i = j) ⦄ := by
  unfold high.frost.Identifier.Insts.CoreCmpPartialEqIdentifier.eq high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId.eq
  rw [ha.1, hb.1]
  simp only [bind_ok, decide_true, ↓reduceIte]
  apply WP.spec_mono (array_u8_eq_spec a.bytes b.bytes)
  intro r hr
  rw [ha.2.1, hb.2.1] at hr
  have hinj : S.serializeScalar i = S.serializeScalar j ↔ i = j := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg S.scalarNum h
    rwa [scalarNum_serialize, scalarNum_serialize, Nat.mod_eq_of_lt (by have := ha.2.2.2; omega),
      Nat.mod_eq_of_lt (by have := hb.2.2.2; omega)] at this
  rw [hinj] at hr
  cases r <;> simp_all

theorem zmod_mul_cast (S : Suite) [NeZero S.order] (A : ZMod S.order) (x : Nat) (hx : x < S.order) :
    (A * (x : ZMod S.order)).val = A.val * x % S.order := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem zmod_sub_cast (S : Suite) [NeZero S.order] (x i : Nat) (hx : x < S.order) (hi : i < S.order) :
    ((x : ZMod S.order) - i).val = (x + (S.order - i) % S.order) % S.order := by
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hi]

/-- The interpolation loop's state after the first `k` commitments. -/
def LagInv (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) (i : Nat) (cs : List high.frost.Commitments) :
    core.slice.iter.Iter high.frost.Commitments × Sc × Sc → Prop
  | (it, num, den) => it.slice.val = cs ∧ it.i ≤ l.length ∧
    L.ScRep ((((l.take it.i).map (·.1)).filter (· ≠ i)).map fun xj : Nat => (xj : ZMod S.order)).prod.val num ∧
    L.ScRep ((((l.take it.i).map (·.1)).filter (· ≠ i)).map fun xj : Nat => (xj : ZMod S.order) - i).prod.val den

theorem lagrange_loop_spec (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) (cs : List high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep S sid) l cs) (i : Nat) (id : high.frost.Identifier) (hid : IdRep S sid i id)
    (xi : Sc) (hxi : L.ScRep i xi) (it : core.slice.iter.Iter high.frost.Commitments) (num den : Sc)
    (hinv : LagInv L l i cs (it, num, den)) :
    high.frost.SigningPackage.lagrange_loop inst it id xi num den ⦃ r =>
      L.ScRep (((l.map (·.1)).filter (· ≠ i)).map fun xj : Nat => (xj : ZMod S.order)).prod.val r.1 ∧
      L.ScRep (((l.map (·.1)).filter (· ≠ i)).map fun xj : Nat => (xj : ZMod S.order) - i).prod.val r.2 ⦄ := by
  have hlen := hcs.length_eq
  have hgt := L.order_gt
  have hio := hid.2.2.2
  have : NeZero S.order := ⟨by omega⟩
  unfold high.frost.SigningPackage.lagrange_loop
  apply loop.spec_decr_nat (fun st => l.length - st.1.i) (LagInv L l i cs)
  · rintro ⟨it, num, den⟩ ⟨hit, hi, hnum, hden⟩
    simp only
    unfold high.frost.SigningPackage.lagrange_loop.body
    by_cases hlt : it.i < l.length
    · have hlt' : it.i < it.slice.val.length := by rw [hit, ← hlen]; exact hlt
      rw [rind.slice_next_some it hlt']
      simp only [bind_ok]
      have hc : ComRep S sid l[it.i] (it.slice.val[it.i]'hlt') := by
        have := forall₂_getElem hcs hlt (by rw [← hlen]; exact hlt)
        rwa [← List.getElem_of_eq hit hlt'] at this
      have hxo := hc.2.2.2.1
      step with commitments_identifier_spec L _ _ hc as ⟨xj, hxj, hxjb⟩
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
      apply WP.spec_bind (Pₘ := fun b : Bool => b = !decide (l[it.i].1 = i))
      · apply WP.spec_bind (identifier_eq_spec l[it.i].1 i xj id hxj hid L.order_le)
        intro b hb; subst hb; simp
      intro b hb
      subst hb
      have htk : (l.take (it.i + 1)).map (·.1) = (l.take it.i).map (·.1) ++ [l[it.i].1] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append, List.map_singleton]
      by_cases hki : l[it.i].1 = i
      · simp only [hki, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨⟨hit, by simp only; omega, ?_, ?_⟩, by omega⟩
        · simp only
          rw [htk, List.filter_append, List.filter_singleton]
          simp only [hki, ne_eq, not_true_eq_false, decide_false, Bool.cond_false, List.append_nil]
          exact hnum
        · simp only
          rw [htk, List.filter_append, List.filter_singleton]
          simp only [hki, ne_eq, not_true_eq_false, decide_false, Bool.cond_false, List.append_nil]
          exact hden
      · simp only [hki, decide_false, Bool.not_false, ↓reduceIte]
        unfold high.frost.Identifier.scalar
        step with scalar_spec L.toDecodeLawful xj.bytes l[it.i].1 hxjb hxo as ⟨x1, hx1⟩
        step with mul_spec L.toVssLawful _ _ num x1 hnum hx1 as ⟨n1, hn1⟩
        step with L.neg i xi hxi as ⟨t, ht⟩
        step with add_spec L _ _ x1 t hx1 ht as ⟨t1, ht1⟩
        step with mul_spec L.toVssLawful _ _ den t1 hden ht1 as ⟨d1, hd1⟩
        refine ⟨⟨hit, by simp only; omega, ?_, ?_⟩, by omega⟩
        · simp only; rw [htk, List.filter_append]
          simp only [hki, List.filter_singleton, ne_eq, not_false_eq_true, decide_true, Bool.cond_true, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton]
          rw [zmod_mul_cast S _ _ hxo]; exact hn1
        · simp only; rw [htk, List.filter_append]
          simp only [hki, List.filter_singleton, ne_eq, not_false_eq_true, decide_true, Bool.cond_true, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton]
          rw [ZMod.val_mul, zmod_sub_cast S _ _ hxo hio]; exact hd1
    · rw [rind.slice_next_none it (by rw [hit, ← hlen]; omega)]
      simp only [bind_ok]
      refine (WP.spec_ok _).2 ?_
      have hil : it.i = l.length := by omega
      rw [hil, List.take_length] at hnum hden
      exact ⟨hnum, hden⟩
  · exact hinv

/-- `SigningPackage::lagrange`: the participant's interpolating value over
the package's identifiers. -/
theorem lagrange_spec (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) (p : high.frost.SigningPackage)
    (hcs : List.Forall₂ (ComRep S sid) l p.commitments.val) (i : Nat) (id : high.frost.Identifier)
    (hid : IdRep S sid i id) :
    high.frost.SigningPackage.lagrange inst p id ⦃ s => L.ScRep (S.interpolatingValue (l.map (·.1)) i) s ⦄ := by
  have hgt := L.order_gt
  have hio := hid.2.2.2
  have : NeZero S.order := ⟨by omega⟩
  have : Fact S.order.Prime := ⟨L.order_prime⟩
  unfold high.frost.SigningPackage.lagrange high.frost.Identifier.scalar
  step with scalar_spec L.toDecodeLawful id.bytes i hid.2.1 hio as ⟨xi, hxi⟩
  step with scalar_from_u16_spec L.toVssLawful 1#u16 as ⟨one, hone⟩
  simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref,
    core.slice.Slice.iter, bind_ok]
  have hone' : L.ScRep (1 : ZMod S.order).val one := by
    rw [ZMod.val_one'' (by omega)]; simpa using hone
  step with lagrange_loop_spec L l p.commitments.val hcs i id hid xi hxi
    ⟨Slice.from p.commitments.val p.commitments.property, 0⟩ one one
    ⟨by simp, by simp, by simpa using hone', by simpa using hone'⟩ as ⟨num, den, hnum, hden⟩
  have hden0 : ((((l.map (·.1)).filter (· ≠ i)).map fun xj : Nat => (xj : ZMod S.order) - i).prod) ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨xj, hxj, h⟩ := List.mem_map.1 h0
    obtain ⟨hxl, hne⟩ := List.mem_filter.1 hxj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hxl
    have hco : c.1 < S.order := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact (forall₂_getElem hcs hk (by rw [← hcs.length_eq]; exact hk)).2.2.2.1
    apply of_decide_eq_true hne
    have := sub_eq_zero.1 h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hco, Nat.mod_eq_of_lt hio] at this
    exact this
  step with L.invert _ den hden (by rwa [ne_eq, ZMod.val_eq_zero]) as ⟨t, ht⟩
  step with mul_spec L.toVssLawful _ _ num t hnum ht as ⟨r, hr⟩
  unfold Suite.interpolatingValue
  rw [ZMod.val_mul]
  rw [ZMod.natCast_zmod_val] at hr
  exact hr

/-! ## Signature shares -/

/-- A signature share of the participant `i`, with the scalar `z`. -/
def SigShareRep (S : Suite) (sid : high.frost.SuiteId) (i z : Nat) (s : high.frost.SignatureShare) : Prop :=
  s.suite = sid ∧ s.bytes.val.map (·.val) = [S.serializeScalar i, S.serializeScalar z] ∧ 0 < i ∧ i < S.order ∧
    z < S.order

theorem comBytes_inj (L : Lawful inst S sid) {c c' : Nat × S.E × S.E}
    (hc : c.1 < S.order ∧ c.2.1 ≠ 0 ∧ c.2.2 ≠ 0) (hc' : c'.1 < S.order ∧ c'.2.1 ≠ 0 ∧ c'.2.2 ≠ 0)
    (h : comBytes S c = comBytes S c') : c = c' := by
  have p := comBytes_parts L.toDecodeLawful c
  have p' := comBytes_parts L.toDecodeLawful c'
  have h1 : S.serializeScalar c.1 = S.serializeScalar c'.1 := by rw [← p.2.1, ← p'.2.1, h]
  have h2 : S.serialize c.2.1 = S.serialize c'.2.1 := by rw [← p.2.2.1, ← p'.2.2.1, h]
  have h3 : S.serialize c.2.2 = S.serialize c'.2.2 := by rw [← p.2.2.2, ← p'.2.2.2, h]
  have ho := L.order_le
  have e1 : c.1 = c'.1 := by
    have := congrArg S.scalarNum h1
    rwa [scalarNum_serialize, scalarNum_serialize, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Prod.ext e1 (Prod.ext (serialize_inj L.toDecodeLawful hc.2.1 hc'.2.1 h2) (serialize_inj L.toDecodeLawful hc.2.2 hc'.2.2 h3))

theorem suite_eq_self (sid : high.frost.SuiteId) : ∃ s, high.frost.SuiteId.suite sid = ok s ∧
    high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq s s = ok true := by
  have h : ∀ s, high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq s s = ok true := fun s => by
    simp [high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq, high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId.eq]
  cases sid <;> exact ⟨_, rfl, h _⟩

theorem commitments_eq_spec (L : Lawful inst S sid) (c c' : Nat × S.E × S.E) (x x' : high.frost.Commitments)
    (hx : ComRep S sid c x) (hx' : ComRep S sid c' x') :
    high.frost.Commitments.Insts.CoreCmpPartialEqCommitments.eq x x' ⦃ r => r = true ↔ c = c' ⦄ := by
  obtain ⟨s, hs, hss⟩ := suite_eq_self sid
  unfold high.frost.Commitments.Insts.CoreCmpPartialEqCommitments.eq high.frost.Commitments.impl.suite
    high.frost.Commitments.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [hx.1, hx'.1]
  simp only [hs, bind_ok, hss, ↓reduceIte]
  step with as_ref_spec _ _ (comRep_padded L hx) as ⟨s2, hs2⟩
  step with as_ref_spec _ _ (comRep_padded L hx') as ⟨s3, hs3⟩
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s2 s3 (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, hs2, hs3]
  exact ⟨comBytes_inj L ⟨hx.2.2.2.1, hx.2.2.2.2⟩ ⟨hx'.2.2.2.1, hx'.2.2.2.2⟩, fun h => h ▸ rfl⟩

theorem sorted_getElem_eq {l : List (Nat × S.E × S.E)} (hs : Sorted S l) {c : Nat × S.E × S.E} (hc : c ∈ l)
    {k : Nat} (hk : k < l.length) (hkc : l[k].1 = c.1) : l[k] = c := by
  obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hc
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd hkc (Nat.ne_of_lt (List.pairwise_iff_getElem.1 hs k k' hk hk' h))
  · subst h; rfl
  · exact absurd hkc (Nat.ne_of_gt (List.pairwise_iff_getElem.1 hs k' k hk' hk h))

theorem lookup_sorted (f : Nat × S.E × S.E → Nat) : ∀ {l : List (Nat × S.E × S.E)} (_ : Sorted S l) {k : Nat}
    (hk : k < l.length), (l.map fun c => (c.1, f c)).lookup l[k].1 = some (f l[k])
  | [], _, _, hk => absurd hk (by simp)
  | c :: l, hs, 0, _ => by simp
  | c :: l, hs, k + 1, hk => by
    obtain ⟨hc, hs'⟩ := List.pairwise_cons.1 hs
    have hk' : k < l.length := by simpa using hk
    have hne : (l[k].1 == c.1) = false := by simpa using Nat.ne_of_gt (hc _ (List.getElem_mem hk'))
    simp only [List.map_cons, List.getElem_cons_succ, List.lookup, hne]
    exact lookup_sorted f hs' hk'

/-- `SigningNonces::sign_with`: RFC 9591's `sign` for the participant `i`,
refusing a package without `i` or with other commitments for it. -/
theorem sign_with_spec (L : Lawful inst S sid) (i sk : Nat) (P : S.E) (t d e : Nat)
    (n : high.frost.SigningNonces) (hn : NoncesRep S sid i sk P d e n)
    (share : high.frost.SigningShare) (hs : ShareRep S sid i sk P t share)
    (l : List (Nat × S.E × S.E)) (msg : List U8) (p : high.frost.SigningPackage)
    (hp : PackRep S sid P l msg p) (hsort : Sorted S l) :
    high.frost.SigningNonces.sign_with inst n share p ⦃ r =>
      (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
      (i ∈ l.map (·.1) → (i, d • S.generator, e • S.generator) ∉ l →
        r = .Err (.KeyRejected .MismatchedCommitments)) ∧
      ((i, d • S.generator, e • S.generator) ∈ l →
        ∃ z s, S.sign i sk P d e msg l = some z ∧ r = .Ok s ∧ SigShareRep S sid i z s) ⦄ := by
  obtain ⟨-, -, hcs, hbf, -, -, hch, hco⟩ := hp
  have hlen := hcs.length_eq
  have hbl : (S.bindingFactors P l msg).length = l.length := by simp [Suite.bindingFactors]
  have hbl' := hbf.length_eq
  have hid := hs.2.1
  unfold high.frost.SigningNonces.sign_with
  step with index_spec L l p hcs hsort i share.identifier hid as ⟨r, hr1, hr2⟩
  by_cases hmem : i ∈ l.map (·.1)
  · obtain ⟨k, hk, rfl, hki⟩ := hr1 hmem
    have hk' : k.val < p.commitments.val.length := by omega
    have hck : ComRep S sid l[k.val] (p.commitments.val[k.val]) := forall₂_getElem hcs hk hk'
    have hcn := hn.2.2.2.2.2.2.2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, Slice.from_val,
      List.getElem?_eq_getElem hk', core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqShared.eq]
    apply WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ l[k.val] ≠ (i, d • S.generator, e • S.generator))
    · apply WP.spec_bind (commitments_eq_spec L _ _ _ _ hck hcn)
      intro b hb
      simp only [WP.spec_ok]
      cases b <;> simp_all
    intro b hb
    by_cases hmc : l[k.val] = (i, d • S.generator, e • S.generator)
    · have hb' : b = false := by cases b <;> simp_all
      subst hb'
      have hin : (i, d • S.generator, e • S.generator) ∈ l := hmc ▸ List.getElem_mem hk
      have hk2 : k.val < p.binding_factors.val.length := by omega
      have hk3 : k.val < (S.bindingFactors P l msg).length := by omega
      have hrho := forall₂_getElem hbf hk3 hk2
      simp only [Bool.false_eq_true, ↓reduceIte,
        List.getElem?_eq_getElem hk2, core.option.Option.ok_or, bind_ok]
      step with scalar_spec L.toDecodeLawful _ _ hrho.1 hrho.2 as ⟨rho, hrho'⟩
      step with scalar_spec L.toDecodeLawful _ _ hch hco as ⟨c, hc⟩
      step with lagrange_spec L l p hcs i share.identifier hid as ⟨lam, hlam⟩
      step with mul_spec L.toVssLawful _ _ lam c hlam hc as ⟨t0, ht0⟩
      step with scalar_spec L.toDecodeLawful _ _ hs.2.2.1 hs.2.2.2.1 as ⟨t1, ht1⟩
      step with scalar_spec L.toDecodeLawful _ _ hn.2.2.2.2.1 hn.2.2.2.2.2.2.1 as ⟨t2, ht2⟩
      step with scalar_spec L.toDecodeLawful _ _ hn.2.2.2.1 hn.2.2.2.2.2.1 as ⟨t3, ht3⟩
      step with L.mul_add _ _ _ t2 rho t3 ht2 hrho' ht3 as ⟨t4, ht4⟩
      step with L.mul_add _ _ _ t0 t1 t4 ht0 ht1 ht4 as ⟨z, hz⟩
      simp only [L.suite_ok, bind_ok]
      step with L.scalar_to_bytes _ z hz as ⟨a, ha⟩
      simp only [low.ct.into_public, bind_ok, WP.spec_ok]
      refine ⟨fun h => absurd hmem h, fun _ h => absurd hin h, fun _ =>
        ⟨(S.interpolatingValue (l.map (·.1)) i * S.challenge (S.groupCommitment P l msg) P msg % S.order * sk +
          (e * (S.bindingFactors P l msg)[k.val].2 + d) % S.order) % S.order, _, ?_, rfl, rfl, ?_, hid.2.2.1,
        hid.2.2.2, Nat.mod_lt _ (by have := L.order_gt; omega)⟩⟩
      · have hlk : (S.bindingFactors P l msg).lookup i = some ((S.bindingFactors P l msg)[k.val]).2 := by
          rw [← hki]
          simp only [Suite.bindingFactors, List.getElem_map]
          exact lookup_sorted _ hsort hk
        rw [Suite.sign, hlk, Option.map_some]
        congr 1
        have h1 : Nat.ModEq S.order
            ((S.interpolatingValue (l.map (·.1)) i * S.challenge (S.groupCommitment P l msg) P msg % S.order) * sk +
              (e * (S.bindingFactors P l msg)[k.val].2 + d) % S.order)
            (S.interpolatingValue (l.map (·.1)) i * S.challenge (S.groupCommitment P l msg) P msg * sk +
              (e * (S.bindingFactors P l msg)[k.val].2 + d)) :=
          Nat.ModEq.add (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)) (Nat.mod_modEq _ _)
        have h2 : S.interpolatingValue (l.map (·.1)) i * S.challenge (S.groupCommitment P l msg) P msg * sk +
            (e * (S.bindingFactors P l msg)[k.val].2 + d) =
            d + e * (S.bindingFactors P l msg)[k.val].2 +
              S.interpolatingValue (l.map (·.1)) i * sk * S.challenge (S.groupCommitment P l msg) P msg := by ring
        rw [h2] at h1
        exact h1.symm
      · simp [ha, hid.2.1]
    · have hb' : b = true := by cases b <;> simp_all
      subst hb'
      simp only [↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from,
        bind_ok, WP.spec_ok]
      refine ⟨fun h => absurd hmem h, fun _ _ => trivial, fun hin => absurd (sorted_getElem_eq hsort hin hk hki) hmc⟩
  · rw [hr2 hmem]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    have hn' : ∀ x y, (i, x, y) ∉ l := fun x y h => hmem (List.mem_map.2 ⟨_, h, rfl⟩)
    exact ⟨fun x y h => absurd h (hn' x y), hn' _ _⟩

/-! ## Aggregation -/

theorem sigShare_byte (i z : Nat) (s : high.frost.SignatureShare) (hs : SigShareRep S sid i z s) :
    s.bytes.val[0]!.val = S.serializeScalar i ∧ s.bytes.val[1]!.val = S.serializeScalar z := by
  have hl : s.bytes.val.length = 2 := s.bytes.property
  have h0 := List.getElem_of_eq hs.2.1 (show 0 < (s.bytes.val.map (·.val)).length by simp [hl])
  have h1 := List.getElem_of_eq hs.2.1 (show 1 < (s.bytes.val.map (·.val)).length by simp [hl])
  simp only [List.getElem_map, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  rw [getElem!_pos s.bytes.val 0 (by omega), getElem!_pos s.bytes.val 1 (by omega)]
  exact ⟨h0, h1⟩

theorem signatureShare_identifier_spec (i z : Nat) (s : high.frost.SignatureShare) (hs : SigShareRep S sid i z s) :
    high.frost.SignatureShare.identifier s ⦃ id => IdRep S sid i id ⦄ := by
  have hb := sigShare_byte i z s hs
  have hl : s.bytes.val.length = 2 := s.bytes.property
  unfold high.frost.SignatureShare.identifier
  step as ⟨a, ha⟩
  refine ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1⟩
  rw [ha, ← hb.1, getElem!_pos s.bytes.val 0 (by omega)]

theorem signatureShare_z_spec (L : Lawful inst S sid) (i z : Nat) (s : high.frost.SignatureShare)
    (hs : SigShareRep S sid i z s) :
    high.frost.SignatureShare.z inst s ⦃ t => L.ScRep z t ⦄ := by
  have hb := sigShare_byte i z s hs
  have hl : s.bytes.val.length = 2 := s.bytes.property
  unfold high.frost.SignatureShare.z
  step as ⟨a, ha⟩
  exact scalar_spec L.toDecodeLawful a z (by rw [ha, ← hb.2, getElem!_pos s.bytes.val 1 (by omega)]) hs.2.2.2.2

theorem sorted_nodup {l : List (Nat × S.E × S.E)} (hs : Sorted S l) : (l.map (·.1)).Nodup :=
  (List.pairwise_map.2 hs).imp Nat.ne_of_lt

/-- What `SigningPackage::aggregate_with` returns for the shares `zs` of
the participants and their scalars. -/
def AggPost (S : Suite) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8) (zs : List (Nat × Nat))
    (r : core.result.Result high.frost.Signature error.Error) : Prop :=
  ((zs.map (·.1)).Perm (l.map (·.1)) →
    (S.verify msg (S.groupCommitment P l msg) (S.aggregateZ (zs.map (·.2))) P →
      ∃ sig : high.frost.Bytes 65#usize, r = .Ok sig ∧
        Padded sig (S.signature (S.groupCommitment P l msg) (S.aggregateZ (zs.map (·.2))))) ∧
    (¬ S.verify msg (S.groupCommitment P l msg) (S.aggregateZ (zs.map (·.2))) P → r = .Err .BadSignature)) ∧
  (¬ (zs.map (·.1)).Perm (l.map (·.1)) → ∃ e, r = .Err e)

/-- The aggregation loop's state after the first `j` shares. -/
def AggInv (L : Lawful inst S sid) (l : List (Nat × S.E × S.E)) (zs : List (Nat × Nat))
    (shs : List high.frost.SignatureShare) :
    core.slice.iter.Iter high.frost.SignatureShare × alloc.vec.Vec Bool × Sc → Prop
  | (it, seen, z) => it.slice.val = shs ∧ it.i ≤ zs.length ∧
    seen.val = l.map (fun c => decide (c.1 ∈ (zs.take it.i).map (·.1))) ∧
    ((zs.take it.i).map (·.1)).Nodup ∧ (∀ x ∈ (zs.take it.i).map (·.1), x ∈ l.map (·.1)) ∧
    L.ScRep (((zs.take it.i).map (·.2)).sum % S.order) z

theorem not_perm_of_dup {zs : List (Nat × Nat)} {l : List (Nat × S.E × S.E)} (hs : Sorted S l) {j : Nat}
    (hj : j < zs.length) (hdup : zs[j].1 ∈ (zs.take j).map (·.1)) : ¬ (zs.map (·.1)).Perm (l.map (·.1)) := by
  intro hp
  have hnd := hp.nodup_iff.2 (sorted_nodup hs)
  rw [← List.take_append_drop j zs, List.drop_eq_getElem_cons hj, List.map_append, List.map_cons] at hnd
  have hsub : List.Sublist [zs[j].1, zs[j].1] ((zs.take j).map (·.1) ++ zs[j].1 :: (zs.drop (j + 1)).map (·.1)) :=
    List.Sublist.append (List.singleton_sublist.2 hdup) (List.Sublist.cons_cons _ (List.nil_sublist _))
  exact (List.nodup_iff_sublist.1 hnd) _ hsub

theorem aggregate_loop_spec (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8)
    (p : high.frost.SigningPackage) (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (zs : List (Nat × Nat)) (shs : List high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep S sid iz.1 iz.2 s) zs shs) (hzl : zs.length = l.length)
    (it : core.slice.iter.Iter high.frost.SignatureShare) (seen : alloc.vec.Vec Bool) (z : Sc)
    (hinv : AggInv L l zs shs (it, seen, z)) :
    high.frost.SigningPackage.aggregate_with_loop inst it p seen z ⦃ r => AggPost S P l msg zs r ⦄ := by
  obtain ⟨hps, hpk, hcs, hbf, hR, hgc, hch, hco⟩ := hp
  have hlen := hsh.length_eq
  have hle := L.elementLen_le
  have hpos := L.elementLen_pos
  unfold high.frost.SigningPackage.aggregate_with_loop
  apply loop.spec_decr_nat (fun st => zs.length - st.1.i) (AggInv L l zs shs)
  · rintro ⟨it, seen, z⟩ ⟨hit, hi, hseen, hnd, hsub, hz⟩
    simp only
    unfold high.frost.SigningPackage.aggregate_with_loop.body
    by_cases hlt : it.i < zs.length
    · have hlt' : it.i < it.slice.val.length := by rw [hit, ← hlen]; exact hlt
      rw [rind.slice_next_some it hlt']
      simp only [bind_ok]
      have hs : SigShareRep S sid zs[it.i].1 zs[it.i].2 (it.slice.val[it.i]'hlt') := by
        have := forall₂_getElem hsh hlt (by rw [← hlen]; exact hlt)
        rwa [← List.getElem_of_eq hit hlt'] at this
      have hzmem : zs[it.i].1 ∈ zs.map (·.1) := List.mem_map.2 ⟨_, List.getElem_mem hlt, rfl⟩
      step with signatureShare_identifier_spec _ _ _ hs as ⟨id, hid⟩
      step with index_spec L l p hcs hsort _ id hid as ⟨r, hr1, hr2⟩
      by_cases hmem : zs[it.i].1 ∈ l.map (·.1)
      · obtain ⟨k, hk, rfl, hki⟩ := hr1 hmem
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hkl : k.val < seen.val.length := by rw [hseen]; simpa using hk
        step as ⟨b, hb⟩
        have hb' : b = decide (zs[it.i].1 ∈ (zs.take it.i).map (·.1)) := by
          rw [hb]; simp only [hseen, List.getElem_map, hki]
        by_cases hdup : zs[it.i].1 ∈ (zs.take it.i).map (·.1)
        · have hb1 : b = true := by rw [hb']; simpa using hdup
          simp only [hb1, ↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from,
            bind_ok, WP.spec_ok]
          exact ⟨fun hp => absurd hp (not_perm_of_dup hsort hlt hdup), fun _ => ⟨_, rfl⟩⟩
        · have hb1 : b = false := by rw [hb']; simpa using hdup
          simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          step as ⟨x, back, hx, hback⟩
          step with signatureShare_z_spec L _ _ _ hs as ⟨t, ht⟩
          step with add_spec L _ _ z t hz ht as ⟨z1, hz1⟩
          have htk : (zs.take (it.i + 1)) = zs.take it.i ++ [zs[it.i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
          refine ⟨⟨hit, by simp only; omega, ?_, ?_, ?_, ?_⟩, by omega⟩
          · simp only
            rw [hback, htk]
            apply List.ext_getElem (by simp [hseen])
            intro m h1 h2
            simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, hseen, List.getElem_map, List.map_append,
              List.map_singleton, List.mem_append, List.mem_singleton]
            by_cases hm : k.val = m
            · subst hm; simp [hki]
            · have hlm : m < l.length := by simpa using h2
              have hne : l[m].1 ≠ zs[it.i].1 := by
                rw [← hki]
                intro h
                rcases lt_trichotomy m k.val with h' | h' | h'
                · exact absurd h (Nat.ne_of_lt (List.pairwise_iff_getElem.1 hsort m k.val hlm hk h'))
                · exact hm h'.symm
                · exact absurd h (Nat.ne_of_gt (List.pairwise_iff_getElem.1 hsort k.val m hk hlm h'))
              simp [hm, hne]
          · simp only
            rw [htk, List.map_append, List.map_singleton]
            exact List.nodup_append_comm.1 (List.nodup_cons.2 ⟨hdup, hnd⟩)
          · simp only
            rw [htk, List.map_append, List.map_singleton]
            intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact hsub y hy
            · rw [List.mem_singleton.1 hy]; exact hmem
          · simp only
            rw [htk, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← Nat.mod_add_mod]
            exact hz1
      · rw [hr2 hmem]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          AggPost]
        intro hp
        exact absurd (hp.mem_iff.1 hzmem) hmem
    · have hil : it.i = zs.length := by omega
      rw [rind.slice_next_none it (by rw [hit, ← hlen]; omega)]
      simp only [bind_ok]
      rw [hil, List.take_length] at hseen hnd hsub hz
      have hperm : (zs.map (·.1)).Perm (l.map (·.1)) :=
        (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [hzl])
      have hRl := L.serialize_len (S.groupCommitment P l msg)
      unfold high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
      step with as_ref_spec p.group_commitment _ (padded_holds hgc (by rw [hRl]; simp; omega)) as ⟨sR, hsR⟩
      step with element_spec L.toVssLawful _ sR hsR hR as ⟨eR, heR⟩
      step with as_ref_spec p.public_key.bytes _ (padded_holds hpk.2.1 (by rw [L.serialize_len]; simp; omega))
        as ⟨sP, hsP⟩
      step with element_spec L.toVssLawful P sP hsP hpk.2.2 as ⟨eP, heP⟩
      step with scalar_spec L.toDecodeLawful p.challenge _ hch hco as ⟨c, hc⟩
      step with check_equation_spec L _ _ z c hz hc P _ eP eR heP hpk.2.2 heR hR as ⟨r1, hr1a, hr1b⟩
      by_cases hv : S.verify msg (S.groupCommitment P l msg) (S.aggregateZ (zs.map (·.2))) P
      · rw [hr1a hv]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, L.elementLen_ok, scalar_len_eq]
        step as ⟨i1, hi1⟩
        unfold high.frost.Bytes.zeroed
        simp only [bind_ok]
        step with as_mut_spec { bytes := Std.Array.repeat 65#usize 0#u8, len := i1 } (by simp; omega)
          as ⟨s2, back, hs2, hback⟩
        step with core.slice.Slice.split_at_mut.spec s2 L.elementLen (by rw [hs2]; omega)
          as ⟨rop, zop, sb, hrl, hzl', _, _, hsb⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ rop sR
          (by simp only [Slice.length] at hrl ⊢; rw [hrl, hsR, hRl]) as ⟨r2, hr2⟩
        step with L.scalar_to_bytes _ z hz as ⟨a, ha⟩
        simp only [lift, bind_ok]
        step with core.slice.Slice.copy_from_slice.step_spec _ zop a.to_slice
          (by rw [hzl', hs2]; simp [Slice.length, Array.val_to_slice, ha, serializeScalar_len]; omega) as ⟨z2, hz2⟩
        unfold AggPost
        refine ⟨fun _ => ⟨fun _ => ⟨_, rfl, ?_⟩, fun h => absurd hv h⟩, fun h => absurd hperm h⟩
        obtain ⟨hx, hxl⟩ := hsb r2 z2 (by rw [hr2, Slice.length, hsR, hRl])
          (by rw [hz2, hs2]; simp [Slice.length, Array.val_to_slice, ha, serializeScalar_len]; omega)
        obtain ⟨hb1, hb2⟩ := hback (sb (r2, z2)) (by rw [hxl, hs2])
        have hsl : (S.signature (S.groupCommitment P l msg) (S.aggregateZ (zs.map (·.2)))).length = i1.val := by
          simp [Suite.signature, hRl, serializeScalar_len, hi1]
        refine ⟨by rw [hb1, hsl], ?_⟩
        rw [hb2, hx, hr2, hz2, Array.val_to_slice, hsR, ha, repeat_drop, ← hsl]
        simp [Suite.signature, Suite.aggregateZ]
      · rw [hr1b hv]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          AggPost, hv, hperm]
  · exact hinv

/-- `SigningPackage::aggregate_with`: RFC 9591's `aggregate` of one share
for each participant, verified. -/
theorem aggregate_with_spec (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8)
    (p : high.frost.SigningPackage) (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (zs : List (Nat × Nat)) (shares : Slice high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep S sid iz.1 iz.2 s) zs shares.val) (hzl : zs.length = l.length) :
    high.frost.SigningPackage.aggregate_with inst p shares ⦃ r => AggPost S P l msg zs r ⦄ := by
  have hlen := hsh.length_eq
  unfold high.frost.SigningPackage.aggregate_with
  step as ⟨seen, hseen, _⟩
  step with scalar_from_u16_spec L.toVssLawful 0#u16 as ⟨z0, hz0⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  refine aggregate_loop_spec L P l msg p hp hsort zs shares.val hsh hzl _ seen z0
    ⟨rfl, by simp, ?_, by simp, by simp, by simpa using hz0⟩
  rw [hseen]
  simp [← hlen, hzl]

/-! ## Share verification -/

/-- `SigningPackage::verify_share_with`: RFC 9591's `verify_signature_share`
of the participant `i`, refusing an identity public key share or
commitment share. -/
theorem verify_share_with_spec (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8)
    (p : high.frost.SigningPackage) (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (i z : Nat) (share : high.frost.SignatureShare) (hs : SigShareRep S sid i z share)
    (Cs : List S.E) (v : high.frost.VssCommitment) (hv : VssRep S sid Cs v) :
    high.frost.SigningPackage.verify_share_with inst p share v ⦃ r =>
      (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
      (∀ c ∈ l, c.1 = i →
        (S.publicShare Cs i ≠ 0 ∧ c.2.1 + ((S.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
            S.verifyShare i (S.publicShare Cs i) c.2.1 c.2.2 z P l msg → r = .Ok ()) ∧
        (¬ (S.publicShare Cs i ≠ 0 ∧ c.2.1 + ((S.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
            S.verifyShare i (S.publicShare Cs i) c.2.1 c.2.2 z P l msg) → r = .Err .BadSignature)) ⦄ := by
  obtain ⟨-, hpk, hcs, hbf, hR, hgc, hch, hco⟩ := hp
  have hlen := hcs.length_eq
  have hbl : (S.bindingFactors P l msg).length = l.length := by simp [Suite.bindingFactors]
  have hbl' := hbf.length_eq
  unfold high.frost.SigningPackage.verify_share_with
  step with signatureShare_identifier_spec _ _ _ hs as ⟨id, hid⟩
  step with index_spec L l p hcs hsort i id hid as ⟨r, hr1, hr2⟩
  by_cases hmem : i ∈ l.map (·.1)
  · obtain ⟨k, hk, rfl, hki⟩ := hr1 hmem
    have hk' : k.val < p.commitments.val.length := by omega
    have hk2 : k.val < p.binding_factors.val.length := by omega
    have hk3 : k.val < (S.bindingFactors P l msg).length := by omega
    have hck : ComRep S sid l[k.val] (p.commitments.val[k.val]) := forall₂_getElem hcs hk hk'
    have hrho := forall₂_getElem hbf hk3 hk2
    have huniq : ∀ c ∈ l, c.1 = i → c = l[k.val] := fun c hc hci =>
      (sorted_getElem_eq hsort hc hk (hki.trans hci.symm)).symm
    have hlk : ((S.bindingFactors P l msg).lookup i).getD 0 = ((S.bindingFactors P l msg)[k.val]).2 := by
      rw [← hki]
      simp only [Suite.bindingFactors, List.getElem_map]
      rw [lookup_sorted _ hsort hk]
      rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with public_share_spec L.toVssLawful Cs v hv i id hid as ⟨o, ho1, ho2⟩
    by_cases hPK : S.publicShare Cs i = 0
    · rw [ho1 hPK]
      simp [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, hPK,
        hmem]
    · obtain ⟨ePK, rfl, hePK⟩ := ho2 hPK
      simp only [core.option.Option.ok_or, bind_ok,
        alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        Slice.from_val, List.getElem?_eq_getElem hk']
      step with commitments_elements_spec L _ _ hck as ⟨a, D, F, ha, hD, hF⟩
      subst ha
      step as ⟨D', hD'⟩
      step as ⟨F', hF'⟩
      simp [Std.Array.make] at hD' hF'
      subst D' F'
      simp only [List.getElem?_eq_getElem hk2]
      step with scalar_from_u16_spec L.toVssLawful 1#u16 as ⟨one, hone⟩
      step with scalar_spec L.toDecodeLawful _ _ hrho.1 hrho.2 as ⟨rho, hrho'⟩
      have hnz := hck.2.2.2.2
      step with L.public_mul_sum (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (E × Sc) 2#usize)
        (Std.Array.make 2#usize [(D, one), (F, rho)] (by simp)) _ (rind.array_into_iter _) _ (rind.yields_array _)
        [(l[k.val].2.1, 1), (l[k.val].2.2, ((S.bindingFactors P l msg)[k.val]).2)]
        (by exact List.Forall₂.cons ⟨hD, by simpa using hone⟩ (List.Forall₂.cons ⟨hF, hrho'⟩ List.Forall₂.nil))
        (by
          intro pn hpn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpn
          rcases hpn with h | h <;> rw [h]
          · exact hnz.1
          · exact hnz.2) as ⟨o3, ho3a, ho3b⟩
      have hfold : [(l[k.val].2.1, 1), (l[k.val].2.2, ((S.bindingFactors P l msg)[k.val]).2)].foldl
          (fun M (pn : S.E × Nat) => pn.2 • pn.1 + M) 0 =
          l[k.val].2.1 + ((S.bindingFactors P l msg)[k.val]).2 • l[k.val].2.2 := by
        simp only [List.foldl_cons, List.foldl_nil, one_smul, add_zero]; abel
      rw [hfold] at ho3a ho3b
      by_cases hC : l[k.val].2.1 + ((S.bindingFactors P l msg)[k.val]).2 • l[k.val].2.2 = 0
      · rw [ho3a hC]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, hmem]
        intro a D' F' hc hai _ hne
        have h := huniq (a, D', F') hc hai
        have h1 : D' = l[k.val].2.1 := by rw [← h]
        have h2 : F' = l[k.val].2.2 := by rw [← h]
        rw [h1, h2, hlk] at hne
        exact absurd hC hne
      · obtain ⟨eC, rfl, heC⟩ := ho3b hC
        simp only [bind_ok]
        step with commitments_identifier_spec L _ _ hck as ⟨id2, hid2, _⟩
        step with scalar_spec L.toDecodeLawful _ _ hch hco as ⟨c, hc⟩
        step with lagrange_spec L l p hcs _ id2 hid2 as ⟨lam, hlam⟩
        step with mul_spec L.toVssLawful _ _ c lam hc hlam as ⟨c', hc'⟩
        step with signatureShare_z_spec L _ _ _ hs as ⟨t2, ht2⟩
        apply WP.spec_mono (check_equation_spec L _ _ t2 c' ht2 hc' _ _ ePK eC hePK hPK heC hC)
        rintro r ⟨hra, hrb⟩
        refine ⟨fun h => absurd hmem h, fun c' hc hci => ?_⟩
        rw [huniq c' hc hci, hlk]
        rw [hki] at hra hrb
        unfold Suite.verifyShare
        rw [hlk]
        exact ⟨fun _ _ h => hra h, fun h => hrb (fun h' => h ⟨hPK, hC, h'⟩)⟩
  · rw [hr2 hmem]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    intro a D' F' hc hai
    exact absurd (List.mem_map.2 ⟨(a, D', F'), hc, hai⟩) hmem

end rind.x86_64.Frost
