module
public import Rind.Der.Funs
public import Rind.Bytes
public import Rind.Core.Num
public import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# DER ECDSA signatures

`der_to_fixed`, which `ecdsa::VerifyingKey::verify_asn1` and
`verify_asn1_digest` call on every target, takes a DER `Ecdsa-Sig-Value` to
the fixed-length `r || s` that ECDSA verification takes. The translation of
it and the ASN.1 parsing it calls, `Rind.Der.Funs`, is the one every target's
translation links; its usizes are Aeneas's, of either width.

The first part states each function of that translation as a pure reader
over byte lists (`readLen`, `readTlv`, `readInt`, `readSig`, `derToFixed`):
each returns `ok` on every input, so no input panics or diverges, and its
work is a fixed number of steps over the input, with no loop. The second
states DER, X.690's distinguished encoding, as an encoder (`derSig`), and
proves that the reader accepts exactly that encoding of two nonnegative
integers that fit, and gives them back: `der_to_fixed_correct`.
-/

namespace rind.der

/-- `der::read_len`: X.690's definite length octets, in the short form
below 128 and the long form of one or two octets above, each only in its
fewest octets. -/
def readLen : List U8 → Option (Nat × List U8)
  | [] => none
  | b :: t =>
    if b.val < 128 then some (b.val, t)
    else if b.val = 129 then
      match t with
      | [] => none
      | c :: t => if c.val < 128 then none else some (c.val, t)
    else if b.val = 130 then
      match t with
      | c :: d :: t => if c.val * 256 + d.val < 256 then none else some (c.val * 256 + d.val, t)
      | _ => none
    else none

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

theorem split_first_nil {T : Type} {s : Slice T} (h : s.val = []) :
    core.slice.Slice.split_first s = ok none := by
  unfold core.slice.Slice.split_first
  split <;> rename_i h' <;> simp_all

theorem split_first_cons {T : Type} {s : Slice T} {x : T} {rest : List T} (h : s.val = x :: rest) :
    ∃ t : Slice T, core.slice.Slice.split_first s = ok (some (x, t)) ∧ t.val = rest := by
  unfold core.slice.Slice.split_first
  split <;> rename_i h' <;> simp_all

/-- A cursor function's result `x` on input `l` is what reader `R` makes of
`l`, the value seen through `f`: the same value and rest when it reads one,
and a refusal when it does not. -/
def Takes {T α : Type} (R : List U8 → Option (α × List U8)) (f : T → α) (l : List U8)
    (x : core.result.Result (T × Slice U8) high.asn1.Error) : Prop :=
  match x with
  | .Ok (v, rest) => R l = some (f v, rest.val)
  | .Err _ => R l = none

@[local simp] theorem val_129 : (129#u8).val = 129 := rfl
@[local simp] theorem val_130 : (130#u8).val = 130 := rfl

/-- Aeneas's usize, of 32 or 64 bits, holds any two-octet length. -/
theorem usize_size_ge : 65536 ≤ Usize.size := by
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]

theorem read_len_spec (input : Slice U8) :
    high.asn1.der.read_len input ⦃ x => Takes readLen (·.val) input.val x ⦄ := by
  unfold high.asn1.der.read_len
  rcases hp : input.val with _ | ⟨b, t⟩
  · simp [split_first_nil hp, core.option.Option.ok_or, Takes, readLen]
  obtain ⟨s1, h1, hs1⟩ := split_first_cons hp
  simp only [h1, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hb : b.val < 128
  · have hb' : b.val ≤ 127 := by omega
    simp [hb', Takes, readLen, hb, lift, hs1]
  have hb' : ¬ b.val ≤ 127 := by omega
  simp [hb']
  split
  · -- 0x81
    rcases t with _ | ⟨c, t⟩
    · simp +decide [split_first_nil hs1, Takes, readLen]
    obtain ⟨s2, h2, hs2⟩ := split_first_cons hs1
    by_cases hc : c.val < 128
    · simp +decide [h2, Takes, readLen, hc]
    · simp +decide [h2, Takes, readLen, hc, lift, hs2]
  · rcases t with _ | ⟨c, t⟩
    · simp +decide [split_first_nil hs1, Takes, readLen]
    obtain ⟨s2, h2, hs2⟩ := split_first_cons hs1
    rcases t with _ | ⟨d, t⟩
    · simp +decide [h2, split_first_nil hs2, Takes, readLen]
    obtain ⟨s3, h3, hs3⟩ := split_first_cons hs2
    simp +decide [h2, h3, lift]
    step as ⟨i1, hi1, hi1'⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    have hcv : c.val < 256 := c.hBounds
    have hdv : d.val < 256 := d.hBounds
    have hi : i1.val = c.val * 256 := by
      have := usize_size_ge
      rw [hi1, U8.cast_Usize_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; omega
    have hor : i1.val ||| d.val = c.val * 256 + d.val := by
      rw [hi, show c.val * 256 = c.val <<< 8 by rw [Nat.shiftLeft_eq]]
      exact (Nat.shiftLeft_add_eq_or_of_lt (by simpa using hdv) _).symm
    by_cases hlt : c.val * 256 + d.val < 256
    · simp +decide [hor, hlt, Takes, readLen]
    · simp +decide [hor, hlt, Takes, readLen, hs3]
  · rename_i h129 h130
    have h129' : b.val ≠ 129 := fun h => h129 (UScalar.eq_of_val_eq (by simp [h]; rfl))
    have h130' : b.val ≠ 130 := fun h => h130 (UScalar.eq_of_val_eq (by simp [h]; rfl))
    simp [Takes, readLen, hb, h129', h130']


/-- `der::read_tlv`: a tag, which must be `tag`, its length, and that many
content octets, which are returned with what follows them. -/
def readTlv (tag : U8) : List U8 → Option (List U8 × List U8)
  | [] => none
  | b :: t => if b = tag then
      (match readLen t with
      | some (n, t) => if n ≤ t.length then some (t.take n, t.drop n) else none
      | none => none) else none

theorem read_tlv_spec (tag : U8) (input : Slice U8) :
    high.asn1.der.read_tlv tag input ⦃ x => Takes (readTlv tag) (·.val) input.val x ⦄ := by
  unfold high.asn1.der.read_tlv
  rcases hp : input.val with _ | ⟨b, t⟩
  · simp [split_first_nil hp, core.option.Option.ok_or, Takes, readTlv]
  obtain ⟨s1, h1, hs1⟩ := split_first_cons hp
  by_cases hb : b = tag
  · subst hb
    simp [h1, core.option.Option.ok_or]
    step with read_len_spec s1 as ⟨r, h2⟩
    rcases r with ⟨n, s2⟩ | e
    · simp only [Takes, hs1] at h2
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
      by_cases hn : n ≤ s2.length
      · simp [hn, core.slice.Slice.split_at, Takes, readTlv, h2,
          List.slice, Slice.length]
      · have hn' : ¬ n.val ≤ s2.val.length := by simpa [Slice.length] using hn
        simp [hn, Takes, readTlv, h2]
    · simp only [Takes, hs1] at h2
      simp [Takes, readTlv, h2]
  · have hb' : ¬ b.val = tag.val := fun h => hb (UScalar.eq_of_val_eq h)
    simp [h1, core.option.Option.ok_or, Takes, readTlv, hb, hb']

/-- X.690's minimal two's complement: one or more octets, the first not merely
extending the second's sign. -/
def minimalInt : List U8 → Bool
  | [] => false
  | [_] => true
  | a :: b :: _ => a.val ≠ (if b.val < 128 then 0 else 255)

/-- `der::read_int` and `read_secret_int`: an INTEGER whose contents are
minimal. -/
def readInt (l : List U8) : Option (List U8 × List U8) :=
  match readTlv 2#u8 l with
  | some (c, t) => if minimalInt c then some (c, t) else none
  | none => none

theorem read_int_spec (input : Slice U8) :
    high.asn1.der.read_int input ⦃ x => Takes readInt (·.val) input.val x ⦄ := by
  simp only [high.asn1.der.read_int, high.asn1.Tag.INTEGER]
  step with read_tlv_spec 2#u8 input as ⟨r, h⟩
  rcases r with ⟨c, rest⟩ | e
  · simp only [Takes] at h
    rcases hc : c.val with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [split_first_nil hc, core.option.Option.ok_or, Takes, readInt, h, hc, minimalInt]
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      simp [hs, core.option.Option.ok_or, core.slice.Slice.first, hsv, Takes, readInt, h, hc,
        minimalInt]
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      have hi : high.asn1.der.sign_octet b = ok (if b.val < 128 then 0#u8 else 255#u8) := by
        unfold high.asn1.der.sign_octet
        by_cases hb : b.val < 128 <;> simp [hb]
      have ha : a = (if b.val < 128 then 0#u8 else 255#u8) ↔
          a.val = (if b.val < 128 then 0 else 255) := by
        constructor
        · rintro rfl; split_ifs <;> rfl
        · intro h; apply UScalar.eq_of_val_eq; rw [h]; split_ifs <;> rfl
      by_cases hc' : a.val = (if b.val < 128 then 0 else 255) <;>
        simp [hs, core.option.Option.ok_or, core.slice.Slice.first, hsv, hi, ha, hc', Takes, readInt,
          h, hc, minimalInt]
  · simp_all [Takes, readInt]

/-- `low::ct::is_zero` returns 1 for zero and 0 otherwise, through barriers
that are the values they pass on. -/
theorem is_zero_eq (x : Std.U64) :
    low.ct.is_zero x = ok (if x.val = 0 then 1#u64 else 0#u64) := by
  have hm : (x.bv ||| -x.bv).msb = !decide (x.val = 0) := by
    by_cases h : x.val = 0
    · simp [show x.bv = 0#64 from BitVec.eq_of_toNat_eq h, h]
    · rw [BitVec.msb_or, BitVec.msb_neg]
      have h0 : x.bv ≠ 0#64 := fun e => h (by simp [UScalar.val, e])
      by_cases hi : x.bv = BitVec.intMin 64
      · simp [h, hi, BitVec.msb_intMin]
      · rw [bne_iff_ne.mpr h0, bne_iff_ne.mpr hi]
        cases x.bv.msb <;> simp [h]
  have hs : (x.bv ||| -x.bv) >>> 63 = (BitVec.ofBool (x.bv ||| -x.bv).msb).setWidth 64 := by
    ext i hi
    rcases i with _ | i
    · simp [BitVec.msb_eq_getLsbD_last]
    · simp [BitVec.getLsbD_of_ge x.bv (63 + (i + 1)) (by omega),
        BitVec.getLsbD_of_ge (-x.bv) (63 + (i + 1)) (by omega)]
  have hf : ((x.bv ||| -x.bv) >>> 63) ^^^ 1#64 = if x.val = 0 then 1#64 else 0#64 := by
    rw [hs, hm]; split <;> simp_all
  simp only [low.ct.is_zero, u64_zero_sub, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, lift, bind_ok]
  have hr : (x ||| ⟨-x.bv⟩) >>> 63#i32 = ok (⟨(x.bv ||| -x.bv) >>> 63⟩ : Std.U64) := by
    change UScalar.shiftRight_IScalar _ _ = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, IScalar.toNat]
  rw [hr, bind_ok]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.val, UScalar.bv_xor]
  refine (congrArg BitVec.toNat hf).trans ?_
  split <;> rfl

/-- `der::read_secret_int` takes what `read_int` does: its masks compute the
same test. -/
theorem read_secret_int_spec (input : Slice U8) :
    high.asn1.der.read_secret_int input ⦃ x => Takes readInt (·.val) input.val x ⦄ := by
  simp only [high.asn1.der.read_secret_int, high.asn1.Tag.INTEGER]
  step with read_tlv_spec 2#u8 input as ⟨r, h⟩
  rcases r with ⟨c, rest⟩ | e
  · simp only [Takes] at h
    rcases hc : c.val with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [split_first_nil hc, core.option.Option.ok_or, Takes, readInt, h, hc, minimalInt]
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      simp [hs, core.option.Option.ok_or, core.slice.Slice.first, hsv, Takes, readInt, h, hc,
        minimalInt]
    · obtain ⟨s, hs, hsv⟩ := split_first_cons hc
      simp [hs, core.option.Option.ok_or, core.slice.Slice.first, hsv]
      step as ⟨i, hi, hi'⟩
      have hbv : b.val < 256 := b.hBounds
      by_cases hb : b.val < 128
      · have : i = 0#u8 := UScalar.eq_of_val_eq (by simp [hi]; omega)
        subst this
        have hw : core.num.U8.wrapping_sub 0#u8 0#u8 = 0#u8 := by decide
        by_cases ha : a = 0#u8
        · simp [hw, ha, low.ct.into_public, is_zero_eq, Takes, readInt, h, hc, minimalInt, hb,
            lift]
        · have ha' : a.val ≠ 0 := fun h => ha (UScalar.eq_of_val_eq (by simp [h]))
          simp [hw, low.ct.into_public, is_zero_eq, Takes, readInt, h, hc, minimalInt, hb, lift,
            ha']
      · have : i = 1#u8 := UScalar.eq_of_val_eq (by simp [hi]; omega)
        subst this
        have hw : core.num.U8.wrapping_sub 0#u8 1#u8 = 255#u8 := by decide
        by_cases ha : a = 255#u8
        · simp [hw, ha, low.ct.into_public, is_zero_eq, Takes, readInt, h, hc, minimalInt, hb,
            lift]
        · have ha' : a.val ≠ 255 := fun h => ha (UScalar.eq_of_val_eq (by simp [h]))
          have hx : a.val ^^^ 255 ≠ 0 := fun h => ha' (by
            have := congrArg (· ^^^ 255) h
            simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this)
          simp [hw, low.ct.into_public, is_zero_eq, Takes, readInt, h, hc, minimalInt, hb, lift,
            ha', hx]
  · simp_all [Takes, readInt]

/-- `der::read_int_pair`: a SEQUENCE of two INTEGERs, with nothing after
either the SEQUENCE or its second INTEGER. -/
def readSig (l : List U8) : Option (List U8 × List U8) :=
  match readTlv 48#u8 l with
  | some (body, []) =>
    match readInt body with
    | some (r, t) =>
      match readInt t with
      | some (s, []) => some (r, s)
      | _ => none
    | none => none
  | _ => none

theorem read_seq_spec (input : Slice U8) :
    high.asn1.der.read_seq input ⦃ x => Takes (readTlv 48#u8) (·.val) input.val x ⦄ := by
  simp only [high.asn1.der.read_seq, high.asn1.Tag.SEQUENCE]
  exact read_tlv_spec 48#u8 input

theorem end_eq (rest : Slice U8) :
    high.asn1.der.end rest = ok (if rest.val = [] then .Ok () else .Err .UnexpectedTrailingData) := by
  unfold high.asn1.der.end
  rcases h : rest.val with _ | ⟨b, t⟩ <;> simp [core.slice.Slice.is_empty, Slice.length, h]

theorem read_int_pair_spec (input : Slice U8) :
    high.asn1.der.read_int_pair input ⦃ r => match r with
      | .Ok (a, b) => readSig input.val = some (a.val, b.val)
      | .Err _ => readSig input.val = none ⦄ := by
  unfold high.asn1.der.read_int_pair
  step with read_seq_spec input as ⟨r, h⟩
  rcases r with ⟨body, after⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with read_int_spec body as ⟨r, h1⟩
    rcases r with ⟨a, r1⟩ | e
    · simp only [bind_ok]
      step with read_int_spec r1 as ⟨r, h2⟩
      rcases r with ⟨b, r2⟩ | e
      · simp only [bind_ok, end_eq]
        rcases hr : r2.val with _ | ⟨z, zs⟩ <;> rcases ha : after.val with _ | ⟨y, ys⟩ <;>
          simp_all [Takes, readSig]
      · rcases ha : after.val with _ | ⟨y, ys⟩ <;> simp_all [Takes, readSig]
    · rcases ha : after.val with _ | ⟨y, ys⟩ <;> simp_all [Takes, readSig]
  · simp_all [Takes, readSig]

/-- `write_fixed`'s strip of one leading zero byte. -/
def stripZero : List U8 → List U8
  | [] => []
  | b :: t => if b.val = 0 then t else b :: t

/-- `write_fixed` into `L` bytes: the contents without one leading zero,
padded with zeros on the left, if they fit. -/
def fitFixed (L : Nat) (c : List U8) : Option (List U8) :=
  if (stripZero c).length ≤ L then some (List.replicate (L - (stripZero c).length) 0#u8 ++ stripZero c)
  else none

theorem write_tail_spec (out v : Slice U8) (h : v.length ≤ out.length) :
    (do
      let i4 ← out.len - v.len
      let ((pre, suf), back) ← core.slice.Slice.split_at_mut out i4
      let pre1 ← core.slice.Slice.fill core.clone.CloneU8 pre 0#u8
      let suf1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 suf v
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Error), back (pre1, suf1)))
      ⦃ x => x.1 = .Ok () ∧ x.2.length = out.length ∧
        x.2.val = List.replicate (out.length - v.length) 0#u8 ++ v.val ⦄ := by
  step*
  · simp [core.clone.impls.CloneU8.clone]
  · simp only [Slice.len_val] at *
    have hl : suf.length = v.length := by omega
    subst suf1_post
    obtain ⟨hb1, hb2⟩ := pre_post4 pre1 suf1 (by omega) (by omega)
    refine ⟨hb2, ?_⟩
    rw [hb1, pre1_post1, pre_post, i4_post]

/-- `v` padded on the left with zeros to `L` bytes, if it fits. -/
def padFixed (L : Nat) (v : List U8) : Option (List U8) :=
  if v.length ≤ L then some (List.replicate (L - v.length) 0#u8 ++ v) else none

theorem fitFixed_eq (L : Nat) (c : List U8) : fitFixed L c = padFixed L (stripZero c) := rfl

theorem write_rest_spec (out v : Slice U8) :
    (if out.len < v.len then ok ((core.result.Result.Err error.Error.BadSignature :
        core.result.Result Unit error.Error), out)
      else do
        let i4 ← out.len - v.len
        let ((pre, suf), back) ← core.slice.Slice.split_at_mut out i4
        let pre1 ← core.slice.Slice.fill core.clone.CloneU8 pre 0#u8
        let suf1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 suf v
        ok (core.result.Result.Ok (), back (pre1, suf1)))
      ⦃ x => x.2.length = out.length ∧ match x.1 with
        | .Ok _ => padFixed out.length v.val = some x.2.val
        | .Err _ => padFixed out.length v.val = none ⦄ := by
  by_cases hl : out.len < v.len
  · have : ¬ v.length ≤ out.length := by simp only [UScalar.lt_equiv, Slice.len_val] at hl; omega
    simp [hl, padFixed, this]
  · have hle : v.length ≤ out.length := by simp only [UScalar.lt_equiv, Slice.len_val] at hl; omega
    simp only [hl, ite_false]
    exact WP.spec_mono (write_tail_spec out v hle) fun x ⟨h1, h2, h3⟩ => by
      simp [h1, h3, padFixed, hle]

theorem write_fixed_spec (out value : Slice U8) :
    high.ecdsa.write_fixed out value ⦃ x => x.2.length = out.length ∧ match x.1 with
      | .Ok _ => fitFixed out.length value.val = some x.2.val
      | .Err _ => fitFixed out.length value.val = none ⦄ := by
  unfold high.ecdsa.write_fixed
  rw [fitFixed_eq]
  rcases hv : value.val with _ | ⟨b, t⟩
  · have he : value.length = 0 := by simp [Slice.length, hv]
    simp only [core.slice.Slice.is_empty, he, decide_true, ite_true, bind_ok]
    have := write_rest_spec out value
    rw [hv] at this
    simpa [stripZero] using this
  · have he : value.length ≠ 0 := by simp [Slice.length, hv]
    have hi : value.index_usize 0#usize = ok b := by simp [Slice.index_usize, hv]
    simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true, ite_false, hi]
    by_cases hb : b = 0#u8
    · have hb' : b.val = 0 := by simp [hb]
      simp only [hb, ite_true]
      have h1 : (1#usize).val ≤ value.length := by simp [Slice.length, hv]
      simp only [core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, h1, ite_true, bind_ok]
      have := write_rest_spec out (value.drop 1#usize)
      simpa [Slice.drop, stripZero, hb', hv] using this
    · have hb' : b.val ≠ 0 := fun h => hb (UScalar.eq_of_val_eq (by simp [h]))
      simp only [hb, ite_false, bind_ok]
      have := write_rest_spec out value
      rw [hv] at this
      simpa [stripZero, hb'] using this

/-- `der::is_negative`: the first content octet's top bit. -/
def isNeg : List U8 → Bool
  | [] => false
  | b :: _ => 128 ≤ b.val

theorem is_negative_eq (c : Slice U8) : high.asn1.der.is_negative c = ok (isNeg c.val) := by
  unfold high.asn1.der.is_negative
  rcases h : c.val with _ | ⟨b, t⟩ <;> simp [core.slice.Slice.first, h, isNeg]

/-- `der_to_fixed` into `2 * L` bytes, as a reader. -/
def derToFixed (L : Nat) (sig : List U8) : Option (List U8) :=
  match readSig sig with
  | some (r, s) =>
    if isNeg r || isNeg s then none
    else
      match fitFixed L r, fitFixed L s with
      | some a, some b => some (a ++ b)
      | _, _ => none
  | none => none

theorem der_to_fixed_spec (sig fixed : Slice U8) (L : Nat) (hL : fixed.length = 2 * L) :
    high.ecdsa.der_to_fixed sig fixed ⦃ x => x.2.length = fixed.length ∧
      match derToFixed L sig.val with
      | some f => x.1 = true ∧ x.2.val = f
      | none => x.1 = false ⦄ := by
  unfold high.ecdsa.der_to_fixed
  step with read_int_pair_spec sig as ⟨r, hr⟩
  rcases r with ⟨a, b⟩ | e
  · simp only at hr
    simp only [is_negative_eq, bind_ok]
    by_cases hn : isNeg a.val || isNeg b.val
    · have : derToFixed L sig.val = none := by simp [derToFixed, hr, hn]
      rw [this]
      rcases hrn : isNeg a.val <;> rcases hsn : isNeg b.val <;>
        simp_all
    · have hrn : isNeg a.val = false := by simp_all
      have hsn : isNeg b.val = false := by simp_all
      simp only [uncurry_apply_pair, hrn, hsn, Bool.false_eq_true, ite_false]
      step as ⟨half, hhalf⟩
      have hh : half.val = L := by simp only [Slice.len_val] at hhalf; omega
      step as ⟨s0, back0, hs0, hs0l, hback0⟩
      step with write_fixed_spec s0 a as ⟨r1, s2, hs2l, h1⟩
      have hs0L : s0.length = L := by omega
      rw [hs0L] at h1
      have hb0 : (back0 s2).val = s2.val ++ fixed.val.drop L := by
        have hs2L : s2.val.length = L := by simp only [Slice.length] at hs2l hs0L; omega
        have hfl : fixed.val.length = 2 * L := hL
        rw [hback0]
        simp only [List.setSlice!, Nat.sub_zero, List.take_zero, List.nil_append, Nat.zero_add]
        rw [show min s2.val.length fixed.val.length = L by omega, List.take_of_length_le (by omega)]
      rcases r1 with _ | e
      · simp only at h1
        simp only [core.result.Result.is_ok, bind_ok, ite_true]
        have hs2L : s2.val.length = L := by simp only [Slice.length] at hs2l hs0L; omega
        have hfl : fixed.val.length = 2 * L := hL
        have hbl : (back0 s2).length = 2 * L := by simp only [Slice.length, hb0]; simp; omega
        step as ⟨s3, back1, hs3, hs3l, hback1⟩
        step with write_fixed_spec s3 b as ⟨r2, s5, hs5l, h2⟩
        have hs3L : s3.length = L := by omega
        rw [hs3L] at h2
        have hs5L : s5.val.length = L := by simp only [Slice.length] at hs5l hs3L; omega
        have hb1 : (back1 s5).val = s2.val ++ s5.val := by
          rw [hback1, hb0, hh]
          have := setSlice!_append s2.val (fixed.val.drop L) [] s5.val (by simp; omega)
          simpa [hs2L] using this
        rcases r2 with _ | e
        · simp only at h2
          have : derToFixed L sig.val = some (s2.val ++ s5.val) := by simp [derToFixed, hr, hrn, hsn, h1, h2]
          simp [this, Slice.length, hb1, hs2L, hs5L]
          omega
        · simp only at h2
          have : derToFixed L sig.val = none := by simp [derToFixed, hr, hrn, hsn, h1, h2]
          simp [this, Slice.length, hb1, hs2L, hs5L]
          omega
      · simp only at h1
        have : derToFixed L sig.val = none := by simp [derToFixed, hr, hrn, hsn, h1]
        have hs2L : s2.val.length = L := by simp only [Slice.length] at hs2l hs0L; omega
        have hfl : fixed.val.length = 2 * L := hL
        simp [core.result.Result.is_ok, this, Slice.length, hb0, hs2L]
        omega
  · simp only at hr
    simp [derToFixed, hr]

/-! ## DER's encoding of an ECDSA signature -/

/-- The byte holding `n` mod 256. -/
def byte (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

@[simp] theorem byte_val (n : Nat) : (byte n).val = n % 256 := by
  simp [byte, UScalar.val]

theorem u8_lt (b : U8) : b.val < 256 := by scalar_tac

theorem byte_of_val (b : U8) : byte b.val = b := by
  apply UScalar.eq_of_val_eq; simp

/-- X.690's definite length octets for `n`, below 65536: the short form below
128, otherwise the long form's fewest octets. -/
def derLen (n : Nat) : List U8 :=
  if n < 128 then [byte n] else if n < 256 then [byte 129, byte n] else [byte 130, byte (n / 256), byte n]

/-- The big-endian bytes of `x` without a leading zero: none for 0. -/
def beMin (x : Nat) : List U8 := ((Nat.digits 256 x).map byte).reverse

/-- X.690's content octets of the nonnegative INTEGER `x`: its minimal two's
complement. -/
def derUInt (x : Nat) : List U8 :=
  match beMin x with
  | [] => [byte 0]
  | b :: t => if b.val < 128 then b :: t else byte 0 :: b :: t

/-- A DER TLV with tag `tag` and contents `c`. -/
def derTlv (tag : U8) (c : List U8) : List U8 := tag :: (derLen c.length ++ c)

/-- The DER encoding of the `Ecdsa-Sig-Value` `SEQUENCE { r INTEGER, s INTEGER }`
of RFC 3279 and RFC 5480. -/
def derSig (r s : Nat) : List U8 := derTlv 48#u8 (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s))

theorem readLen_derLen (n : Nat) (t : List U8) (hn : n < 65536) :
    readLen (derLen n ++ t) = some (n, t) := by
  unfold derLen
  split_ifs with h1 h2
  · simp [readLen, Nat.mod_eq_of_lt (by omega : n < 256), h1]
  · simp [readLen, Nat.mod_eq_of_lt (by omega : n < 256), h1]
  · simp [readLen]
    have : n / 256 % 256 = n / 256 := Nat.mod_eq_of_lt (by omega)
    simp [this]
    omega

theorem readLen_sound {l t : List U8} {n : Nat} (h : readLen l = some (n, t)) :
    l = derLen n ++ t ∧ n < 65536 := by
  match l with
  | [] => simp [readLen] at h
  | b :: rest =>
    have hb := u8_lt b
    by_cases h1 : b.val < 128
    · simp only [readLen, h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [derLen, h1, byte_of_val]; omega
    by_cases h2 : b.val = 129
    · simp only [readLen, h2, ite_true] at h
      match rest, h with
      | c :: t', h =>
        have hc := u8_lt c
        by_cases hc128 : c.val < 128
        · simp [hc128] at h
        · simp only [hc128, ite_false] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb' : b = byte 129 := by rw [← byte_of_val b, h2]
          refine ⟨?_, by omega⟩
          simp [derLen, hc128, hb', byte_of_val, hc]
    by_cases h3 : b.val = 130
    · simp only [readLen, h3, ite_true] at h
      match rest, h with
      | c :: d :: t', h =>
        have hc := u8_lt c
        have hd := u8_lt d
        by_cases hlt : c.val * 256 + d.val < 256
        · simp [hlt] at h
        · simp only [hlt, ite_false] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb' : b = byte 130 := by rw [← byte_of_val b, h3]
          have hc' : byte ((c.val * 256 + d.val) / 256) = c := by
            apply UScalar.eq_of_val_eq; simp; omega
          have hd' : byte (c.val * 256 + d.val) = d := by
            apply UScalar.eq_of_val_eq; simp
          refine ⟨?_, by omega⟩
          simp only [derLen, hlt, ite_false, hb', hc', hd']
          have h128 : ¬ c.val * 256 + d.val < 128 := by omega
          simp only [h128, ite_false]
          simp
    · simp [readLen, h1, h2, h3] at h

theorem readTlv_derTlv (tag : U8) (c t : List U8) (hc : c.length < 65536) :
    readTlv tag (derTlv tag c ++ t) = some (c, t) := by
  simp [derTlv, readTlv, List.append_assoc, readLen_derLen _ _ hc]

theorem readTlv_sound {tag : U8} {l c t : List U8} (h : readTlv tag l = some (c, t)) :
    l = derTlv tag c ++ t ∧ c.length < 65536 := by
  match l with
  | [] => simp [readTlv] at h
  | b :: rest =>
    by_cases hb : b = tag
    · subst hb
      simp only [readTlv, ite_true] at h
      split at h
      · rename_i n t' hl
        obtain ⟨hrest, hn⟩ := readLen_sound hl
        by_cases hle : n ≤ t'.length
        · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlen : (List.take n t').length = n := by simp; omega
          refine ⟨?_, by omega⟩
          simp [derTlv, hrest, hlen]
        · simp [hle] at h
      · simp at h
    · simp [readTlv, hb] at h

/-! ### Minimal big-endian bytes -/

theorem beNat_cons_zero (l : List U8) : beNat (0#u8 :: l) = beNat l := by
  have := beNat_append [0#u8] l
  simp only [List.singleton_append] at this
  rw [this]
  simp [beNat, leNat]

theorem beNat_replicate_zero (k : Nat) (l : List U8) : beNat (List.replicate k 0#u8 ++ l) = beNat l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, beNat_cons_zero, ih]

theorem beNat_beMin (x : Nat) : beNat (beMin x) = x := by
  simp only [beMin, beNat, leNat, List.reverse_reverse, List.map_map]
  have : ∀ d ∈ Nat.digits 256 x, (UScalar.val ∘ byte) d = d := by
    intro d hd
    simp [Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)]
  rw [List.map_congr_left this, List.map_id', Nat.ofDigits_digits]

theorem beMin_beNat (l : List U8) (h : ∀ b t, l = b :: t → b.val ≠ 0) : beMin (beNat l) = l := by
  simp only [beMin, beNat, leNat]
  rw [Nat.digits_ofDigits _ (by norm_num)]
  · simp only [List.map_map, List.map_reverse, List.reverse_reverse]
    have : ∀ b ∈ l, (byte ∘ UScalar.val) b = b := fun b _ => byte_of_val b
    rw [List.map_congr_left this, List.map_id']
  · intro d hd
    simp only [List.mem_map, List.mem_reverse] at hd
    obtain ⟨b, -, rfl⟩ := hd
    exact u8_lt b
  · intro hne
    rcases l with _ | ⟨b, t⟩
    · simp at hne
    · simp [h b t rfl]

theorem beMin_head {x : Nat} {b : U8} {t : List U8} (h : beMin x = b :: t) : b.val ≠ 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp [beMin] at h
  have hne : Nat.digits 256 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have hd := Nat.getLast_digit_ne_zero 256 hx
  have hlt := Nat.digits_lt_base (by norm_num : 1 < 256) (List.getLast_mem hne)
  have h1 : (beMin x).head? = some (byte ((Nat.digits 256 x).getLast hne)) := by
    simp [beMin, List.head?_reverse, List.getLast?_eq_some_getLast hne]
  rw [h] at h1
  simp only [List.head?_cons, Option.some.injEq] at h1
  rw [h1, byte_val, Nat.mod_eq_of_lt hlt]
  exact hd

theorem beMin_length_le (x L : Nat) : (beMin x).length ≤ L ↔ x < 256 ^ L := by
  simp [beMin, Nat.digits_length_le_iff (by norm_num : 1 < 256)]

/-! ### Minimal INTEGER contents -/

theorem byte_zero : byte 0 = 0#u8 := by decide

theorem derUInt_of_minimal {c : List U8} (hm : minimalInt c = true) (hn : isNeg c = false) :
    c = derUInt (beNat c) := by
  match c with
  | [a] =>
    have ha : a.val < 128 := by simpa [isNeg] using hn
    by_cases ha0 : a.val = 0
    · have : a = 0#u8 := UScalar.eq_of_val_eq (by simp [ha0])
      subst this
      simp [derUInt, beNat, leNat, beMin, byte_zero]
    · simp [derUInt, beMin_beNat [a] (by simp_all), ha]
  | a :: b :: t =>
    have ha : a.val < 128 := by simpa [isNeg] using hn
    by_cases ha0 : a.val = 0
    · have hz : a = 0#u8 := UScalar.eq_of_val_eq (by simp [ha0])
      subst hz
      have hb : ¬ b.val < 128 := by
        intro hb; simp [minimalInt, hb] at hm
      have hb0 : b.val ≠ 0 := by omega
      rw [beNat_cons_zero, derUInt, beMin_beNat (b :: t) (by simp_all)]
      simp [hb, byte_zero]
    · rw [derUInt, beMin_beNat (a :: b :: t) (by simp_all)]
      simp [ha]

theorem minimalInt_derUInt (x : Nat) : minimalInt (derUInt x) = true := by
  unfold derUInt
  split
  · simp [minimalInt]
  · rename_i b t hb
    have hb0 := beMin_head hb
    have := u8_lt b
    split_ifs with h
    · rcases t with _ | ⟨c, t⟩
      · simp [minimalInt]
      · simp only [minimalInt, decide_eq_true_eq]; split_ifs <;> omega
    · simp [minimalInt, h]

theorem isNeg_derUInt (x : Nat) : isNeg (derUInt x) = false := by
  unfold derUInt
  split
  · simp [isNeg]
  · split_ifs with h <;> simp [isNeg, h]

theorem stripZero_derUInt (x : Nat) : stripZero (derUInt x) = beMin x := by
  unfold derUInt
  split
  · rename_i h; simp [stripZero, h]
  · rename_i b t hb
    have hb0 := beMin_head hb
    split_ifs with h
    · simp [stripZero, hb0, hb]
    · simp [stripZero, hb]

theorem stripZero_eq_beMin {c : List U8} (hm : minimalInt c = true) (hn : isNeg c = false) :
    stripZero c = beMin (beNat c) := by
  conv_lhs => rw [derUInt_of_minimal hm hn]
  exact stripZero_derUInt _

theorem derUInt_length (x : Nat) : (derUInt x).length ≤ (beMin x).length + 1 := by
  unfold derUInt
  split <;> [simp; split_ifs <;> simp_all]

theorem padFixed_sound {L : Nat} {v a : List U8} (h : padFixed L v = some a) :
    a.length = L ∧ beNat a = beNat v := by
  unfold padFixed at h
  split_ifs at h with hle
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨by simp; omega, beNat_replicate_zero _ _⟩

theorem padFixed_beMin {L x : Nat} (hx : x < 256 ^ L) :
    ∃ a, padFixed L (beMin x) = some a ∧ a.length = L ∧ beNat a = x := by
  have hle := (beMin_length_le x L).mpr hx
  exact ⟨List.replicate (L - (beMin x).length) 0#u8 ++ beMin x, by simp [padFixed, hle], by simp; omega,
    by rw [beNat_replicate_zero, beNat_beMin]⟩

/-! ### What `der_to_fixed` accepts -/

/-- Every signature `der_to_fixed` accepts is DER's encoding of the two
integers it writes: no other encoding of them, BER's included, is accepted. -/
theorem derToFixed_sound {L : Nat} {sig f : List U8} (h : derToFixed L sig = some f) :
    f.length = 2 * L ∧ sig = derSig (beNat (f.take L)) (beNat (f.drop L)) := by
  unfold derToFixed at h
  split at h
  · rename_i r s hrs
    split_ifs at h with hneg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hneg
    obtain ⟨hrn, hsn⟩ := hneg
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      rw [fitFixed_eq] at ha hb
      obtain ⟨hal, hav⟩ := padFixed_sound ha
      obtain ⟨hbl, hbv⟩ := padFixed_sound hb
      unfold readSig at hrs
      split at hrs
      · rename_i body hbody
        split at hrs
        · rename_i r' t hr'
          split at hrs
          · rename_i s' hs'
            simp only [Option.some.injEq, Prod.mk.injEq] at hrs
            obtain ⟨rfl, rfl⟩ := hrs
            unfold readInt at hr' hs'
            split at hr' <;> [skip; simp at hr']
            rename_i rc rt hrc
            split_ifs at hr' with hrm
            simp only [Option.some.injEq, Prod.mk.injEq] at hr'
            obtain ⟨rfl, rfl⟩ := hr'
            split at hs' <;> [skip; simp at hs']
            rename_i sc st hsc
            split_ifs at hs' with hsm
            simp only [Option.some.injEq, Prod.mk.injEq] at hs'
            obtain ⟨rfl, rfl⟩ := hs'
            obtain ⟨h1, -⟩ := readTlv_sound hbody
            obtain ⟨h2, -⟩ := readTlv_sound hrc
            obtain ⟨h3, -⟩ := readTlv_sound hsc
            have er := derUInt_of_minimal hrm hrn
            have es := derUInt_of_minimal hsm hsn
            refine ⟨by simp; omega, ?_⟩
            rw [List.take_left' hal, List.drop_left' hal, hav, hbv, stripZero_eq_beMin hrm hrn,
              stripZero_eq_beMin hsm hsn, beNat_beMin, beNat_beMin]
            rw [h1, h2, h3, derSig]
            simp only [List.append_nil]
            rw [← er, ← es]
          · simp at hrs
        · simp at hrs
      · simp at hrs
    · simp at h
  · simp at h

/-- DER's encoding of any two integers that fit `L` bytes each is accepted,
and gives back those integers. -/
theorem derToFixed_derSig {L r s : Nat} (hL : L ≤ 16000) (hr : r < 256 ^ L) (hs : s < 256 ^ L) :
    ∃ f, derToFixed L (derSig r s) = some f ∧ f.length = 2 * L ∧
      beNat (f.take L) = r ∧ beNat (f.drop L) = s := by
  have hrl := (beMin_length_le r L).mpr hr
  have hsl := (beMin_length_le s L).mpr hs
  have hrd := derUInt_length r
  have hsd := derUInt_length s
  obtain ⟨a, ha, hal, hav⟩ := padFixed_beMin hr
  obtain ⟨b, hb, hbl, hbv⟩ := padFixed_beMin hs
  have hlen : ∀ c : List U8, c.length < 65536 → (derTlv 2#u8 c).length ≤ c.length + 4 := by
    intro c hc
    simp only [derTlv, derLen, List.length_cons, List.length_append]
    split_ifs <;> simp <;> omega
  have hrt := hlen (derUInt r) (by omega)
  have hst := hlen (derUInt s) (by omega)
  have hread : readSig (derSig r s) = some (derUInt r, derUInt s) := by
    unfold readSig derSig
    rw [show derTlv 48#u8 (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)) =
      derTlv 48#u8 (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)) ++ [] by simp,
      readTlv_derTlv _ _ _ (by simp only [List.length_append]; omega)]
    have h1 : readInt (derTlv 2#u8 (derUInt r) ++ derTlv 2#u8 (derUInt s)) =
        some (derUInt r, derTlv 2#u8 (derUInt s)) := by
      simp only [readInt]; rw [readTlv_derTlv _ _ _ (by omega)]; simp [minimalInt_derUInt]
    have h2 : readInt (derTlv 2#u8 (derUInt s)) = some (derUInt s, []) := by
      simp only [readInt]
      rw [show derTlv 2#u8 (derUInt s) = derTlv 2#u8 (derUInt s) ++ [] by simp,
        readTlv_derTlv _ _ _ (by omega)]
      simp [minimalInt_derUInt]
    simp only [h1, h2]
  refine ⟨a ++ b, ?_, by simp; omega, by rw [List.take_left' hal, hav], by rw [List.drop_left' hal, hbv]⟩
  simp [derToFixed, hread, isNeg_derUInt, fitFixed_eq, stripZero_derUInt, ha, hb]

open Classical in
/-- `der_to_fixed` on a buffer of `2 * L` bytes: it never panics, accepts
exactly DER's encoding of two integers below `256 ^ L`, and then writes them
big-endian into the buffer's halves. -/
theorem der_to_fixed_correct (sig fixed : Slice U8) (L : Nat) (hL : fixed.length = 2 * L)
    (hL' : L ≤ 16000) :
    high.ecdsa.der_to_fixed sig fixed ⦃ x => x.2.length = fixed.length ∧
      if ∃ r s, r < 256 ^ L ∧ s < 256 ^ L ∧ sig.val = derSig r s then
        x.1 = true ∧ ∀ r s, r < 256 ^ L → s < 256 ^ L → sig.val = derSig r s →
          beNat (x.2.val.take L) = r ∧ beNat (x.2.val.drop L) = s
      else x.1 = false ⦄ := by
  refine WP.spec_mono (der_to_fixed_spec sig fixed L hL) fun x ⟨hl, hx⟩ => ⟨hl, ?_⟩
  split_ifs with h
  · obtain ⟨r, s, hr, hs, hsig⟩ := h
    obtain ⟨f, hf, -, -, -⟩ := derToFixed_derSig hL' hr hs
    rw [← hsig] at hf
    rw [hf] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨h1, fun r' s' hr' hs' hsig' => ?_⟩
    obtain ⟨f', hf', -, hfr, hfs⟩ := derToFixed_derSig hL' hr' hs'
    rw [← hsig', hf] at hf'
    simp only [Option.some.injEq] at hf'
    rw [h2, hf']
    exact ⟨hfr, hfs⟩
  · rcases hd : derToFixed L sig.val with _ | f
    · rw [hd] at hx; exact hx
    · obtain ⟨hfl, hsf⟩ := derToFixed_sound hd
      have ht : (f.take L).length = L := by simp; omega
      have hd' : (f.drop L).length = L := by simp; omega
      have h1 : beNat (f.take L) < 256 ^ L := by have := beNat_lt (f.take L); rwa [ht] at this
      have h2 : beNat (f.drop L) < 256 ^ L := by have := beNat_lt (f.drop L); rwa [hd'] at this
      exact absurd ⟨_, _, h1, h2, hsf⟩ h

/-- Verifying a DER signature as the fixed-length one `der_to_fixed` writes:
for a check `V` that holds only of an r and s that each fit `L` bytes, such
as ECDSA's, which holds only below the group's order, `V` of the halves
`der_to_fixed` wrote holds exactly when `sig` is the DER encoding of some r
and s that `V` holds of. -/
theorem der_verifies_iff {L : Nat} (V : Nat → Nat → Prop) (hV : ∀ r s, V r s → r < 256 ^ L ∧ s < 256 ^ L)
    {sig f : List U8}
    (hall : ∀ r s, r < 256 ^ L → s < 256 ^ L → sig = derSig r s →
      beNat (f.take L) = r ∧ beNat (f.drop L) = s)
    (hex : ∃ r s, r < 256 ^ L ∧ s < 256 ^ L ∧ sig = derSig r s) :
    (∃ r s, sig = derSig r s ∧ V r s) ↔ V (beNat (f.take L)) (beNat (f.drop L)) := by
  constructor
  · rintro ⟨r, s, hsig, hv⟩
    obtain ⟨hr, hs⟩ := hV r s hv
    obtain ⟨h1, h2⟩ := hall r s hr hs hsig
    rwa [h1, h2]
  · intro hv
    obtain ⟨r, s, hr, hs, hsig⟩ := hex
    obtain ⟨h1, h2⟩ := hall r s hr hs hsig
    rw [h1, h2] at hv
    exact ⟨r, s, hsig, hv⟩

/-- And `sig` is no DER encoding that `V` holds of if it encodes no r and s
that each fit `L` bytes. -/
theorem der_verifies_none {L : Nat} (V : Nat → Nat → Prop) (hV : ∀ r s, V r s → r < 256 ^ L ∧ s < 256 ^ L)
    {sig : List U8} (hno : ¬∃ r s, r < 256 ^ L ∧ s < 256 ^ L ∧ sig = derSig r s) :
    ¬∃ r s, sig = derSig r s ∧ V r s := by
  rintro ⟨r, s, hsig, hv⟩
  obtain ⟨hr, hs⟩ := hV r s hv
  exact hno ⟨r, s, hr, hs, hsig⟩

end rind.der
