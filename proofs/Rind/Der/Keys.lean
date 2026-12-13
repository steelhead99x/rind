module
public import Rind.Der.Oid
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# DER key containers

The key containers rind loads, through the translation every target links,
`Rind.Der.Funs`: SEC 1's `ECPrivateKey` (RFC 5915), alone or in PKCS#8's
`OneAsymmetricKey` (RFC 5958), as `sec1::decode` and `decode_pkcs8` read
them; a `SubjectPublicKeyInfo` (RFC 5280), as `spki::decode` reads it; and an
RSA public key, PKCS#1's `RSAPublicKey` (RFC 8017) alone or in a
`SubjectPublicKeyInfo`, as `rsa::pkcs1_components` and `spki_components` read
it; and an RSA private key, PKCS#1's `RSAPrivateKey` alone or in PKCS#8, as
`rsa::private_components` and `pkcs8_private_components` read it. The last
section covers ML-DSA private keys in PKCS#8 (RFC 9881). The translation's
usizes are Aeneas's, of either width.

The first part states each function as a pure reader over byte lists, built
on `EcdsaSig.lean`'s `readLen`, `readTlv`, and `readInt`: each returns `ok`
on every input, so no input panics or diverges, and its work is a fixed
number of steps over the input, with no loop but `ObjectId::is_one_of`'s over
the algorithms its caller names and `Integer::into_usize`'s over at most a
usize's bytes. The second states DER, X.690's distinguished encoding, of each
container as an encoder, and proves that what each reader accepts is exactly
that encoding of the container it parses, whose fields hold what it returns,
so no container is accepted in an encoding other than DER's: the minimal
lengths and integers `EcdsaSig.lean` proves, no trailing octets at any level,
a BIT STRING with no unused bits, an empty NULL, and the algorithm, its
parameters, and the curve compared whole. A PKCS#8 document's `attributes`,
which rind skips as aws-lc does, are opaque octets under their tag and
length. One EC key still has several such containers, since SEC 1's curve
and public key are optional and PKCS#8 adds `attributes`.
-/

namespace rind.der

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

/-! ## Readers -/

/-- `BitString::parse_with_tag`: contents whose first octet, the count of
unused bits, is 0, and the octets after it. -/
def readBits (tag : U8) (l : List U8) : Option (List U8 × List U8) :=
  match readTlv tag l with
  | some (b :: c, t) => if b.val = 0 then some (c, t) else none
  | _ => none

/-- `ObjectId::parse`: an OBJECT IDENTIFIER of at most 16 content octets,
kept as given. -/
def readOid (l : List U8) : Option (high.asn1.ObjectId × List U8) :=
  match readTlv 6#u8 l with
  | some (c, t) => if c.length ≤ 16 then some (mkOid c, t) else none
  | none => none

/-- `Null::parse`: a NULL with no contents. -/
def readNull (l : List U8) : Option (Unit × List U8) :=
  match readTlv 5#u8 l with
  | some ([], t) => some ((), t)
  | _ => none

/-- An `Any`, by the octets each variant keeps. -/
inductive AnyV where
  | null
  | int (c : List U8)
  | octets (c : List U8)
  | bits (c : List U8)
  | oid (o : high.asn1.ObjectId)
  deriving DecidableEq

/-- `Any::parse`: one of the five types its first octet tags. -/
def readAny (l : List U8) : Option (AnyV × List U8) :=
  match l with
  | [] => none
  | b :: _ =>
    if b = 5#u8 then
      match readNull l with | some (_, t) => some (.null, t) | none => none
    else if b = 2#u8 then
      match readInt l with | some (c, t) => some (.int c, t) | none => none
    else if b = 4#u8 then
      match readTlv 4#u8 l with | some (c, t) => some (.octets c, t) | none => none
    else if b = 3#u8 then
      match readBits 3#u8 l with | some (c, t) => some (.bits c, t) | none => none
    else if b = 6#u8 then
      match readOid l with | some (c, t) => some (.oid c, t) | none => none
    else none

/-- `Option<Any>::parse`: absent exactly when nothing is left. -/
def readOptAny (l : List U8) : Option (Option AnyV × List U8) :=
  match l with
  | [] => some (none, [])
  | _ :: _ =>
    match readAny l with
    | some (v, t) => some (some v, t)
    | none => none

/-- `AlgorithmIdentifier::parse`: a SEQUENCE of an OBJECT IDENTIFIER and,
if anything follows it, one `Any`, its parameters. -/
def readAlgId (l : List U8) : Option ((high.asn1.ObjectId × Option AnyV) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readOid body with
    | some (o, r) =>
      match readOptAny r with
      | some (p, []) => some ((o, p), t)
      | _ => none
    | none => none
  | none => none

/-- `Context::parse_with_tag`: what `inner` reads if the next octet is `tag`,
otherwise absent, reading nothing. -/
def readCtx {α : Type} (tag : U8) (inner : List U8 → Option (α × List U8)) (l : List U8) :
    Option (Option α × List U8) :=
  match l with
  | b :: _ =>
    if b = tag then
      match inner l with
      | some (v, t) => some (some v, t)
      | none => none
    else some (none, l)
  | [] => some (none, [])

/-- An EXPLICIT tag: contents of exactly one value `inner` reads. -/
def readExplicit {α : Type} (tag : U8) (inner : List U8 → Option (α × List U8))
    (l : List U8) : Option (α × List U8) :=
  match readTlv tag l with
  | some (body, t) =>
    match inner body with
    | some (v, []) => some (v, t)
    | _ => none
  | none => none

/-- An `asn1_enum!`'s `parse`: an INTEGER of one content octet among `vals`,
all below 128. -/
def readEnum (vals : List Nat) (l : List U8) : Option (Nat × List U8) :=
  match readInt l with
  | some ([b], t) => if b.val ∈ vals then some (b.val, t) else none
  | _ => none

/-- The fields of RFC 5915's `ECPrivateKey` rind keeps: the private key's
octets, and the curve's and the public key's, where present. -/
structure EcPkV where
  key : List U8
  curve : Option high.asn1.ObjectId
  pub : Option (List U8)

/-- What `from_bytes` reads with `R`, a value's parser: one value, with
nothing after it. -/
def whole {α : Type} (R : List U8 → Option (α × List U8)) (l : List U8) : Option α :=
  match R l with
  | some (v, []) => some v
  | _ => none

/-- `EcPrivateKey::parse`: a SEQUENCE of version 1, the private key's OCTET
STRING, an `[0] EXPLICIT` curve, and an `[1] EXPLICIT` public key's BIT
STRING, the last two optional. -/
def readEcPkT (l : List U8) : Option (EcPkV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [1] body with
    | some (_, r1) =>
      match readTlv 4#u8 r1 with
      | some (k, r2) =>
        match readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r2 with
        | some (c, r3) =>
          match readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3 with
          | some (pb, []) => some (⟨k, c, pb⟩, t)
          | _ => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `EcPrivateKey::from_bytes`. -/
def readEcPk : List U8 → Option EcPkV := whole readEcPkT

/-- The fields of RFC 5958's `OneAsymmetricKey`. -/
structure OakV where
  version : Nat
  alg : high.asn1.ObjectId
  params : Option AnyV
  key : List U8
  attrs : Option (List U8)
  pub : Option (List U8)

/-- `OneAsymmetricKey::parse`: a SEQUENCE of version 0 or 1, the
`AlgorithmIdentifier`, the private key's OCTET STRING, `[0] IMPLICIT`
attributes, opaque octets, and an `[1] IMPLICIT` public key's BIT STRING,
the last two optional. -/
def readOakT (l : List U8) : Option (OakV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [0, 1] body with
    | some (v, r1) =>
      match readAlgId r1 with
      | some ((a, p), r2) =>
        match readTlv 4#u8 r2 with
        | some (k, r3) =>
          match readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with
          | some (ats, r4) =>
            match readCtx 0x81#u8 (readBits 0x81#u8) r4 with
            | some (pb, []) => some (⟨v, a, p, k, ats, pb⟩, t)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `OneAsymmetricKey::from_bytes`. -/
def readOak : List U8 → Option OakV := whole readOakT

/-- `SubjectPublicKeyInfo::parse`: a SEQUENCE of the `AlgorithmIdentifier`
and the key's BIT STRING. -/
def readSpkiT (l : List U8) :
    Option (((high.asn1.ObjectId × Option AnyV) × List U8) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readAlgId body with
    | some (a, r) =>
      match readBits 3#u8 r with
      | some (k, []) => some ((a, k), t)
      | _ => none
    | none => none
  | none => none

/-- `SubjectPublicKeyInfo::from_bytes`. -/
def readSpki : List U8 → Option ((high.asn1.ObjectId × Option AnyV) × List U8) := whole readSpkiT

/-- The integers of PKCS#1's `RSAPrivateKey` (RFC 8017), by each INTEGER's
contents: the modulus, the public and private exponents, the two primes,
their CRT exponents, and the CRT coefficient. -/
structure RsaPrivV where
  n : List U8
  e : List U8
  d : List U8
  p : List U8
  q : List U8
  dp : List U8
  dq : List U8
  qi : List U8

/-- `RSAPrivateKey::parse`: a SEQUENCE of a version, 0 or 1, and eight
INTEGERs. -/
def readRsaPrivT (l : List U8) : Option ((Nat × RsaPrivV) × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readEnum [0, 1] body with
    | some (v, r0) =>
      match readInt r0 with
      | some (n, r1) =>
        match readInt r1 with
        | some (e, r2) =>
          match readInt r2 with
          | some (d, r3) =>
            match readInt r3 with
            | some (p, r4) =>
              match readInt r4 with
              | some (q, r5) =>
                match readInt r5 with
                | some (dp, r6) =>
                  match readInt r6 with
                  | some (dq, r7) =>
                    match readInt r7 with
                    | some (qi, []) => some ((v, ⟨n, e, d, p, q, dp, dq, qi⟩), t)
                    | _ => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `RSAPrivateKey::from_bytes`. -/
def readRsaPriv : List U8 → Option (Nat × RsaPrivV) := whole readRsaPrivT

/-! ## The translation -/

/-- A parser's result `x` on input `l` is what reader `R` makes of `l`, the
value seen through `f`: the same value and rest when it parses, and a
refusal when it does not. -/
def Reads {T α : Type} (R : List U8 → Option (α × List U8)) (f : T → α) (l : List U8)
    (x : core.result.Result T high.asn1.Error × high.asn1.Parser) : Prop :=
  match x.1 with
  | .Ok v => R l = some (f v, x.2.input.val)
  | .Err _ => R l = none

theorem octets_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.OctetString.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readTlv tag) (·.octets.val) p.input.val x ⦄ := by
  unfold high.asn1.OctetString.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e <;> simp_all [Reads]

theorem setof_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.SetOf.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readTlv tag) (·.elements.val) p.input.val x ⦄ := by
  unfold high.asn1.SetOf.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e <;> simp_all [Reads]

theorem bits_spec (p : high.asn1.Parser) (tag : U8) :
    high.asn1.BitString.Insts.RindHighAsn1Type.parse_with_tag p tag
      ⦃ x => Reads (readBits tag) (·.octets.val) p.input.val x ⦄ := by
  unfold high.asn1.BitString.Insts.RindHighAsn1Type.parse_with_tag
  step with take_spec p tag as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    rcases hb : body.val with _ | ⟨b, c⟩
    · simp [split_first_nil hb, Reads, readBits, h1, hb]
    · obtain ⟨t, ht, htv⟩ := split_first_cons hb
      simp [ht]
      split
      · rename_i hm
        simp_all [Reads, readBits]
        rfl
      · rename_i hm
        have hb0 : b.val ≠ 0 := fun h => hm (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp_all [Reads, readBits]
  · simp_all [Reads, readBits]

theorem null_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.Null.Insts.RindHighAsn1Type p
      ⦃ x => Reads readNull (fun _ => ()) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.Null.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.NULL, bind_ok, high.asn1.Null.Insts.RindHighAsn1Type.parse_with_tag]
  step with take_spec p 5#u8 as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    rcases hb : body.val with _ | ⟨b, c⟩
    · simp [core.slice.Slice.is_empty, Slice.length, hb, Reads, readNull, h1]
    · simp [core.slice.Slice.is_empty, Slice.length, hb, Reads, readNull, h1]
  · simp_all [Reads, readNull]

theorem oid_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.ObjectId.Insts.RindHighAsn1Type p
      ⦃ x => Reads readOid id p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.ObjectId.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.OBJECT_ID, bind_ok, high.asn1.ObjectId.Insts.RindHighAsn1Type.parse_with_tag]
  step with take_spec p 6#u8 as ⟨r, p1, h1⟩
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, back, hs, hback⟩
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
    have hsl : s.val = List.replicate 16 0#u8 := by simp [hs]
    by_cases hl : body.val.length ≤ 16
    · have hl' : (Slice.len body).val ≤ s.length := by simp [Slice.length, hsl, hl]
      simp only [hl', ↓reduceIte, bind_ok, core.slice.Slice.copy_from_slice]
      have hslen : s.val.length = 16 := by simp [hsl]
      simp [hback, Array.from_slice, Reads, readOid, h1, hl]
      have hc : ∀ h, (Slice.from (List.take body.val.length s.val) h).len = body.len := by
        intro h; apply UScalar.eq_of_val_eq; simp [hslen, hl]
      simp only [hc, ↓reduceIte, bind_ok]
      simp [hslen]
      exact mkOid_eq hl _ _ (by rw [Array.from_val, hsl, setSlice_zeros hl]) (by simp)
    · have hl' : ¬ body.val.length ≤ s.val.length := by simp [hsl, hl]
      simp [hl', Reads, readOid, h1, hl]
  · simp_all [Reads, readOid]

theorem int_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.Integer.Insts.RindHighAsn1Type p
      ⦃ x => Reads readInt (·.twos_complement.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, bind_ok]
  apply WP.spec_mono (integer_parse_spec p)
  rintro ⟨r, q⟩ h
  rcases r <;> simpa [Reads] using h

theorem octets_default_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.OctetString.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readTlv 4#u8) (·.octets.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.OctetString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.OCTET_STRING, bind_ok]
  exact octets_spec p 4#u8

theorem bits_default_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.BitString.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readBits 3#u8) (·.octets.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.BitString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.BIT_STRING, bind_ok]
  exact bits_spec p 3#u8

/-- What an `Any` keeps of each variant. -/
def anyV : high.asn1.Any → AnyV
  | .Null _ => .null
  | .Integer i => .int i.twos_complement.val
  | .OctetString o => .octets o.octets.val
  | .BitString b => .bits b.octets.val
  | .ObjectId o => .oid o

theorem any_spec (p : high.asn1.Parser) (t : U8) :
    high.asn1.Any.Insts.RindHighAsn1Type.parse_with_tag p t
      ⦃ x => Reads readAny anyV p.input.val x ⦄ := by
  unfold high.asn1.Any.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readAny]
  · simp [List.head?]
    split
    · step with null_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with int_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with octets_default_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with bits_default_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · step with oid_spec p as ⟨r, p2, h2⟩
      rcases r <;> simp only [Reads] at h2 ⊢ <;> simp_all +decide [readAny, anyV]
    · have e5 : b ≠ 5#u8 := by rintro rfl; simp_all +decide
      have e2 : b ≠ 2#u8 := by rintro rfl; simp_all +decide
      have e4 : b ≠ 4#u8 := by rintro rfl; simp_all +decide
      have e3 : b ≠ 3#u8 := by rintro rfl; simp_all +decide
      have e6 : b ≠ 6#u8 := by rintro rfl; simp_all +decide
      simp [Reads, readAny, e5, e2, e4, e3, e6]

theorem opt_any_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default
        (core.option.Option.Insts.RindHighAsn1Type high.asn1.Any.Insts.RindHighAsn1Type) p
      ⦃ x => Reads readOptAny (Option.map anyV) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, core.option.Option.Insts.RindHighAsn1Type.TAG,
    high.asn1.Any.Insts.RindHighAsn1Type.TAG, bind_ok,
    core.option.Option.Insts.RindHighAsn1Type.parse_with_tag, high.asn1.Parser.left]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · have h0 : ¬ Slice.len p.input > 0#usize := by scalar_tac
    simp [h0, Reads, readOptAny, hp]
  · have h0 : Slice.len p.input > 0#usize := by scalar_tac
    simp only [h0, ↓reduceIte]
    step with any_spec p 0#u8 as ⟨r, p1, h1⟩
    rcases r <;> simp_all [Reads, readOptAny]

theorem algid_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type p
      ⦃ x => Reads readAlgId (fun a => (a.algorithm, a.parameters.map anyV)) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default,
    high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with oid_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with o | e
    · step with opt_any_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with a | e
      · rcases hp3 : p3.input.val with _ | ⟨y, ys⟩ <;>
          simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readAlgId]
      · simp_all [Reads, readAlgId]
    · simp_all [Reads, readAlgId]
  · simp_all [Reads, readAlgId]

theorem ctx_implicit_spec {T α : Type} (ID : U8) (inst : high.asn1.Type T)
    (R : List U8 → Option (α × List U8)) (f : T → α) (tag : U8) (p : high.asn1.Parser)
    (hi : inst.parse_with_tag p tag ⦃ x => Reads R f p.input.val x ⦄) :
    high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag ID false inst p tag
      ⦃ x => Reads (readCtx tag R) (fun c => Option.map f c.1) p.input.val x ⦄ := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readCtx, hp]
  · by_cases hb : tag = b
    · subst hb
      simp [List.head?, high.asn1.Tag.acceptable]
      step with hi as ⟨r, p1, h1⟩
      rcases r <;> simp_all [Reads, readCtx]
    · simp [List.head?, high.asn1.Tag.acceptable, hb, Reads, readCtx, Ne.symm hb, hp]

theorem ctx_explicit_spec {T α : Type} (ID : U8) (inst : high.asn1.Type T)
    (R : List U8 → Option (α × List U8)) (f : T → α) (tag : U8) (p : high.asn1.Parser)
    (hi : ∀ q : high.asn1.Parser, inst.parse q ⦃ x => Reads R f q.input.val x ⦄) :
    high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag ID true inst p tag
      ⦃ x => Reads (readCtx tag (readExplicit tag R)) (fun c => Option.map f c.1) p.input.val x ⦄ := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.parse_with_tag
  simp only [high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readCtx, hp]
  · by_cases hb : tag = b
    · subst hb
      simp [List.head?, high.asn1.Tag.acceptable, high.asn1.Parser.descend]
      step with take_spec p tag as ⟨x1, h1⟩
      obtain ⟨r, p1⟩ := x1
      rcases r with ⟨tg, body⟩ | e
      · simp only at h1
        simp only [bind_ok, high.asn1.Parser.new]
        step with hi { input := body } as ⟨r2, p2, h2⟩
        rcases r2 with v | e
        · rcases hp2 : p2.input.val with _ | ⟨y, ys⟩ <;>
            simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readCtx, readExplicit]
        · simp_all [Reads, readCtx, readExplicit]
      · simp_all [Reads, readCtx, readExplicit]
    · simp [List.head?, high.asn1.Tag.acceptable, hb, Reads, readCtx, Ne.symm hb, hp]

theorem ctx_tag_ecpk_curve :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 0#u8 true high.asn1.ObjectId.Insts.RindHighAsn1Type
      = ok 0xa0#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp [high.asn1.Tag.context, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED, lift]
  decide

theorem ctx_tag_ecpk_pub :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 1#u8 true high.asn1.BitString.Insts.RindHighAsn1Type
      = ok 0xa1#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp [high.asn1.Tag.context, high.asn1.Tag.CONTEXT_SPECIFIC, high.asn1.Tag.CONSTRUCTED, lift]
  decide

theorem ctx_tag_oak_attrs :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 0#u8 false high.asn1.SetOf.Insts.RindHighAsn1Type
      = ok 0xa0#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp only [high.asn1.Tag.context, high.asn1.Tag.constructed, high.asn1.Tag.CONTEXT_SPECIFIC,
    high.asn1.Tag.CONSTRUCTED, high.asn1.SetOf.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SET, lift,
    bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp_all +decide
  · simp +decide

theorem ctx_tag_oak_pub :
    high.asn1.Context.Insts.RindHighAsn1Type.TAG 1#u8 false high.asn1.BitString.Insts.RindHighAsn1Type
      = ok 0x81#u8 := by
  unfold high.asn1.Context.Insts.RindHighAsn1Type.TAG
  simp only [high.asn1.Tag.context, high.asn1.Tag.constructed, high.asn1.Tag.CONTEXT_SPECIFIC,
    high.asn1.Tag.CONSTRUCTED, high.asn1.BitString.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.BIT_STRING, lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp_all +decide
  · simp +decide

theorem into_usize_loop_spec (c : Slice U8) (it : core.ops.range.Range Usize) (v : Usize)
    (hs : it.start.val ≤ c.val.length) (he : it.end.val = c.val.length)
    (hw : 8 * c.val.length ≤ Usize.numBits) (hv : v.val = beNat (c.val.take it.start.val)) :
    high.asn1.Integer.into_usize_loop it c v ⦃ r => r.val = beNat c.val ⦄ := by
  unfold high.asn1.Integer.into_usize_loop
  apply loop.spec_decr_nat (fun x => c.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ c.val.length ∧ x.1.end.val = c.val.length ∧
      x.2.val = beNat (c.val.take x.1.start.val))
  · rintro ⟨it, v⟩ ⟨hs, he, hv⟩
    simp only at hs he hv ⊢
    unfold high.asn1.Integer.into_usize_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      step*
      case hy => cases System.Platform.numBits_eq <;> simp [*]
      have hk : it.start.val < c.val.length := by omega
      have hvb : v.val < 256 ^ it.start.val := by
        rw [hv]; simpa [Nat.min_eq_left hs] using beNat_lt (c.val.take it.start.val)
      have hsize : Usize.size = 2 ^ Usize.numBits := by simp [Usize.size, Usize.numBits]
      have hsz : 256 ^ (it.start.val + 1) ≤ Usize.size := by
        have h1 : 256 ^ (it.start.val + 1) ≤ 256 ^ c.val.length := Nat.pow_le_pow_right (by norm_num) hk
        have h2 : (256:ℕ) ^ c.val.length = 2 ^ (8 * c.val.length) := by rw [pow_mul]; norm_num
        have h3 : 2 ^ (8 * c.val.length) ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) hw
        omega
      have hi1v : i1.val = v.val * 256 := by
        rw [i1_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        rw [pow_succ] at hsz
        norm_num
        nlinarith
      subst i2_post
      have hb : (c.val[it.start.val]).val < 256 := (c.val[it.start.val]).hBounds
      have hor : i1.val ||| (c.val[it.start.val]).val = v.val * 256 + (c.val[it.start.val]).val := by
        rw [hi1v, show v.val * 256 = v.val <<< 8 by rw [Nat.shiftLeft_eq]]
        exact (Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb) _).symm
      have htake : c.val.take (it.start.val + 1) = c.val.take it.start.val ++ [c.val[it.start.val]] :=
        List.take_succ_eq_append_getElem hk
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨by omega, by rw [hen]; exact he, ?_, by omega⟩
      rw [UScalar.val_or, core.convert.num.FromUsizeU8.from_val_eq, hor, hst, htake, beNat_append, ← hv]
      simp [beNat, leNat]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it.start.val = c.val.length := by omega
      simp [WP.spec_ok, hv, this]
  · exact ⟨hs, he, hv⟩

theorem into_usize_spec (n : high.asn1.Integer) :
    high.asn1.Integer.into_usize n ⦃ r => match r with
      | .Ok v => isNeg n.twos_complement.val = false ∧ v.val = beNat n.twos_complement.val
      | .Err _ => isNeg n.twos_complement.val = true ∨ 4 < n.twos_complement.val.length ⦄ := by
  unfold high.asn1.Integer.into_usize
  simp only [is_negative_eq, bind_ok]
  by_cases hn : isNeg n.twos_complement.val = true
  · simp [hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    step*
    · rename_i hgt
      have hi1 : i1.val = UScalarTy.Usize.numBits / 8 := by rw [i1_post, U32.cast_Usize_val_eq, i_post]
      have : i1.val ≥ 4 := by
        rw [hi1]; cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      right
      have : i1.val < n.twos_complement.len.val := hgt
      simp at this
      omega
    · rename_i hle
      have hi1 : i1.val = UScalarTy.Usize.numBits / 8 := by rw [i1_post, U32.cast_Usize_val_eq, i_post]
      have hle' : ¬ i1.val < n.twos_complement.len.val := hle
      simp only [Slice.len_val] at hle'
      have hw : 8 * n.twos_complement.val.length ≤ Usize.numBits := by
        rw [hi1] at hle'
        have : n.twos_complement.length = n.twos_complement.val.length := rfl
        simp only [Usize.numBits]
        omega
      step with into_usize_loop_spec n.twos_complement { start := 0#usize, «end» := n.twos_complement.len }
        0#usize (by simp) (by simp) hw (by simp [beNat, leNat]) as ⟨v, hv⟩
      simp [hv]

theorem readInt_minimal {l c t : List U8} (h : readInt l = some (c, t)) : minimalInt c = true := by
  unfold readInt at h
  split at h
  · split_ifs at h with hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hm
  · simp at h

theorem derUInt_lt_two {x : Nat} (hx : x < 2) : derUInt x = [byte x] := by
  interval_cases x
  · simp [derUInt, beMin]
  · norm_num [derUInt, beMin, Nat.digits_of_lt]

/-- A minimal, nonnegative INTEGER's contents of value 0 or 1 are the one
octet of that value. -/
theorem small_int {c : List U8} (hm : minimalInt c = true) (hn : isNeg c = false) (hs : beNat c < 2) :
    c = [byte (beNat c)] := by
  have h := derUInt_of_minimal hm hn
  rw [derUInt_lt_two hs] at h
  exact h

theorem readEnum_eq {vals : List Nat} (hv : ∀ n ∈ vals, n < 2) {l c t : List U8}
    (h : readInt l = some (c, t)) :
    readEnum vals l = if isNeg c = false ∧ beNat c ∈ vals then some (beNat c, t) else none := by
  have hm := readInt_minimal h
  unfold readEnum
  rw [h]
  split
  · rename_i b t' heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hbn : beNat [b] = b.val := by simp [beNat, leNat]
    by_cases hb : b.val ∈ vals
    · have := hv _ hb
      simp [hb, hbn, isNeg]
      omega
    · simp [hb, hbn]
  · rename_i hne
    split_ifs with hc
    · exfalso
      obtain ⟨hn, hc⟩ := hc
      have := small_int hm hn (hv _ hc)
      exact hne _ _ (by rw [this])
    · rfl

theorem pkcs8ver_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.Pkcs8Version.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readEnum [0, 1])
        (fun v => match v with | .Pkcs8v1 => 0 | .Pkcs8v2 => 1) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.Pkcs8Version.Insts.RindHighAsn1Type.TAG,
    bind_ok, high.asn1.pkix.Pkcs8Version.Insts.RindHighAsn1Type.parse_with_tag]
  have hi := integer_parse_spec p
  simp only [high.asn1.Integer.Insts.RindHighAsn1Type.TAG] at hi
  step with hi as ⟨r, p1, h1⟩
  rcases r with i | e
  · simp only at h1
    have he := readEnum_eq (vals := [0, 1]) (by simp) h1
    have hm := readInt_minimal h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with into_usize_spec i as ⟨r2, h2⟩
    rcases r2 with v | e
    · obtain ⟨hn, hv⟩ := h2
      simp only [bind_ok]
      split <;> rename_i hval <;> simp_all [Reads]
    · have : ¬ (isNeg i.twos_complement.val = false ∧ beNat i.twos_complement.val ∈ [0, 1]) := by
        rintro ⟨hn, hc⟩
        have hs := small_int hm hn (by simp at hc; omega)
        rcases h2 with h2 | h2
        · rw [hn] at h2; exact Bool.false_ne_true h2
        · rw [hs] at h2; simp at h2
      simp_all [Reads]
  · simp_all [Reads, readEnum]

theorem ecver_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.EcPrivateKeyVer.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readEnum [1]) (fun _ => 1) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.EcPrivateKeyVer.Insts.RindHighAsn1Type.TAG,
    bind_ok, high.asn1.pkix.EcPrivateKeyVer.Insts.RindHighAsn1Type.parse_with_tag]
  have hi := integer_parse_spec p
  simp only [high.asn1.Integer.Insts.RindHighAsn1Type.TAG] at hi
  step with hi as ⟨r, p1, h1⟩
  rcases r with i | e
  · simp only at h1
    have he := readEnum_eq (vals := [1]) (by simp) h1
    have hm := readInt_minimal h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with into_usize_spec i as ⟨r2, h2⟩
    rcases r2 with v | e
    · obtain ⟨hn, hv⟩ := h2
      simp only [bind_ok]
      split <;> rename_i hval <;> simp_all [Reads]
    · have : ¬ (isNeg i.twos_complement.val = false ∧ beNat i.twos_complement.val ∈ [1]) := by
        rintro ⟨hn, hc⟩
        have hs := small_int hm hn (by simp at hc; omega)
        rcases h2 with h2 | h2
        · rw [hn] at h2; exact Bool.false_ne_true h2
        · rw [hs] at h2; simp at h2
      simp_all [Reads]
  · simp_all [Reads, readEnum]

theorem from_bytes_reads {T α : Type} (inst : high.asn1.Type T) (R : List U8 → Option (α × List U8))
    (f : T → α) (b : Slice U8) (h : inst.parse { input := b } ⦃ x => Reads R f b.val x ⦄) :
    high.asn1.Type.from_bytes.default inst b ⦃ r => match r with
      | .Ok v => whole R b.val = some (f v)
      | .Err _ => whole R b.val = none ⦄ := by
  simp only [high.asn1.Type.from_bytes.default, high.asn1.Parser.new, bind_ok]
  step with h as ⟨r, p1, h1⟩
  rcases r with v | e
  · rcases hp1 : p1.input.val with _ | ⟨y, ys⟩ <;>
      simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, whole]
  · simp_all [Reads, whole]

/-- What rind keeps of an `ECPrivateKey`. -/
def ecpkV (k : high.asn1.pkix.EcPrivateKey) : EcPkV :=
  ⟨k.privateKey.octets.val, k.parameters.1, k.publicKey.1.map (·.octets.val)⟩

theorem ecpk_parse_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type p
      ⦃ x => Reads readEcPkT ecpkV p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with ecver_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with v | e
    · step with octets_default_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with o | e
      · simp only [high.asn1.Type.parse.default, ctx_tag_ecpk_curve, bind_ok]
        step with ctx_explicit_spec 0#u8 high.asn1.ObjectId.Insts.RindHighAsn1Type readOid id 0xa0#u8 p3
          oid_spec as ⟨r4, p4, h4⟩
        rcases r4 with c | e
        · obtain ⟨co, u⟩ := c
          simp only [ctx_tag_ecpk_pub, bind_ok]
          step with ctx_explicit_spec 1#u8 high.asn1.BitString.Insts.RindHighAsn1Type (readBits 3#u8)
            (·.octets.val) 0xa1#u8 p4 bits_default_spec as ⟨r5, p5, h5⟩
          rcases r5 with pb | e
          · obtain ⟨po, u'⟩ := pb
            rcases hp5 : p5.input.val with _ | ⟨y, ys⟩ <;>
              simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readEcPkT, ecpkV]
          · simp_all [Reads, readEcPkT]
        · simp_all [Reads, readEcPkT]
      · simp_all [Reads, readEcPkT]
    · simp_all [Reads, readEcPkT]
  · simp_all [Reads, readEcPkT]

/-- What rind keeps of a `OneAsymmetricKey`. -/
def oakV (k : high.asn1.pkix.OneAsymmetricKey) : OakV :=
  ⟨match k.version with | .Pkcs8v1 => 0 | .Pkcs8v2 => 1, k.privateKeyAlgorithm.algorithm,
    k.privateKeyAlgorithm.parameters.map anyV, k.privateKey.octets.val,
    k.attributes.1.map (·.elements.val), k.publicKey.1.map (·.octets.val)⟩

theorem oak_parse_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type p
      ⦃ x => Reads readOakT oakV p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default,
    high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with pkcs8ver_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with v | e
    · step with algid_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with ai | e
      · step with octets_default_spec p3 as ⟨r4, p4, h4⟩
        rcases r4 with o | e
        · simp only [high.asn1.Type.parse.default, ctx_tag_oak_attrs, bind_ok]
          step with ctx_implicit_spec 0#u8 high.asn1.SetOf.Insts.RindHighAsn1Type (readTlv 0xa0#u8)
            (·.elements.val) 0xa0#u8 p4 (setof_spec p4 0xa0#u8) as ⟨r5, p5, h5⟩
          rcases r5 with c | e
          · obtain ⟨co, u⟩ := c
            simp only [ctx_tag_oak_pub, bind_ok]
            step with ctx_implicit_spec 1#u8 high.asn1.BitString.Insts.RindHighAsn1Type
              (readBits 0x81#u8) (·.octets.val) 0x81#u8 p5 (bits_spec p5 0x81#u8) as ⟨r6, p6, h6⟩
            rcases r6 with pb | e
            · obtain ⟨po, u'⟩ := pb
              rcases hp6 : p6.input.val with _ | ⟨y, ys⟩ <;>
                simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readOakT, oakV]
            · simp_all [Reads, readOakT]
          · simp_all [Reads, readOakT]
        · simp_all [Reads, readOakT]
      · simp_all [Reads, readOakT]
    · simp_all [Reads, readOakT]
  · simp_all [Reads, readOakT]

/-- What rind keeps of a `SubjectPublicKeyInfo`. -/
def spkiV (k : high.asn1.pkix.SubjectPublicKeyInfo) :
    (high.asn1.ObjectId × Option AnyV) × List U8 :=
  ((k.algorithm.algorithm, k.algorithm.parameters.map anyV), k.subjectPublicKey.octets.val)

theorem spki_parse_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type p
      ⦃ x => Reads readSpkiT spkiV p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default,
    high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with algid_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with ai | e
    · step with bits_default_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with bs | e
      · rcases hp3 : p3.input.val with _ | ⟨y, ys⟩ <;>
          simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readSpkiT, spkiV]
      · simp_all [Reads, readSpkiT]
    · simp_all [Reads, readSpkiT]
  · simp_all [Reads, readSpkiT]

/-- `RSAPublicKey::from_bytes`, PKCS#1's public key: `EcdsaSigValue`'s
shape, a SEQUENCE of two INTEGERs with nothing after either. -/
theorem rsa_public_key_spec (b : Slice U8) :
    high.asn1.Type.from_bytes.default high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type b ⦃ r =>
      match r with
      | .Ok v => readSig b.val = some (v.modulus.twos_complement.val, v.publicExponent.twos_complement.val)
      | .Err _ => readSig b.val = none ⦄ := by
  simp only [high.asn1.Type.from_bytes.default, high.asn1.Parser.new, bind_ok,
    high.asn1.Type.parse.default, high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.SEQUENCE, high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec { input := b } 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step with integer_parse_spec { input := body } as ⟨x2, h2⟩
    obtain ⟨r2, p2⟩ := x2
    rcases r2 with ri | e
    · simp only at h2
      step with integer_parse_spec p2 as ⟨x3, h3⟩
      obtain ⟨r3, p3⟩ := x3
      rcases r3 with si | e
      · simp only at h3
        rcases hp3 : p3.input.val with _ | ⟨x, xs⟩ <;> rcases hp1 : p1.input.val with _ | ⟨y, ys⟩ <;>
          simp [high.asn1.Parser.check_end, high.asn1.Parser.left, Slice.len, hp3, hp1, readSig, h1, h2, h3]
      · simp only at h3
        rcases hp1 : p1.input.val with _ | ⟨y, ys⟩ <;> simp [readSig, h1, h2, h3, hp1]
    · simp only at h2
      rcases hp1 : p1.input.val with _ | ⟨y, ys⟩ <;> simp [readSig, h1, h2, hp1]
  · simp only at h1
    simp [readSig, h1]

theorem rsa_version_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.Version.Insts.RindHighAsn1Type p
      ⦃ x => Reads (readEnum [0, 1])
        (fun v => match v with | .two_prime => 0 | .multi => 1) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.Version.Insts.RindHighAsn1Type.TAG,
    bind_ok, high.asn1.pkix.Version.Insts.RindHighAsn1Type.parse_with_tag]
  have hi := integer_parse_spec p
  simp only [high.asn1.Integer.Insts.RindHighAsn1Type.TAG] at hi
  step with hi as ⟨r, p1, h1⟩
  rcases r with i | e
  · simp only at h1
    have he := readEnum_eq (vals := [0, 1]) (by simp) h1
    have hm := readInt_minimal h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with into_usize_spec i as ⟨r2, h2⟩
    rcases r2 with v | e
    · obtain ⟨hn, hv⟩ := h2
      simp only [bind_ok]
      split <;> rename_i hval <;> simp_all [Reads]
    · have : ¬ (isNeg i.twos_complement.val = false ∧ beNat i.twos_complement.val ∈ [0, 1]) := by
        rintro ⟨hn, hc⟩
        have hs := small_int hm hn (by simp at hc; omega)
        rcases h2 with h2 | h2
        · rw [hn] at h2; exact Bool.false_ne_true h2
        · rw [hs] at h2; simp at h2
      simp_all [Reads]
  · simp_all [Reads, readEnum]

/-- What rind keeps of an `RSAPrivateKey`: its version and its integers. -/
def rsaPrivV (k : high.asn1.pkix.RSAPrivateKey) : Nat × RsaPrivV :=
  (match k.version with | .two_prime => 0 | .multi => 1,
    ⟨k.modulus.twos_complement.val, k.publicExponent.twos_complement.val,
      k.privateExponent.twos_complement.val, k.prime1.twos_complement.val,
      k.prime2.twos_complement.val, k.exponent1.twos_complement.val,
      k.exponent2.twos_complement.val, k.coefficient.twos_complement.val⟩)

theorem rsa_priv_parse_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type p
      ⦃ x => Reads readRsaPrivT rsaPrivV p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default,
    high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type.parse_with_tag,
    high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with rsa_version_spec { input := body } as ⟨r2, q0, h2⟩
    rcases r2 with v | e
    · step with int_spec q0 as ⟨r3, q1, h3⟩
      rcases r3 with i1 | e
      · step with int_spec q1 as ⟨r4, q2, h4⟩
        rcases r4 with i2 | e
        · step with int_spec q2 as ⟨r5, q3, h5⟩
          rcases r5 with i3 | e
          · step with int_spec q3 as ⟨r6, q4, h6⟩
            rcases r6 with i4 | e
            · step with int_spec q4 as ⟨r7, q5, h7⟩
              rcases r7 with i5 | e
              · step with int_spec q5 as ⟨r8, q6, h8⟩
                rcases r8 with i6 | e
                · step with int_spec q6 as ⟨r9, q7, h9⟩
                  rcases r9 with i7 | e
                  · step with int_spec q7 as ⟨r10, q8, h10⟩
                    rcases r10 with i8 | e
                    · rcases hq8 : q8.input.val with _ | ⟨y, ys⟩ <;>
                        simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads,
                          readRsaPrivT, rsaPrivV]
                    · simp_all [Reads, readRsaPrivT]
                  · simp_all [Reads, readRsaPrivT]
                · simp_all [Reads, readRsaPrivT]
              · simp_all [Reads, readRsaPrivT]
            · simp_all [Reads, readRsaPrivT]
          · simp_all [Reads, readRsaPrivT]
        · simp_all [Reads, readRsaPrivT]
      · simp_all [Reads, readRsaPrivT]
    · simp_all [Reads, readRsaPrivT]
  · simp_all [Reads, readRsaPrivT]

/-! ## Key decoders -/

theorem into_key_err (e : error.KeyFormatError) :
    core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromKeyFormatError e =
      ok (.KeyRejected e) := rfl

/-- `decode_key` maps `from_bytes`'s error into `KeyRejected`, changing nothing
else. -/
theorem decode_key_of {T α : Type} (inst : high.asn1.Type T) (der : Slice U8) (A : Option α)
    (f : T → α) (hfb : inst.from_bytes = high.asn1.Type.from_bytes.default inst)
    (h : high.asn1.Type.from_bytes.default inst der ⦃ r => match r with
      | .Ok v => A = some (f v)
      | .Err _ => A = none ⦄) :
    high.asn1.decode_key inst der ⦃ r => match r with
      | .Ok v => A = some (f v)
      | .Err _ => A = none ⦄ := by
  unfold high.asn1.decode_key
  rw [hfb]
  step with h as ⟨r, hr⟩
  rcases r with v | e <;> simp_all [error.Error.Insts.CoreConvertFromKeyFormatError.from]

theorem decode_key_reads {T α : Type} (inst : high.asn1.Type T)
    (R : List U8 → Option (α × List U8)) (f : T → α) (der : Slice U8)
    (hfb : inst.from_bytes = high.asn1.Type.from_bytes.default inst)
    (h : inst.parse { input := der } ⦃ x => Reads R f der.val x ⦄) :
    high.asn1.decode_key inst der ⦃ r => match r with
      | .Ok v => whole R der.val = some (f v)
      | .Err _ => whole R der.val = none ⦄ :=
  decode_key_of inst der (whole R der.val) f hfb (from_bytes_reads inst R f der h)

theorem decode_rsa_public_key_spec (der : Slice U8) :
    high.asn1.decode_key high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type der ⦃ r =>
      match r with
      | .Ok v => readSig der.val = some (v.modulus.twos_complement.val,
          v.publicExponent.twos_complement.val)
      | .Err _ => readSig der.val = none ⦄ := by
  rw [high.asn1.decode_key, show high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.from_bytes =
    high.asn1.Type.from_bytes.default high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type from rfl]
  step with rsa_public_key_spec der as ⟨r, hr⟩
  rcases r with v | e <;> simp_all [error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `[u8] == [u8]`. -/
theorem bytes_eq_spec (s t : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t ⦃ b => b = decide (s.val = t.val) ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s t
    (fun x y => by simp [liftFun2]))
  intro b hb
  rw [Slice.eq_iff] at hb
  cases b <;> simp_all

/-- `asn1::same_any`: its first argument, and whether the two are equal, as
`anyV` sees them. -/
theorem same_any_spec (a b : Option high.asn1.Any) :
    high.asn1.same_any a b ⦃ r => r = (a, decide (a.map anyV = b.map anyV)) ⦄ := by
  unfold high.asn1.same_any
  rcases a with _ | a <;> rcases b with _ | b <;> simp
  · cases a <;> simp
  cases a <;> cases b <;> simp [anyV]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with bytes_eq_spec as ⟨r, hr⟩; simp [hr]
  · step with oid_eq_spec as ⟨r, hr⟩; simp [hr]

theorem pkcs8_version_eq (a : high.asn1.pkix.Pkcs8Version) :
    high.asn1.pkix.Pkcs8Version.Insts.CoreCmpPartialEqPkcs8Version.eq a .Pkcs8v1 =
      ok (match a with | .Pkcs8v1 => true | .Pkcs8v2 => false) := by
  cases a <;> simp [high.asn1.pkix.Pkcs8Version.Insts.CoreCmpPartialEqPkcs8Version.eq,
    high.asn1.pkix.Pkcs8Version.read_discriminant]

theorem oid_clone_spec (o : high.asn1.ObjectId) :
    high.asn1.ObjectId.Insts.CoreCloneClone.clone o ⦃ o' => o' = o ⦄ := by
  unfold high.asn1.ObjectId.Insts.CoreCloneClone.clone
  step*
  simp only [lift, core.clone.impls.CloneUsize.clone, bind_ok, WP.spec_ok]
  rw [← a_post]

/-- `pkcs8::Key::decode`: a PKCS#8 document of one of `algs` with parameters
`params`, with no public key if it is of version 1 (RFC 5208's). -/
def decodePkcs8 (algs : List high.asn1.ObjectId) (params : Option AnyV) (l : List U8) :
    Option OakV :=
  match readOak l with
  | some k =>
    if (k.version = 0 → k.pub = none) ∧ k.alg ∈ algs ∧ k.params = params then some k else none
  | none => none

theorem pkcs8_decode_spec (slice : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    high.pkcs8.Key.decode slice algorithms parameters ⦃ r => match r with
      | .Ok k => decodePkcs8 algorithms.val (parameters.map anyV) slice.val = some (oakV k)
      | .Err _ => decodePkcs8 algorithms.val (parameters.map anyV) slice.val = none ⦄ := by
  unfold high.pkcs8.Key.decode
  step with decode_key_reads high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type readOakT oakV
    slice rfl (oak_parse_spec _) as ⟨r, hr⟩
  rcases r with k | e
  · have hd : readOak slice.val = some (oakV k) := hr
    obtain ⟨kv, ⟨ka, kp⟩, kk, ⟨o, u⟩, ⟨o1, u1⟩⟩ := k
    cases u
    cases u1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, pkcs8_version_eq]
    cases kv <;> cases o1 <;>
      simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    any_goals (simp [decodePkcs8, hd, oakV]; done)
    all_goals
      step with is_one_of_spec ka algorithms.val algorithms rfl as ⟨b, hb⟩
      subst hb
      by_cases hm : ka ∈ algorithms.val
      · simp only [hm, decide_true, ite_true]
        step with same_any_spec kp parameters as ⟨r, hr⟩
        subst_vars
        by_cases hp : r.map anyV = parameters.map anyV
        · simp [hp, decodePkcs8, hd, oakV, hm]
        · simp [hp, decodePkcs8, hd, oakV, hm]
      · simp [hm, decodePkcs8, hd, oakV]
  · have hd : readOak slice.val = none := hr
    simp [decodePkcs8, hd]

/-- `sec1::decode`: an `ECPrivateKey` naming `curve` or no curve, as its
private key's octets and its public key's, if it has one. -/
def decodeSec1 (curve : high.asn1.ObjectId) (l : List U8) :
    Option (List U8 × Option (List U8)) :=
  match readEcPk l with
  | some k => if k.curve = none ∨ k.curve = some curve then some (k.key, k.pub) else none
  | none => none

theorem sec1_decode_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode der curve ⦃ r => match r with
      | .Ok d => decodeSec1 curve der.val = some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => decodeSec1 curve der.val = none ⦄ := by
  unfold high.sec1.decode
  step with decode_key_reads high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type readEcPkT ecpkV
    der rfl (ecpk_parse_spec _) as ⟨r, hr⟩
  rcases r with k | e
  · have hd : readEcPk der.val = some (ecpkV k) := hr
    obtain ⟨kv, kk, ⟨c, u⟩, ⟨pb, u1⟩⟩ := k
    cases u
    cases u1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases c with _ | x <;> rcases pb with _ | y <;>
      simp [high.asn1.OctetString.as_octets, high.asn1.BitString.as_octets, decodeSec1, hd, ecpkV]
    all_goals
      step with oid_eq_spec x curve as ⟨b, hb⟩
      subst hb
      by_cases hc : x = curve <;>
        simp [hc, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · have hd : readEcPk der.val = none := hr
    simp [decodeSec1, hd]

/-- `sec1::decode_pkcs8`: a PKCS#8 `id-ecPublicKey` key on `curve` whose
private key is an `ECPrivateKey` (`decodeSec1`), with no public key outside it. -/
def decodeSec1Pkcs8 (curve : high.asn1.ObjectId) (l : List U8) :
    Option (List U8 × Option (List U8)) :=
  match decodePkcs8 [ecPublicKeyOid] (some (.oid curve)) l with
  | some k => if k.pub = none then decodeSec1 curve k.key else none
  | none => none

theorem sec1_decode_pkcs8_spec (der : Slice U8) (curve : high.asn1.ObjectId) :
    high.sec1.decode_pkcs8 der curve ⦃ r => match r with
      | .Ok d => decodeSec1Pkcs8 curve der.val = some (d.private_key.val, d.public_key.map (·.val))
      | .Err _ => decodeSec1Pkcs8 curve der.val = none ⦄ := by
  unfold high.sec1.decode_pkcs8
  step with id_ecPublicKey_spec as ⟨oi, hoi⟩
  step*
  step with oid_clone_spec curve as ⟨oi1, hoi1⟩
  step with pkcs8_decode_spec der s (some (high.asn1.Any.ObjectId oi1)) as ⟨r, hr⟩
  have hs : s.val = [ecPublicKeyOid] := by rw [s_post, hoi]; rfl
  rw [hs, hoi1] at hr
  rcases r with k | e
  · obtain ⟨kv, ka, kk, ⟨o, u⟩, ⟨o1, u1⟩⟩ := k
    cases u
    cases u1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases o1 with _ | pb
    · simp [high.pkcs8.Key.v1_private_key, high.pkcs8.Key.private_key,
        high.asn1.OctetString.as_octets]
      step with sec1_decode_spec kk.octets curve as ⟨r2, hr2⟩
      rcases r2 with d | e2 <;> simp_all [decodeSec1Pkcs8, oakV, anyV]
    · simp_all [high.pkcs8.Key.v1_private_key, decodeSec1Pkcs8, oakV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [decodeSec1Pkcs8, anyV]

/-- `spki::decode`: a `SubjectPublicKeyInfo` of one of `algs` with parameters
`params`, as its key's octets. -/
def decodeSpki (algs : List high.asn1.ObjectId) (params : Option AnyV) (l : List U8) :
    Option (List U8) :=
  match readSpki l with
  | some ((a, p), k) => if a ∈ algs ∧ p = params then some k else none
  | none => none

theorem spki_decode_spec (der : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    high.spki.decode der algorithms parameters ⦃ r => match r with
      | .Ok s => decodeSpki algorithms.val (parameters.map anyV) der.val = some s.val
      | .Err _ => decodeSpki algorithms.val (parameters.map anyV) der.val = none ⦄ := by
  unfold high.spki.decode
  step with decode_key_reads high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type readSpkiT
    spkiV der rfl (spki_parse_spec _) as ⟨r, hr⟩
  rcases r with k | e
  · have hd : readSpki der.val = some (spkiV k) := hr
    obtain ⟨⟨ka, kp⟩, kb⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with is_one_of_spec ka algorithms.val algorithms rfl as ⟨b, hb⟩
    subst hb
    by_cases hm : ka ∈ algorithms.val
    · simp only [hm, decide_true, ite_true]
      step with same_any_spec kp parameters as ⟨r, hr⟩
      subst hr
      by_cases hp : kp.map anyV = parameters.map anyV
      · simp [hp, decodeSpki, hd, spkiV, hm, high.asn1.BitString.as_octets]
      · simp [hp, decodeSpki, hd, spkiV, hm, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [hm, decodeSpki, hd, spkiV, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · have hd : readSpki der.val = none := hr
    simp [decodeSpki, hd]

/-- `rsa::pkcs1_components`: an `RSAPublicKey`'s modulus and public exponent,
neither negative. -/
def pkcs1Components (l : List U8) : Option (List U8 × List U8) :=
  match readSig l with
  | some (n, e) => if isNeg n = false ∧ isNeg e = false then some (n, e) else none
  | none => none

theorem pkcs1_components_spec (bytes : Slice U8) :
    high.rsa.pkcs1_components bytes ⦃ r => match r with
      | .Ok p => pkcs1Components bytes.val = some (p.1.val, p.2.val)
      | .Err _ => pkcs1Components bytes.val = none ⦄ := by
  unfold high.rsa.pkcs1_components
  step with decode_rsa_public_key_spec bytes as ⟨r, hr⟩
  rcases r with k | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, is_negative_eq]
    by_cases hn : isNeg k.modulus.twos_complement.val <;>
      by_cases he : isNeg k.publicExponent.twos_complement.val <;>
      simp [hn, he, pkcs1Components, hr, high.asn1.Integer.as_bytes,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [pkcs1Components]

/-- `rsa::spki_components`: an RSA `SubjectPublicKeyInfo` (`rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa`, with NULL or absent parameters) whose key is
an `RSAPublicKey` (`pkcs1Components`). -/
def spkiComponents (l : List U8) : Option (List U8 × List U8) :=
  match readSpki l with
  | some ((a, p), k) =>
    if a ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] ∧ (p = none ∨ p = some .null) then
      pkcs1Components k
    else none
  | none => none

theorem spki_components_spec (bytes : Slice U8) :
    high.rsa.spki_components bytes ⦃ r => match r with
      | .Ok p => spkiComponents bytes.val = some (p.1.val, p.2.val)
      | .Err _ => spkiComponents bytes.val = none ⦄ := by
  unfold high.rsa.spki_components
  step with decode_key_reads high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type readSpkiT
    spkiV bytes rfl (spki_parse_spec _) as ⟨r, hr⟩
  rcases r with k | e
  · have hd : readSpki bytes.val = some (spkiV k) := hr
    obtain ⟨⟨ka, kp⟩, kb⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with rsaEncryption_spec as ⟨o1, h1⟩
    step with id_RSAES_OAEP_spec as ⟨o2, h2⟩
    step with id_ea_rsa_spec as ⟨o3, h3⟩
    subst h1 h2 h3
    step*
    step with is_one_of_spec ka [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] s
      (by rw [s_post]; rfl) as ⟨b, hb⟩
    subst hb
    by_cases hm : ka ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid]
    · simp only [hm, decide_true, ite_true]
      rcases kp with _ | ⟨n⟩ | ⟨i⟩ | ⟨o⟩ | ⟨bs⟩ | ⟨oi⟩
      · simp only [high.asn1.BitString.as_octets, bind_ok]
        step with pkcs1_components_spec kb.octets as ⟨r2, hr2⟩
        rcases r2 with p | e2 <;> simp_all [spkiComponents, spkiV]
      · simp only [high.asn1.BitString.as_octets, bind_ok]
        step with pkcs1_components_spec kb.octets as ⟨r2, hr2⟩
        rcases r2 with p | e2 <;> simp_all [spkiComponents, spkiV, anyV]
      all_goals simp_all [spkiComponents, spkiV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      simp_all [spkiComponents, spkiV, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · have hd : readSpki bytes.val = none := hr
    simp [spkiComponents, hd]

/-- A computation that meets a post returns a value meeting it. -/
private theorem spec_ok_exists {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- `rsa::sign_bit`: an INTEGER's sign bit, 1 if its first content octet's
top bit is set. -/
theorem sign_bit_eq (x : high.asn1.Integer) :
    high.rsa.sign_bit x = ok (if isNeg x.twos_complement.val then 1#u8 else 0#u8) := by
  unfold high.rsa.sign_bit
  rcases h : x.twos_complement.val with _ | ⟨b, t⟩
  · simp [high.asn1.Integer.as_bytes, core.slice.Slice.first, h, isNeg]
  · have key : ∀ y : BitVec 8, y >>> 7 = (if 128 ≤ y.toNat then 1#8 else 0#8) := by decide
    obtain ⟨z, hz, -, hzbv⟩ := spec_ok_exists (U8.ShiftRight_IScalar_spec b 7#i32 (by scalar_tac)
      (by scalar_tac))
    have h7 : (7#i32 : I32).toNat = 7 := rfl
    have hb : b >>> 7#i32 = ok (if 128 ≤ b.val then 1#u8 else 0#u8) := by
      rw [hz]
      congr 1
      rw [UScalar.eq_equiv_bv_eq, hzbv, h7, key b.bv]
      by_cases hc : 128 ≤ b.val <;> simp [hc]
    simp [high.asn1.Integer.as_bytes, core.slice.Slice.first, h, isNeg, hb]

/-- A byte widened to a word, as `private_components` reveals its sign bits,
is zero exactly when the byte is. -/
theorem from_u8_ne_zero (x : U8) :
    (core.convert.num.FromU64U8.from x != 0#u64) = (x != 0#u8) := by
  have h : (core.convert.num.FromU64U8.from x).val = x.val := by
    show (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.bv.isLt; omega)
  by_cases hx : x.val = 0
  · have h0 : x = 0#u8 := UScalar.eq_of_val_eq (by simpa using hx)
    have h1 : core.convert.num.FromU64U8.from x = 0#u64 := UScalar.eq_of_val_eq (by simp [h, hx])
    rw [h1, h0]
    rfl
  · have h0 : x ≠ 0#u8 := fun he => hx (by simp [he])
    have h1 : core.convert.num.FromU64U8.from x ≠ 0#u64 := fun he => hx (by rw [← h, he]; rfl)
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h0]

/-- `rsa::private_components`: an `RSAPrivateKey` of version 0, two-prime,
whose integers are all nonnegative. -/
def privateComponents (l : List U8) : Option RsaPrivV :=
  match readRsaPriv l with
  | some (v, k) =>
    if v = 0 ∧ isNeg k.n = false ∧ isNeg k.e = false ∧ isNeg k.d = false ∧ isNeg k.p = false ∧
        isNeg k.q = false ∧ isNeg k.dp = false ∧ isNeg k.dq = false ∧ isNeg k.qi = false then
      some k
    else none
  | none => none

/-- What `private_components` returns, by each slice's bytes. -/
def componentsV (c : high.rsa.Components) : RsaPrivV :=
  ⟨c.n.val, c.e.val, c.d.val, c.p.val, c.q.val, c.dp.val, c.dq.val, c.qi.val⟩

theorem private_components_spec (bytes : Slice U8) :
    high.rsa.private_components bytes ⦃ r => match r with
      | .Ok c => privateComponents bytes.val = some (componentsV c)
      | .Err _ => privateComponents bytes.val = none ⦄ := by
  unfold high.rsa.private_components
  step with decode_key_reads high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type readRsaPrivT
    rsaPrivV bytes rfl (rsa_priv_parse_spec _) as ⟨r, hr⟩
  rcases r with k | e
  · have hd : readRsaPriv bytes.val = some (rsaPrivV k) := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, is_negative_eq, sign_bit_eq,
      lift, low.ct.into_public, from_u8_ne_zero]
    rcases hv : k.version <;>
      simp [hv, privateComponents, hd, rsaPrivV, componentsV, high.asn1.Integer.as_bytes,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    split_ifs <;> simp_all
  · have hd : readRsaPriv bytes.val = none := hr
    simp [privateComponents, hd]

/-- `rsa::pkcs8_private_components`: a PKCS#8 document of `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with NULL parameters and no public key,
whose private key is an `RSAPrivateKey` (`privateComponents`). -/
def pkcs8PrivateComponents (l : List U8) : Option RsaPrivV :=
  match decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with
  | some k => if k.pub = none then privateComponents k.key else none
  | none => none

theorem pkcs8_private_components_spec (bytes : Slice U8) :
    high.rsa.pkcs8_private_components bytes ⦃ r => match r with
      | .Ok c => pkcs8PrivateComponents bytes.val = some (componentsV c)
      | .Err _ => pkcs8PrivateComponents bytes.val = none ⦄ := by
  unfold high.rsa.pkcs8_private_components
  step with rsaEncryption_spec as ⟨o1, h1⟩
  step with id_RSAES_OAEP_spec as ⟨o2, h2⟩
  step with id_ea_rsa_spec as ⟨o3, h3⟩
  subst h1 h2 h3
  step*
  step with pkcs8_decode_spec bytes s (some (high.asn1.Any.Null ())) as ⟨r, hr⟩
  have hs : s.val = [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] := by rw [s_post]; rfl
  rw [hs] at hr
  rcases r with k | e
  · obtain ⟨kv, ka, kk, ⟨o, u⟩, ⟨o1, u1⟩⟩ := k
    cases u
    cases u1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rcases o1 with _ | pb
    · simp [high.pkcs8.Key.v1_private_key, high.pkcs8.Key.private_key,
        high.asn1.OctetString.as_octets]
      step with private_components_spec kk.octets as ⟨r2, hr2⟩
      rcases r2 with c | e2 <;> simp_all [pkcs8PrivateComponents, oakV, anyV]
    · simp_all [high.pkcs8.Key.v1_private_key, pkcs8PrivateComponents, oakV, anyV,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp_all [pkcs8PrivateComponents, anyV]

/-! ## DER

Each reader accepts only X.690's DER encoding of what it returns: an input it
accepts is the encoder's output for that value, followed by the rest it
returns. Each encoder writes minimal lengths (`derTlv`), so with the minimal
INTEGERs the readers check, no two inputs read as the same value. -/

/-- A BIT STRING with no unused bits, of octets `c`. -/
def encBits (tag : U8) (c : List U8) : List U8 := derTlv tag (0#u8 :: c)

/-- An OBJECT IDENTIFIER. -/
def encOid (o : high.asn1.ObjectId) : List U8 := derTlv 6#u8 (oidBytes o)

/-- An `Any`. -/
def encAny : AnyV → List U8
  | .null => derTlv 5#u8 []
  | .int c => derTlv 2#u8 c
  | .octets c => derTlv 4#u8 c
  | .bits c => encBits 3#u8 c
  | .oid o => encOid o

/-- An `Any`'s DER constraint beyond its encoding: an INTEGER's contents are
minimal. -/
def AnyV.Der : AnyV → Prop
  | .int c => minimalInt c = true
  | _ => True

/-- An optional field, written only when present. -/
def encOpt {α : Type} (e : α → List U8) : Option α → List U8
  | some v => e v
  | none => []

/-- An `AlgorithmIdentifier`. -/
def encAlgId (o : high.asn1.ObjectId) (p : Option AnyV) : List U8 :=
  derTlv 48#u8 (encOid o ++ encOpt encAny p)

/-- An `asn1_enum!` value below 128. -/
def encEnum (n : Nat) : List U8 := derTlv 2#u8 [byte n]

/-- An `ECPrivateKey`. -/
def encEcPk (k : EcPkV) : List U8 :=
  derTlv 48#u8 (encEnum 1 ++ derTlv 4#u8 k.key ++
    encOpt (fun o => derTlv 0xa0#u8 (encOid o)) k.curve ++
    encOpt (fun c => derTlv 0xa1#u8 (encBits 3#u8 c)) k.pub)

/-- A `OneAsymmetricKey`, its attributes' contents as given. -/
def encOak (k : OakV) : List U8 :=
  derTlv 48#u8 (encEnum k.version ++ encAlgId k.alg k.params ++ derTlv 4#u8 k.key ++
    encOpt (derTlv 0xa0#u8) k.attrs ++ encOpt (encBits 0x81#u8) k.pub)

/-- A `SubjectPublicKeyInfo`. -/
def encSpki (v : (high.asn1.ObjectId × Option AnyV) × List U8) : List U8 :=
  derTlv 48#u8 (encAlgId v.1.1 v.1.2 ++ encBits 3#u8 v.2)

/-- An `RSAPublicKey` of modulus `n` and public exponent `e`. -/
def encRsaPub (n e : Nat) : List U8 := derTlv 48#u8 (derTlv 2#u8 (derUInt n) ++ derTlv 2#u8 (derUInt e))

/-- A two-prime `RSAPrivateKey`, version 0, of the integers whose values its
fields hold big-endian, each as a nonnegative INTEGER. -/
def encRsaPriv (k : RsaPrivV) : List U8 :=
  derTlv 48#u8 (encEnum 0 ++ derTlv 2#u8 (derUInt (beNat k.n)) ++ derTlv 2#u8 (derUInt (beNat k.e)) ++
    derTlv 2#u8 (derUInt (beNat k.d)) ++ derTlv 2#u8 (derUInt (beNat k.p)) ++
    derTlv 2#u8 (derUInt (beNat k.q)) ++ derTlv 2#u8 (derUInt (beNat k.dp)) ++
    derTlv 2#u8 (derUInt (beNat k.dq)) ++ derTlv 2#u8 (derUInt (beNat k.qi)))

theorem readBits_sound {tag : U8} {l c t : List U8} (h : readBits tag l = some (c, t)) :
    l = encBits tag c ++ t := by
  unfold readBits at h
  rcases hr : readTlv tag l with _ | ⟨_ | ⟨b, c'⟩, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hb, rfl, rfl⟩ := h
  have hb0 : b = 0#u8 := UScalar.eq_of_val_eq (by simpa using hb)
  rw [(readTlv_sound hr).1, hb0]; rfl

theorem readOid_sound {l t : List U8} {o : high.asn1.ObjectId} (h : readOid l = some (o, t)) :
    l = encOid o ++ t := by
  unfold readOid at h
  rcases hr : readTlv 6#u8 l with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hc, rfl, rfl⟩ := h
  rw [(readTlv_sound hr).1, encOid, oidBytes_mkOid hc]

theorem readInt_sound {l c t : List U8} (h : readInt l = some (c, t)) :
    l = derTlv 2#u8 c ++ t ∧ minimalInt c = true := by
  unfold readInt at h
  rcases hr : readTlv 2#u8 l with _ | ⟨c', t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hm, rfl, rfl⟩ := h
  exact ⟨(readTlv_sound hr).1, hm⟩

theorem readAny_sound {l t : List U8} {v : AnyV} (h : readAny l = some (v, t)) :
    l = encAny v ++ t ∧ v.Der := by
  unfold readAny at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
  simp only at h
  split_ifs at h
  · rcases hr : readNull (b :: l') with _ | ⟨u, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    unfold readNull at hr
    rcases hn : readTlv 5#u8 (b :: l') with _ | ⟨_ | ⟨x, c⟩, t''⟩ <;> rw [hn] at hr <;> simp at hr
    subst hr
    exact ⟨(readTlv_sound hn).1, trivial⟩
  · rcases hr : readInt (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact readInt_sound hr
  · rcases hr : readTlv 4#u8 (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(readTlv_sound hr).1, trivial⟩
  · rcases hr : readBits 3#u8 (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨readBits_sound hr, trivial⟩
  · rcases hr : readOid (b :: l') with _ | ⟨c, t'⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨readOid_sound hr, trivial⟩

theorem readOptAny_sound {l t : List U8} {p : Option AnyV} (h : readOptAny l = some (p, t)) :
    l = encOpt encAny p ++ t ∧ ∀ v, p = some v → v.Der := by
  unfold readOptAny at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encOpt]
  · rcases hr : readAny (b :: l') with _ | ⟨v, t'⟩ <;> simp only [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hd⟩ := readAny_sound hr
    exact ⟨he, by simpa using hd⟩

theorem readAlgId_sound {l t : List U8} {o : high.asn1.ObjectId} {p : Option AnyV}
    (h : readAlgId l = some ((o, p), t)) :
    l = encAlgId o p ++ t ∧ ∀ v, p = some v → v.Der := by
  unfold readAlgId at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases ho : readOid body with _ | ⟨o', r⟩ <;> rw [ho] at h <;> simp only at h
  · simp at h
  rcases hp : readOptAny r with _ | ⟨p', _ | ⟨x, xs⟩⟩ <;> rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨hpe, hpd⟩ := readOptAny_sound hp
  refine ⟨?_, hpd⟩
  rw [(readTlv_sound hr).1, readOid_sound ho, hpe, encAlgId]
  simp

theorem readCtx_sound {α : Type} {tag : U8} {inner : List U8 → Option (α × List U8)}
    {e : α → List U8} (hi : ∀ l v t, inner l = some (v, t) → l = e v ++ t)
    {l t : List U8} {v : Option α} (h : readCtx tag inner l = some (v, t)) :
    l = encOpt e v ++ t := by
  unfold readCtx at h
  rcases l with _ | ⟨b, l'⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp only at h
    split_ifs at h
    · rcases hr : inner (b :: l') with _ | ⟨x, t'⟩ <;> rw [hr] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi _ _ _ hr
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem readExplicit_sound {α : Type} {tag : U8} {inner : List U8 → Option (α × List U8)}
    {e : α → List U8} (hi : ∀ l v t, inner l = some (v, t) → l = e v ++ t)
    {l t : List U8} {v : α} (h : readExplicit tag inner l = some (v, t)) :
    l = derTlv tag (e v) ++ t := by
  unfold readExplicit at h
  rcases hr : readTlv tag l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hb : inner body with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hb] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  rw [(readTlv_sound hr).1, hi _ _ _ hb, List.append_nil]

theorem readEnum_sound {vals : List Nat} {l t : List U8} {n : Nat}
    (h : readEnum vals l = some (n, t)) : l = encEnum n ++ t ∧ n ∈ vals := by
  unfold readEnum at h
  rcases hr : readInt l with _ | ⟨_ | ⟨b, _ | ⟨b', bs⟩⟩, t'⟩ <;> rw [hr] at h <;> simp at h
  obtain ⟨hm, rfl, rfl⟩ := h
  exact ⟨by rw [(readInt_sound hr).1, encEnum, byte_of_val], hm⟩

theorem whole_sound {α : Type} {R : List U8 → Option (α × List U8)} {e : α → List U8}
    (hR : ∀ l v t, R l = some (v, t) → l = e v ++ t) {l : List U8} {v : α}
    (h : whole R l = some v) : l = e v := by
  unfold whole at h
  rcases hr : R l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using hR _ _ _ hr

theorem readEcPkT_sound {l t : List U8} {k : EcPkV} (h : readEcPkT l = some (k, t)) :
    l = encEcPk k ++ t := by
  unfold readEcPkT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hv : readEnum [1] body with _ | ⟨n, r1⟩ <;> rw [hv] at h <;> simp only at h
  · simp at h
  rcases hk : readTlv 4#u8 r1 with _ | ⟨key, r2⟩ <;> rw [hk] at h <;> simp only at h
  · simp at h
  rcases hc : readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid) r2 with _ | ⟨c, r3⟩ <;>
    rw [hc] at h <;> simp only at h
  · simp at h
  rcases hp : readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8)) r3 with
    _ | ⟨pb, _ | ⟨y, ys⟩⟩ <;> rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hve, hvn⟩ := readEnum_sound hv
  simp only [List.mem_singleton] at hvn
  subst hvn
  have hce := readCtx_sound (e := fun o => derTlv 0xa0#u8 (encOid o))
    (fun l v t h => readExplicit_sound (fun l v t h => readOid_sound h) h) hc
  have hpe := readCtx_sound (e := fun c => derTlv 0xa1#u8 (encBits 3#u8 c))
    (fun l v t h => readExplicit_sound (fun l v t h => readBits_sound h) h) hp
  rw [(readTlv_sound hr).1, hve, (readTlv_sound hk).1, hce, hpe, encEcPk]
  simp

theorem readOakT_sound {l t : List U8} {k : OakV} (h : readOakT l = some (k, t)) :
    l = encOak k ++ t ∧ ∀ v, k.params = some v → v.Der := by
  unfold readOakT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases hv : readEnum [0, 1] body with _ | ⟨n, r1⟩ <;> rw [hv] at h <;> simp only at h
  · simp at h
  rcases ha : readAlgId r1 with _ | ⟨⟨a, p⟩, r2⟩ <;> rw [ha] at h <;> simp only at h
  · simp at h
  rcases hk : readTlv 4#u8 r2 with _ | ⟨key, r3⟩ <;> rw [hk] at h <;> simp only at h
  · simp at h
  rcases hat : readCtx 0xa0#u8 (readTlv 0xa0#u8) r3 with _ | ⟨ats, r4⟩ <;>
    rw [hat] at h <;> simp only at h
  · simp at h
  rcases hp : readCtx 0x81#u8 (readBits 0x81#u8) r4 with _ | ⟨pb, _ | ⟨y, ys⟩⟩ <;>
    rw [hp] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hae, had⟩ := readAlgId_sound ha
  have hate := readCtx_sound (e := derTlv 0xa0#u8) (fun l v t h => (readTlv_sound h).1) hat
  have hpe := readCtx_sound (e := encBits 0x81#u8) (fun l v t h => readBits_sound h) hp
  refine ⟨?_, had⟩
  rw [(readTlv_sound hr).1, (readEnum_sound hv).1, hae, (readTlv_sound hk).1, hate, hpe, encOak]
  simp

theorem readSpkiT_sound {l t : List U8} {v : (high.asn1.ObjectId × Option AnyV) × List U8}
    (h : readSpkiT l = some (v, t)) :
    l = encSpki v ++ t ∧ ∀ a, v.1.2 = some a → a.Der := by
  unfold readSpkiT at h
  rcases hr : readTlv 48#u8 l with _ | ⟨body, t'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  rcases ha : readAlgId body with _ | ⟨⟨a, p⟩, r⟩ <;> rw [ha] at h <;> simp only at h
  · simp at h
  rcases hk : readBits 3#u8 r with _ | ⟨k, _ | ⟨y, ys⟩⟩ <;> rw [hk] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hae, had⟩ := readAlgId_sound ha
  refine ⟨?_, had⟩
  rw [(readTlv_sound hr).1, hae, readBits_sound hk, encSpki]
  simp

/-- An `ECPrivateKey` rind reads is the DER encoding of what it read. -/
theorem readEcPk_der {l : List U8} {k : EcPkV} (h : readEcPk l = some k) : l = encEcPk k :=
  whole_sound (fun _ _ _ h => readEcPkT_sound h) h

/-- A PKCS#8 document rind reads is the DER encoding of what it read. -/
theorem readOak_der {l : List U8} {k : OakV} (h : readOak l = some k) :
    l = encOak k ∧ ∀ v, k.params = some v → v.Der := by
  unfold readOak whole at h
  rcases hr : readOakT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using readOakT_sound hr

/-- A `SubjectPublicKeyInfo` rind reads is the DER encoding of what it read. -/
theorem readSpki_der {l : List U8} {v : (high.asn1.ObjectId × Option AnyV) × List U8}
    (h : readSpki l = some v) : l = encSpki v ∧ ∀ a, v.1.2 = some a → a.Der := by
  unfold readSpki whole at h
  rcases hr : readSpkiT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [hr] at h <;> simp at h
  subst h
  simpa using readSpkiT_sound hr

/-- An RSA public key `pkcs1_components` reads is the DER encoding of its
modulus and exponent, as nonnegative INTEGERs. -/
theorem pkcs1Components_der {l n e : List U8} (h : pkcs1Components l = some (n, e)) :
    l = encRsaPub (beNat n) (beNat e) := by
  unfold pkcs1Components at h
  rcases hr : readSig l with _ | ⟨n', e'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  obtain ⟨hn, he⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold readSig at hr
  rcases ht : readTlv 48#u8 l with _ | ⟨body, _ | ⟨y, ys⟩⟩ <;> rw [ht] at hr <;> simp only at hr
  all_goals try simp at hr
  rcases h1 : readInt body with _ | ⟨r, t1⟩ <;> rw [h1] at hr <;> simp only at hr
  · simp at hr
  rcases h2 : readInt t1 with _ | ⟨s, _ | ⟨z, zs⟩⟩ <;> rw [h2] at hr <;> simp at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hb1, hm1⟩ := readInt_sound h1
  obtain ⟨hb2, hm2⟩ := readInt_sound h2
  rw [(readTlv_sound ht).1, hb1, hb2, encRsaPub, ← derUInt_of_minimal hm1 hn,
    ← derUInt_of_minimal hm2 he]
  simp

/-- An `RSAPrivateKey` `private_components` reads is the DER encoding of a
two-prime key of the integers it returns, all nonnegative. -/
theorem privateComponents_der {l : List U8} {k : RsaPrivV} (h : privateComponents l = some k) :
    l = encRsaPriv k := by
  unfold privateComponents at h
  rcases hr : readRsaPriv l with _ | ⟨v, k'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨rfl, hn, he, hd, hp, hq, hdp, hdq, hqi⟩ := hc
  unfold readRsaPriv whole at hr
  rcases ht : readRsaPrivT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [ht] at hr <;> simp at hr
  subst hr
  unfold readRsaPrivT at ht
  rcases hb : readTlv 48#u8 l with _ | ⟨body, t⟩ <;> rw [hb] at ht <;> simp only at ht
  · simp at ht
  rcases hv : readEnum [0, 1] body with _ | ⟨v, r0⟩ <;> rw [hv] at ht <;> simp only at ht
  · simp at ht
  rcases h1 : readInt r0 with _ | ⟨n, r1⟩ <;> rw [h1] at ht <;> simp only at ht
  · simp at ht
  rcases h2 : readInt r1 with _ | ⟨e, r2⟩ <;> rw [h2] at ht <;> simp only at ht
  · simp at ht
  rcases h3 : readInt r2 with _ | ⟨d, r3⟩ <;> rw [h3] at ht <;> simp only at ht
  · simp at ht
  rcases h4 : readInt r3 with _ | ⟨p, r4⟩ <;> rw [h4] at ht <;> simp only at ht
  · simp at ht
  rcases h5 : readInt r4 with _ | ⟨q, r5⟩ <;> rw [h5] at ht <;> simp only at ht
  · simp at ht
  rcases h6 : readInt r5 with _ | ⟨dp, r6⟩ <;> rw [h6] at ht <;> simp only at ht
  · simp at ht
  rcases h7 : readInt r6 with _ | ⟨dq, r7⟩ <;> rw [h7] at ht <;> simp only at ht
  · simp at ht
  rcases h8 : readInt r7 with _ | ⟨qi, _ | ⟨z, zs⟩⟩ <;> rw [h8] at ht <;> simp at ht
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ht
  obtain ⟨hve, -⟩ := readEnum_sound hv
  obtain ⟨hb1, hm1⟩ := readInt_sound h1
  obtain ⟨hb2, hm2⟩ := readInt_sound h2
  obtain ⟨hb3, hm3⟩ := readInt_sound h3
  obtain ⟨hb4, hm4⟩ := readInt_sound h4
  obtain ⟨hb5, hm5⟩ := readInt_sound h5
  obtain ⟨hb6, hm6⟩ := readInt_sound h6
  obtain ⟨hb7, hm7⟩ := readInt_sound h7
  obtain ⟨hb8, hm8⟩ := readInt_sound h8
  simp only at hn he hd hp hq hdp hdq hqi
  rw [(readTlv_sound hb).1, hve, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, encRsaPriv]
  simp only
  rw [← derUInt_of_minimal hm1 hn, ← derUInt_of_minimal hm2 he, ← derUInt_of_minimal hm3 hd,
    ← derUInt_of_minimal hm4 hp, ← derUInt_of_minimal hm5 hq, ← derUInt_of_minimal hm6 hdp,
    ← derUInt_of_minimal hm7 hdq, ← derUInt_of_minimal hm8 hqi]
  simp

/-- What `pkcs8_private_components` accepts is DER but for its `attributes`,
whose contents are opaque octets: a `OneAsymmetricKey` of `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with NULL parameters and no public key,
whose private key is the DER `RSAPrivateKey` of the integers it returns. -/
theorem pkcs8PrivateComponents_der {l : List U8} {k : RsaPrivV}
    (h : pkcs8PrivateComponents l = some k) :
    ∃ o, l = encOak o ∧ o.alg ∈ [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] ∧
      o.params = some .null ∧ o.pub = none ∧ o.key = encRsaPriv k := by
  unfold pkcs8PrivateComponents at h
  rcases hp : decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with _ | o <;>
    rw [hp] at h <;> simp only at h
  · simp at h
  split_ifs at h with hpub
  unfold decodePkcs8 at hp
  rcases ho : readOak l with _ | o' <;> rw [ho] at hp <;> simp only at hp
  · simp at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨o', (readOak_der ho).1, hc.2.1, hc.2.2, hpub, privateComponents_der h⟩

/-- What `sec1::decode` accepts is DER: an `ECPrivateKey` on `curve`, or
naming none, holding the private key `sk` and public key `pk` it returns. -/
theorem decodeSec1_der {curve : high.asn1.ObjectId} {l sk : List U8} {pk : Option (List U8)}
    (h : decodeSec1 curve l = some (sk, pk)) :
    ∃ e, l = encEcPk e ∧ (e.curve = none ∨ e.curve = some curve) ∧ e.key = sk ∧ e.pub = pk := by
  unfold decodeSec1 at h
  rcases he : readEcPk l with _ | e <;> rw [he] at h <;> simp only at h
  · simp at h
  split_ifs at h with hcurve
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨e, readEcPk_der he, hcurve, rfl, rfl⟩

/-- What `sec1::decode_pkcs8` accepts is DER: a `OneAsymmetricKey` of
`id-ecPublicKey` with parameters `curve` and no public key, whose private key
is an `ECPrivateKey` on `curve`, or naming none, holding the private key `sk`
and public key `pk` it returns. -/
theorem decodeSec1Pkcs8_der {curve : high.asn1.ObjectId} {l sk : List U8} {pk : Option (List U8)}
    (h : decodeSec1Pkcs8 curve l = some (sk, pk)) :
    ∃ k e, l = encOak k ∧ k.alg = ecPublicKeyOid ∧ k.params = some (.oid curve) ∧ k.pub = none ∧
      k.key = encEcPk e ∧ (e.curve = none ∨ e.curve = some curve) ∧ e.key = sk ∧ e.pub = pk := by
  unfold decodeSec1Pkcs8 at h
  rcases hp : decodePkcs8 [ecPublicKeyOid] (some (.oid curve)) l with _ | k <;> rw [hp] at h <;>
    simp only at h
  · simp at h
  split_ifs at h with hpub
  unfold decodePkcs8 at hp
  rcases ho : readOak l with _ | k' <;> rw [ho] at hp <;> simp only at hp
  · simp at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  obtain ⟨e, he, hcurve, rfl, rfl⟩ := decodeSec1_der h
  exact ⟨k', e, (readOak_der ho).1, by simpa using hc.2.1, hc.2.2, hpub, he, hcurve, rfl, rfl⟩

/-! ## RFC 9881 private keys -/

/-- The three alternatives of RFC 9881's ML-DSA-PrivateKey. -/
inductive MlDsaV where
  | seed (ξ : List U8)
  | expanded (sk : List U8)
  | both (ξ sk : List U8)

/-- The two OCTET STRINGs must exhaust the SEQUENCE. -/
def readBoth (l : List U8) : Option (MlDsaV × List U8) :=
  match readTlv 48#u8 l with
  | some (body, t) =>
    match readTlv 4#u8 body with
    | some (ξ, rest) =>
      match readTlv 4#u8 rest with
      | some (sk, []) => some (.both ξ sk, t)
      | _ => none
    | _ => none
  | _ => none

/-- The seed alone has the primitive context-specific tag [0]. -/
def readMlDsa (l : List U8) : Option (MlDsaV × List U8) :=
  match l with
  | [] => none
  | b :: _ =>
    if b = 128#u8 then
      match readTlv 128#u8 l with | some (ξ, t) => some (.seed ξ, t) | none => none
    else if b = 4#u8 then
      match readTlv 4#u8 l with | some (sk, t) => some (.expanded sk, t) | none => none
    else if b = 48#u8 then readBoth l else none

/-- RFC 9881 in OneAsymmetricKey with absent parameters. -/
def decodeMlDsa (oid : high.asn1.ObjectId) (l : List U8) : Option (MlDsaV × Option (List U8)) :=
  match decodePkcs8 [oid] none l with
  | some k => (whole readMlDsa k.key).map (·, k.pub)
  | none => none

/-- The CHOICE's contents without the parser's octet string wrappers. -/
def mlDsaV : high.asn1.pkix.MlDsaPrivateKey → MlDsaV
  | .Seed ξ => .seed ξ.octets.val
  | .ExpandedKey sk => .expanded sk.octets.val
  | .Both k => .both k.seed.octets.val k.expandedKey.octets.val

theorem both_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.MlDsaSeedAndKey.Insts.RindHighAsn1Type p
      ⦃ x => Reads readBoth (fun k => .both k.seed.octets.val k.expandedKey.octets.val) p.input.val x ⦄ := by
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.MlDsaSeedAndKey.Insts.RindHighAsn1Type.TAG,
    high.asn1.Tag.SEQUENCE, bind_ok]
  simp only [high.asn1.pkix.MlDsaSeedAndKey.Insts.RindHighAsn1Type.parse_with_tag, high.asn1.Parser.descend]
  step with take_spec p 48#u8 as ⟨x1, h1⟩
  obtain ⟨r, p1⟩ := x1
  rcases r with ⟨tg, body⟩ | e
  · simp only at h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.asn1.Parser.new]
    step with octets_default_spec { input := body } as ⟨r2, p2, h2⟩
    rcases r2 with ξ | e
    · step with octets_default_spec p2 as ⟨r3, p3, h3⟩
      rcases r3 with sk | e
      · rcases hp3 : p3.input.val with _ | ⟨y, ys⟩ <;>
          simp_all [high.asn1.Parser.check_end, high.asn1.Parser.left, Reads, readBoth]
      · simp_all [Reads, readBoth]
    · simp_all [Reads, readBoth]
  · simp_all [Reads, readBoth]

theorem ml_dsa_parse_spec (p : high.asn1.Parser) :
    high.asn1.Type.parse.default high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type p
      ⦃ x => Reads readMlDsa mlDsaV p.input.val x ⦄ := by
  have htag : high.asn1.pkix.MlDsaPrivateKey.SEED = ok 128#u8 := by
    simp +decide [high.asn1.pkix.MlDsaPrivateKey.SEED, high.asn1.Tag.context,
      high.asn1.Tag.CONTEXT_SPECIFIC, lift]
  simp only [high.asn1.Type.parse.default, high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type.TAG, bind_ok]
  simp only [high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type.parse_with_tag, htag,
    high.asn1.Parser.peek_tag, core.slice.Slice.first, bind_ok]
  rcases hp : p.input.val with _ | ⟨b, l⟩
  · simp [Reads, readMlDsa]
  · simp [List.head?]
    split
    · step with octets_spec p 128#u8 as ⟨r, q, hr⟩
      rcases r <;> simp only [Reads] at hr ⊢ <;> simp_all +decide [readMlDsa, mlDsaV]
    · split
      · step with octets_default_spec p as ⟨r, q, hr⟩
        rcases r <;> simp only [Reads] at hr ⊢ <;> simp_all +decide [readMlDsa, mlDsaV]
      · step with both_spec p as ⟨r, q, hr⟩
        rcases r <;> simp only [Reads] at hr ⊢ <;> simp_all +decide [readMlDsa, mlDsaV]
      · have e4 : b ≠ 4#u8 := by rintro rfl; simp_all +decide
        have e48 : b ≠ 48#u8 := by rintro rfl; simp_all +decide
        simp_all [Reads, readMlDsa]

theorem ml_dsa_decode_pkcs8_spec (der : Slice U8) (oid : high.asn1.ObjectId) :
    high.signature.ml_dsa.decode_pkcs8 der oid ⦃ r => match r with
      | .Ok (k, pub) => decodeMlDsa oid der.val = some (mlDsaV k, pub.map (·.val))
      | .Err _ => decodeMlDsa oid der.val = none ⦄ := by
  unfold high.signature.ml_dsa.decode_pkcs8
  step as ⟨s, hs⟩
  step with pkcs8_decode_spec der s none as ⟨r, hr⟩
  have h : s.val = [oid] := by rw [hs]; rfl
  rw [h] at hr
  rcases r with k | e
  · obtain ⟨kv, ka, kk, ⟨attrs, u⟩, ⟨pub, u'⟩⟩ := k
    cases u
    cases u'
    cases pub <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.pkcs8.Key.into_parts,
        high.asn1.BitString.as_octets, high.asn1.OctetString.as_octets, uncurry_apply_pair]
    all_goals
      step with decode_key_reads high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type readMlDsa mlDsaV
        kk.octets rfl (ml_dsa_parse_spec _) as ⟨r2, hr2⟩
      rcases r2 <;> simp_all [decodeMlDsa, oakV]
  · simp_all [decodeMlDsa]

/-- Inner DER bytes, independent of the outer PKCS#8 version and attributes. -/
def encMlDsa : MlDsaV → List U8
  | .seed ξ => derTlv 128#u8 ξ
  | .expanded sk => derTlv 4#u8 sk
  | .both ξ sk => derTlv 48#u8 (derTlv 4#u8 ξ ++ derTlv 4#u8 sk)

theorem readMlDsa_sound {l t : List U8} {v : MlDsaV} (h : readMlDsa l = some (v, t)) :
    l = encMlDsa v ++ t := by
  rcases l with _ | ⟨b, l⟩
  · simp [readMlDsa] at h
  simp only [readMlDsa] at h
  split_ifs at h
  · rcases hr : readTlv 128#u8 (b :: l) with _ | ⟨ξ, r⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (readTlv_sound hr).1
  · rcases hr : readTlv 4#u8 (b :: l) with _ | ⟨sk, r⟩ <;> rw [hr] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (readTlv_sound hr).1
  · unfold readBoth at h
    rcases he : readTlv 48#u8 (b :: l) with _ | ⟨body, r⟩ <;> rw [he] at h <;> simp only at h
    · simp at h
    rcases hs : readTlv 4#u8 body with _ | ⟨ξ, rest⟩ <;> rw [hs] at h <;> simp only at h
    · simp at h
    rcases hk : readTlv 4#u8 rest with _ | ⟨sk, _ | ⟨y, ys⟩⟩ <;> rw [hk] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(readTlv_sound he).1, (readTlv_sound hs).1, (readTlv_sound hk).1, List.append_nil, encMlDsa]

/-- Successful decoding accounts for every byte of both DER layers. -/
theorem decodeMlDsa_der {oid : high.asn1.ObjectId} {l : List U8} {v : MlDsaV} {pub : Option (List U8)}
    (h : decodeMlDsa oid l = some (v, pub)) :
    ∃ k, l = encOak k ∧ k.alg = oid ∧ k.params = none ∧ (k.version = 0 → k.pub = none) ∧
      k.key = encMlDsa v ∧ k.pub = pub := by
  unfold decodeMlDsa decodePkcs8 at h
  rcases ho : readOak l with _ | k <;> rw [ho] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, hv, rfl, rfl⟩ := h
  exact ⟨k, (readOak_der ho).1, by simpa using hc.2.1, hc.2.2, hc.1,
    whole_sound (fun _ _ _ h => readMlDsa_sound h) hv, rfl⟩

/-! ## RFC 9881 public keys -/

theorem ml_dsa_decode_spki_spec (der : Slice U8) (oid : high.asn1.ObjectId) :
    high.signature.ml_dsa.decode_spki der oid ⦃ r => match r with
      | .Ok s => decodeSpki [oid] none der.val = some s.val
      | .Err _ => decodeSpki [oid] none der.val = none ⦄ := by
  unfold high.signature.ml_dsa.decode_spki
  step as ⟨s, hs⟩
  have h : s.val = [oid] := by rw [hs]; rfl
  step with spki_decode_spec der s none as ⟨r, hr⟩
  rw [h] at hr
  rcases r <;> simpa using hr

/-- What `decodeSpki` accepts for one algorithm with absent parameters is
exactly that `SubjectPublicKeyInfo`'s DER around the key it returns. -/
theorem decodeSpki_der {oid : high.asn1.ObjectId} {l k : List U8}
    (h : decodeSpki [oid] none l = some k) : l = encSpki ((oid, none), k) := by
  unfold decodeSpki at h
  rcases hr : readSpki l with _ | ⟨⟨a, p⟩, k'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [List.mem_singleton] at hc
  obtain ⟨rfl, rfl⟩ := hc
  cases h
  exact (readSpki_der hr).1

end rind.der
