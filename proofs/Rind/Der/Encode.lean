module
public import Rind.Der.Keys
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Encoding SPKI, RFC 8410's PKCS#8, and RSA and NIST curve private keys

`spki::encode` and `pkcs8::encode_curve` write exactly the DER encoding
(`encSpki`, `encOak`) of the container they are given when the output holds
it, and refuse with `WrongLength` when it does not, never panicking
(`spki_encode_spec`, `encode_curve_spec`). What each writes, `spki::decode`
and `pkcs8::decode_curve` read back (`decodeSpki_iff`, `decodeCurve_encCurve`).

`rsa::write_private` and `sec1::write` do the same of an `RSAPrivateKey` and an
`ECPrivateKey` (`encRsaPriv`, `encEcPk`), refusing with an error
(`rsa_write_private_spec`, `sec1_write_spec`), and `rsa::private_components`
and `sec1::decode` read them back (`privateComponents_encRsaPriv`,
`decodeSec1_encEcPk`).

Each `write_*` appends its bytes at a position, or refuses if they do not fit
(`Writes`), and `writes_then` composes them. Lengths stay below 65536, which
every reader requires.
-/

namespace rind.der

/-- Writing `bytes` at `pos` of `out` gave the position after them, with
what was before `pos` kept, if they fit, and otherwise an error. -/
def Writes (out : Slice U8) (pos : Usize) (bytes : List U8)
    (r : core.result.Result Usize high.asn1.Error) (o : Slice U8) : Prop :=
  o.length = out.length ∧
    if pos.val + bytes.length ≤ out.length then
      ∃ next, r = .Ok next ∧ next.val = pos.val + bytes.length ∧
        o.val.take next.val = out.val.take pos.val ++ bytes
    else ∃ e, r = .Err e

/-- `let pos = first?; rest`, writing `A` then `B`. -/
theorem writes_then {out : Slice U8} {pos : Usize} {A B : List U8}
    {m : Result (core.result.Result Usize high.asn1.Error × Slice U8)}
    {k : Usize → Slice U8 → Result (core.result.Result Usize high.asn1.Error × Slice U8)}
    (hm : m ⦃ r o => Writes out pos A r o ⦄)
    (hk : ∀ next o, next.val ≤ o.length → k next o ⦃ r o' => Writes o next B r o' ⦄) :
    (do
      let (r, o) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => k val o
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame high.asn1.Error) residual
        ok (r1, o)) ⦃ r o => Writes out pos (A ++ B) r o ⦄ := by
  step with hm as ⟨r, o, hw⟩
  obtain ⟨hl, h⟩ := hw
  split_ifs at h with hfit
  · obtain ⟨next, rfl, hn, ho⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (hk next o (by omega))
    rintro ⟨r, o'⟩ ⟨hl', h'⟩
    refine ⟨hl'.trans hl, ?_⟩
    rw [hl, hn] at h'
    simp only [List.length_append, ← Nat.add_assoc]
    split_ifs at h' ⊢ with hf
    · obtain ⟨last, rfl, hn', ho'⟩ := h'
      exact ⟨last, rfl, hn', by rw [ho', ← hn, ho, List.append_assoc]⟩
    · exact h'
  · obtain ⟨e, rfl⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    have : out.val.length < pos.val + (A.length + B.length) := by
      have : out.val.length = out.length := rfl
      omega
    simp [Writes, hl, this]

/-- Nothing at all was written. -/
theorem writes_nil (pos : Usize) (out : Slice U8) (h : pos.val ≤ out.length) :
    Writes out pos [] (.Ok pos) out :=
  ⟨rfl, by simp [h]⟩

theorem append_spec (out : Slice U8) (pos : Usize) (bytes : Slice U8) :
    high.asn1.append out pos bytes ⦃ r o => Writes out pos bytes.val r o ⦄ := by
  have hb : bytes.val.length = bytes.length := rfl
  unfold high.asn1.append
  by_cases h1 : pos > out.len
  · have : ¬ pos.val + bytes.val.length ≤ out.length := by scalar_tac
    simp [h1, Writes, this]
  rw [ite_eq_right h1]
  step as ⟨rem, hrem⟩
  by_cases h2 : bytes.len > rem
  · have : ¬ pos.val + bytes.val.length ≤ out.length := by scalar_tac
    rw [ite_eq_left h2]
    simp [Writes, this]
  rw [ite_eq_right h2]
  have hfit : pos.val + bytes.val.length ≤ out.length := by scalar_tac
  step as ⟨last, hlast⟩
  step as ⟨s, back, hsl, _, hb⟩
  step as ⟨s', hs'⟩
  · scalar_tac
  refine ⟨by simp [hb, hs'], ?_⟩
  rw [ite_eq_left hfit]
  refine ⟨last, rfl, hlast, ?_⟩
  rw [hb, hs', Slice.setSlice!_val, List.setSlice!]
  have hl : (out.val.take pos.val ++ bytes.val).length = last.val := by
    simp only [List.length_append, List.length_take, hlast, Slice.len_val, Slice.length] at *
    omega
  rw [min_eq_left (show bytes.val.length ≤ out.val.length - pos.val by unfold Slice.length at hfit; omega),
    List.take_length, ← hl, List.take_left]

theorem begin_spec (out : Slice U8) (pos : Usize) (tag : U8) (n : Usize) (hn : n.val < 65536) :
    high.asn1.begin out pos tag n ⦃ r o => Writes out pos (tag :: derLen n.val) r o ⦄ := by
  have cast (x : Usize) : UScalar.cast .U8 x = byte x.val := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, byte_val]; rfl
  unfold high.asn1.begin
  simp only [derLen]
  split
  · have h : n.val < 128 := by scalar_tac
    simp only [h, ite_true, lift, bind_ok, cast]
    exact append_spec _ _ _
  · have h : ¬ n.val < 128 := by scalar_tac
    simp only [h, ite_false]
    split
    · have h' : n.val < 256 := by scalar_tac
      simp only [h', ite_true, lift, bind_ok, cast]
      exact append_spec _ _ _
    · have h' : ¬ n.val < 256 := by scalar_tac
      simp only [h', ite_false, show n < 65536#usize by scalar_tac, ite_true]
      step as ⟨hi, hhi⟩
      · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      have hv : hi.val = n.val / 256 := by rw [hhi, Nat.shiftRight_eq_div_pow]
      simp only [lift, bind_ok, cast, hv]
      exact append_spec _ _ _

theorem write_seq_spec (out : Slice U8) (pos n : Usize) (hn : n.val < 65536) :
    high.asn1.der.write_seq out pos n ⦃ r o => Writes out pos (48#u8 :: derLen n.val) r o ⦄ := by
  simp only [high.asn1.der.write_seq, high.asn1.Tag.SEQUENCE]
  exact begin_spec out pos 48#u8 n hn

theorem write_tlv_spec (out : Slice U8) (pos : Usize) (tag : U8) (c : Slice U8)
    (hc : c.val.length < 65536) :
    high.asn1.der.write_tlv out pos tag c ⦃ r o => Writes out pos (derTlv tag c.val) r o ⦄ := by
  have h := begin_spec out pos tag c.len (by simpa using hc)
  rw [Slice.len_val] at h
  exact writes_then h fun next o hfit => append_spec o next c

theorem write_octet_string_spec (out : Slice U8) (pos : Usize) (c : Slice U8)
    (hc : c.val.length < 65536) :
    high.asn1.der.write_octet_string out pos c ⦃ r o => Writes out pos (derTlv 4#u8 c.val) r o ⦄ := by
  simp only [high.asn1.der.write_octet_string, high.asn1.Tag.OCTET_STRING]
  exact write_tlv_spec out pos 4#u8 c hc

theorem sat_add (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.val] at h
  rw [UScalar.max_USize_eq, min_eq_right h, Nat.mod_eq_of_lt]
  simp only [Usize.max, Usize.numBits] at h
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

theorem write_zero_led_spec (out : Slice U8) (pos : Usize) (tag : U8) (c : Slice U8)
    (hc : c.val.length + 1 < 65536) :
    high.asn1.der.write_zero_led out pos tag c
      ⦃ r o => Writes out pos (encBits tag c.val) r o ⦄ := by
  have hs : (core.num.Usize.saturating_add c.len 1#usize).val = c.val.length + 1 := by
    rw [sat_add] <;> simp; scalar_tac
  have h := begin_spec out pos tag (core.num.Usize.saturating_add c.len 1#usize) (by rw [hs]; exact hc)
  rw [hs] at h
  have e : encBits tag c.val = (tag :: derLen (c.val.length + 1)) ++ ([0#u8] ++ c.val) := by
    simp [encBits, derTlv]
  rw [e, show ([0#u8] : List U8) = (Array.to_slice (Array.make 1#usize [0#u8])).val from rfl]
  unfold high.asn1.der.write_zero_led
  simp only [lift, bind_ok]
  exact writes_then h fun next o hfit =>
    writes_then (append_spec o next (Array.to_slice (Array.make 1#usize [0#u8])))
      fun next o hfit => append_spec o next c

theorem write_bit_string_spec (out : Slice U8) (pos : Usize) (tag : U8) (c : Slice U8)
    (hc : c.val.length + 1 < 65536) :
    high.asn1.der.write_bit_string out pos tag c
      ⦃ r o => Writes out pos (encBits tag c.val) r o ⦄ :=
  write_zero_led_spec out pos tag c hc

/-! ## Lengths -/

theorem derTlv_length (tag : U8) (c : List U8) : (derTlv tag c).length =
    c.length + if c.length < 128 then 2 else if c.length < 256 then 3 else 4 := by
  unfold derTlv derLen
  split_ifs <;> simp

theorem encoded_length_spec (n : Usize) (tag : U8) (c : List U8) (hc : c.length = n.val)
    (hn : n.val < 65536) :
    high.asn1.encoded_length_for n ⦃ len => len.val = (derTlv tag c).length ⦄ := by
  rw [derTlv_length, hc]
  unfold high.asn1.encoded_length_for
  rw [ite_eq_left (show 0#usize ≤ n by scalar_tac)]
  split
  · simp only [WP.spec_ok, sat_add n 2#usize (by scalar_tac), ite_eq_left (show n.val < 128 by scalar_tac)]
    rfl
  rw [ite_eq_left (show 128#usize ≤ n by scalar_tac)]
  split
  · simp only [WP.spec_ok, sat_add n 3#usize (by scalar_tac), ite_eq_right (show ¬ n.val < 128 by scalar_tac),
      ite_eq_left (show n.val < 256 by scalar_tac)]
    rfl
  rw [ite_eq_left (show 256#usize ≤ n by scalar_tac), ite_eq_left (show n ≤ 65535#usize by scalar_tac)]
  simp only [WP.spec_ok, sat_add n 4#usize (by scalar_tac), ite_eq_right (show ¬ n.val < 128 by scalar_tac),
    ite_eq_right (show ¬ n.val < 256 by scalar_tac)]
  rfl

theorem bit_string_len_spec (n : Usize) (tag : U8) (c : List U8) (hc : c.length = n.val)
    (hn : n.val + 1 < 65536) :
    high.asn1.der.bit_string_len n ⦃ len => len.val = (encBits tag c).length ⦄ := by
  have hs : (core.num.Usize.saturating_add n 1#usize).val = n.val + 1 := by
    rw [sat_add]
    · simp
    · simp; scalar_tac
  simp only [high.asn1.der.bit_string_len, lift, bind_ok]
  exact encoded_length_spec _ tag (0#u8 :: c) (by simp [hs, hc]) (by rw [hs]; exact hn)

/-! ## Nonnegative INTEGERs

`write_uint_pair` writes an RSA public key: `encRsaPub`, of the two integers'
values. -/

/-- `der::strip_zeros`: the bytes without their leading zeros. -/
theorem strip_zeros_spec (value : Slice U8) :
    high.asn1.der.strip_zeros value ⦃ s => s.val = beMin (beNat value.val) ⦄ := by
  unfold high.asn1.der.strip_zeros
  have h : high.asn1.der.strip_zeros_loop value 0#usize ⦃ i => i.val ≤ value.length ∧
      value.val.drop i.val = beMin (beNat value.val) ⦄ := by
    unfold high.asn1.der.strip_zeros_loop
    apply loop.spec_decr_nat (fun i : Usize => value.length - i.val)
      (fun i => i.val ≤ value.length ∧ beNat (value.val.drop i.val) = beNat value.val)
    · rintro i ⟨hi, hv⟩
      unfold high.asn1.der.strip_zeros_loop.body
      dsimp only
      split
      · rename_i hlt
        have hlt : i.val < value.val.length := by scalar_tac
        have hd := List.drop_eq_getElem_cons hlt
        step as ⟨x, hx⟩
        have hx : x = value.val[i.val] := by simpa [getElem!_pos, hlt] using hx
        by_cases h0 : x = 0#u8
        · simp only [h0, ite_true]
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hj, ← hv, hd, ← hx, h0, beNat_cons_zero]
        · simp only [h0, ite_false, WP.spec_ok]
          refine ⟨hi, ?_⟩
          rw [← hv, beMin_beNat]
          intro b t hb
          rw [hd, List.cons.injEq, ← hx] at hb
          rw [← hb.1]
          exact fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      · rename_i hge
        have : value.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp only [WP.spec_ok]
        refine ⟨hi, ?_⟩
        rw [← hv, this]
        rfl
    · simp
  step with h as ⟨i, hi, hv⟩
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index, hi, ite_true, WP.spec_ok]
  simpa [Slice.drop] using hv

/-- Whether bytes start with one below 128. -/
def startsLow : List U8 → Bool
  | [] => false
  | b :: _ => b.val < 128

theorem starts_low_eq (value : Slice U8) :
    high.asn1.der.starts_low value = ok (startsLow value.val) := by
  unfold high.asn1.der.starts_low startsLow
  rcases h : value.val with _ | ⟨b, t⟩ <;> simp [core.slice.Slice.first, h, UScalar.lt_equiv]

/-- What `write_uint` puts under the tag is DER's contents for the value. -/
theorem derUInt_eq (n : Nat) : derUInt n =
    if startsLow (beMin n) then beMin n else 0#u8 :: beMin n := by
  unfold derUInt startsLow
  rcases beMin n with _ | ⟨b, t⟩
  · simp [byte_zero]
  · by_cases h : b.val < 128 <;> simp [h, byte_zero]

theorem beMin_length_beNat (l : List U8) : (beMin (beNat l)).length ≤ l.length :=
  (beMin_length_le _ _).mpr (beNat_lt l)

theorem write_uint_spec (out : Slice U8) (pos : Usize) (value : Slice U8)
    (hc : value.length + 1 < 65536) :
    high.asn1.der.write_uint out pos value
      ⦃ r o => Writes out pos (derTlv 2#u8 (derUInt (beNat value.val))) r o ⦄ := by
  have hl := beMin_length_beNat value.val
  unfold Slice.length at hc
  unfold high.asn1.der.write_uint
  step with strip_zeros_spec value as ⟨v, hv⟩
  rw [starts_low_eq, hv, derUInt_eq]
  simp only [bind_ok, high.asn1.Tag.INTEGER]
  split
  · rw [← hv]; exact write_tlv_spec out pos 2#u8 v (by rw [hv]; omega)
  · rw [← hv]; exact write_zero_led_spec out pos 2#u8 v (by rw [hv]; omega)

theorem uint_len_spec (value : Slice U8) (hc : value.length + 1 < 65536) :
    high.asn1.der.uint_len value
      ⦃ n => n.val = (derTlv 2#u8 (derUInt (beNat value.val))).length ⦄ := by
  have hl := beMin_length_beNat value.val
  unfold Slice.length at hc
  unfold high.asn1.der.uint_len
  step with strip_zeros_spec value as ⟨v, hv⟩
  have hvl : v.len.val = (beMin (beNat value.val)).length := by rw [← hv]; simp
  rw [starts_low_eq, hv, derUInt_eq]
  simp only [bind_ok]
  split
  · exact encoded_length_spec v.len 2#u8 _ hvl.symm (by omega)
  · exact bit_string_len_spec v.len 2#u8 _ hvl.symm (by omega)

theorem write_uint_pair_spec (out first second : Slice U8) (h1 : first.length ≤ 30000)
    (h2 : second.length ≤ 30000) :
    high.asn1.der.write_uint_pair out first second
      ⦃ r o => Writes out 0#usize (encRsaPub (beNat first.val) (beNat second.val)) r o ⦄ := by
  have bound : ∀ v : Slice U8, v.length ≤ 30000 →
      (derTlv 2#u8 (derUInt (beNat v.val))).length ≤ 30005 := by
    intro v hv
    have a := derUInt_length (beNat v.val)
    have b := beMin_length_beNat v.val
    unfold Slice.length at hv
    rw [derTlv_length]
    split_ifs <;> omega
  have b1 := bound first h1
  have b2 := bound second h2
  unfold high.asn1.der.write_uint_pair
  step with uint_len_spec first (by omega) as ⟨i, hi⟩
  step with uint_len_spec second (by omega) as ⟨j, hj⟩
  have hs : (core.num.Usize.saturating_add i j).val =
      (derTlv 2#u8 (derUInt (beNat first.val)) ++ derTlv 2#u8 (derUInt (beNat second.val))).length := by
    rw [sat_add _ _ (by scalar_tac), hi, hj, List.length_append]
  simp only [lift, bind_ok]
  have h0 := write_seq_spec out 0#usize (core.num.Usize.saturating_add i j)
    (by rw [hs, List.length_append]; omega)
  rw [hs] at h0
  rw [encRsaPub, derTlv, ← List.cons_append]
  exact writes_then h0 fun next o _ => writes_then (write_uint_spec o next first (by omega))
    fun next o _ => write_uint_spec o next second (by omega)

/-- An OID's octets are within its buffer. -/
def OidOk (o : high.asn1.ObjectId) : Prop := o.used.val ≤ 16

theorem oidBytes_length {o : high.asn1.ObjectId} (h : OidOk o) : (oidBytes o).length = o.used.val := by
  have : o.buf.val.length = 16 := by simp
  simp only [oidBytes, List.length_take, this]
  exact Nat.min_eq_left h

theorem oid_as_ref_spec (o : high.asn1.ObjectId) (h : OidOk o) :
    high.asn1.ObjectId.Insts.CoreConvertAsRefSliceU8.as_ref o ⦃ s => s.val = oidBytes o ⦄ := by
  unfold OidOk at h
  unfold high.asn1.ObjectId.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨s, hs⟩
  simp [hs, oidBytes, List.slice]

/-- Every OID an algorithm or its parameters name is within its buffer. -/
def algOk (a : high.asn1.der.Algorithm) : Prop :=
  OidOk a.oid ∧ ∀ o, a.parameters = some (.ObjectId o) → OidOk o

/-- An `AlgorithmIdentifier`'s contents. -/
def algBody (a : high.asn1.der.Algorithm) : List U8 :=
  encOid a.oid ++ encOpt encAny (a.parameters.map anyV)

theorem encAlgId_algBody (a : high.asn1.der.Algorithm) :
    encAlgId a.oid (a.parameters.map anyV) = derTlv 48#u8 (algBody a) := rfl

theorem contents_lt (tag : U8) (c : List U8) (h : (derTlv tag c).length < 65536) :
    c.length < 65536 := by
  rw [derTlv_length] at h; split_ifs at h <;> omega

theorem any_len_spec (a : high.asn1.Any) (ha : ∀ o, a = .ObjectId o → OidOk o)
    (hl : (encAny (anyV a)).length < 65536) :
    high.asn1.der.any_len a ⦃ a' n => a' = a ∧ n.val = (encAny (anyV a)).length ⦄ := by
  unfold high.asn1.der.any_len
  rcases a with _ | i | s | b | o
  · step with encoded_length_spec 0#usize 5#u8 [] rfl (by simp) as ⟨n, hn⟩
    exact hn
  · have := contents_lt _ _ hl
    step with encoded_length_spec i.len 2#u8 i.val (by simp)
      (by simpa using this) as ⟨n, hn⟩
    exact hn
  · have := contents_lt _ _ hl
    step with encoded_length_spec s.len 4#u8 s.val (by simp)
      (by simpa using this) as ⟨n, hn⟩
    exact hn
  · have := contents_lt _ _ hl
    step with bit_string_len_spec b.len 3#u8 b.val (by simp)
      (by simpa using this) as ⟨n, hn⟩
    exact hn
  · have := contents_lt _ _ hl
    have h := oidBytes_length (ha o rfl)
    step with encoded_length_spec o.used 6#u8 (oidBytes o) h (by omega) as ⟨n, hn⟩
    exact hn

theorem write_any_spec (out : Slice U8) (pos : Usize) (a : high.asn1.Any)
    (ha : ∀ o, a = .ObjectId o → OidOk o) (hl : (encAny (anyV a)).length < 65536) :
    high.asn1.der.write_any out pos a ⦃ r o => Writes out pos (encAny (anyV a)) r o ⦄ := by
  simp only [high.asn1.der.write_any, high.asn1.Tag.NULL, high.asn1.Tag.INTEGER,
    high.asn1.Tag.BIT_STRING, high.asn1.Tag.OBJECT_ID]
  have hc := hl
  rcases a with _ | i | s | b | o <;> replace hc := contents_lt _ _ hc
  · simp only [lift, bind_ok]
    exact write_tlv_spec out pos 5#u8 _ (by simp)
  · exact write_tlv_spec out pos 2#u8 _ hc
  · exact write_octet_string_spec out pos _ hc
  · exact write_bit_string_spec out pos 3#u8 _ (by simpa using hc)
  · dsimp only
    step with oid_as_ref_spec o (ha o rfl) as ⟨s, hs⟩
    simp only [anyV, encAny, encOid, ← hs]
    exact write_tlv_spec out pos 6#u8 s (by rw [hs]; exact hc)

theorem algorithm_body_len_spec (a : high.asn1.der.Algorithm) (ha : algOk a)
    (hl : (algBody a).length < 65536) :
    high.asn1.der.algorithm_body_len a ⦃ a' n => a' = a ∧ n.val = (algBody a).length ⦄ := by
  obtain ⟨oid, p⟩ := a
  have ho := oidBytes_length ha.1
  have ho16 : oid.used.val ≤ 16 := ha.1
  unfold high.asn1.der.algorithm_body_len
  step with encoded_length_spec oid.used 6#u8 (oidBytes oid) ho (by omega) as ⟨n, hn⟩
  rcases p with _ | p
  · simp [algBody, encOpt, encOid, hn]
  · simp only [algBody, Option.map_some, encOpt, List.length_append] at hl ⊢
    step with any_len_spec p (fun o h => ha.2 o (by simp [h])) (by omega) as ⟨p', m, hp, hm⟩
    subst hp
    simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair, true_and]
    rw [sat_add _ _ (by simp only [encOid] at hl; scalar_tac), hn, hm, encOid]

theorem write_algorithm_spec (out : Slice U8) (pos : Usize) (a : high.asn1.der.Algorithm) (n : Usize)
    (ha : algOk a) (hl : (algBody a).length < 65536) (hn : n.val = (algBody a).length) :
    high.asn1.der.write_algorithm out pos a n
      ⦃ r o => Writes out pos (encAlgId a.oid (a.parameters.map anyV)) r o ⦄ := by
  have h1 := write_seq_spec out pos n (by omega)
  rw [hn] at h1
  have ho := oidBytes_length ha.1
  have ho16 : a.oid.used.val ≤ 16 := ha.1
  simp only [encAlgId_algBody]
  refine writes_then h1 fun next o hfit => ?_
  step with oid_as_ref_spec a.oid ha.1 as ⟨s, hs⟩
  have h2 := write_tlv_spec o next 6#u8 s (by rw [hs]; omega)
  rw [hs] at h2
  simp only [high.asn1.Tag.OBJECT_ID]
  refine writes_then h2 fun next o hfit => ?_
  rcases hp : a.parameters with _ | p
  · simp only [WP.spec_ok, WP.uncurry'_pair, Option.map_none, encOpt]
    exact writes_nil next o hfit
  · refine write_any_spec o next p (fun o h => ha.2 o (by simp [hp, h])) ?_
    simp only [algBody, hp, Option.map_some, encOpt, List.length_append] at hl
    omega

/-! ## Documents -/

theorem spki_write_spec (a : high.asn1.der.Algorithm) (key out : Slice U8) (ha : algOk a)
    (hl : (encSpki (algV a, key.val)).length < 65536) :
    high.spki.write a key out
      ⦃ r o => Writes out 0#usize (encSpki (algV a, key.val)) r o ⦄ := by
  have h0 := contents_lt _ _ hl
  have h1 : (algBody a).length < 65536 ∧ (0#u8 :: key.val).length < 65536 := by
    simp only [List.length_append] at h0
    exact ⟨contents_lt 48#u8 _ (by change (encAlgId (algV a).1 (algV a).2).length < _; omega),
      contents_lt 3#u8 _ (by change (encBits _ _).length < _; omega)⟩
  unfold high.spki.write
  step with algorithm_body_len_spec a ha h1.1 as ⟨a', n, ha', hn⟩
  subst ha'
  step with encoded_length_spec n 48#u8 (algBody a') hn.symm (by omega) as ⟨i, hi⟩
  step with bit_string_len_spec key.len 3#u8 key.val (by simp) (by simpa using h1.2) as ⟨j, hj⟩
  have hs : (core.num.Usize.saturating_add i j).val =
      (encAlgId a'.oid (a'.parameters.map anyV) ++ encBits 3#u8 key.val).length := by
    simp only [algV, List.length_append, encAlgId_algBody] at h0 ⊢
    rw [sat_add _ _ (by scalar_tac), hi, hj]
  have h := write_seq_spec out 0#usize (core.num.Usize.saturating_add i j)
    (by rw [hs]; exact h0)
  rw [hs] at h
  simp only [lift, bind_ok, high.asn1.Tag.BIT_STRING]
  exact writes_then h fun next o _ =>
    writes_then (write_algorithm_spec o next a' n ha h1.1 hn) fun next o _ =>
      write_bit_string_spec o next 3#u8 key (by simpa using h1.2)

/-- What a writer that starts at 0 leaves, as its caller takes it. -/
theorem Writes.zero {out o : Slice U8} {bytes : List U8}
    {r : core.result.Result Usize high.asn1.Error} (h : Writes out 0#usize bytes r o) :
    if bytes.length ≤ out.length then
      ∃ n, r = .Ok n ∧ n.val = bytes.length ∧ n.val ≤ o.length ∧ o.val.take n.val = bytes
    else ∃ e, r = .Err e := by
  obtain ⟨hl, h⟩ := h
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, List.take_zero, List.nil_append] at h
  split_ifs at h ⊢ with hf
  · obtain ⟨n, hr, hn, ho⟩ := h
    exact ⟨n, hr, hn, by omega, ho⟩
  · exact h

/-- `spki::encode` writes the `SubjectPublicKeyInfo`, if it fits. -/
theorem spki_encode_spec (key : Slice U8) (oid : high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) (output : Slice U8) (ha : algOk ⟨oid, parameters⟩)
    (hl : (encSpki ((oid, parameters.map anyV), key.val)).length < 65536) :
    high.spki.encode key oid parameters output ⦃ r _ =>
      if (encSpki ((oid, parameters.map anyV), key.val)).length ≤ output.length then
        ∃ s, r = .Ok s ∧ s.val = encSpki ((oid, parameters.map anyV), key.val)
      else r = .Err .WrongLength ⦄ := by
  unfold high.spki.encode
  step with oid_clone_spec as ⟨o', ho⟩
  subst ho
  step with spki_write_spec ⟨o', parameters⟩ key output ha hl as ⟨r, o, hw⟩
  replace hw := hw.zero
  simp only [algV] at hw
  by_cases hf : (encSpki ((o', parameters.map anyV), key.val)).length ≤ output.length <;>
    simp only [hf, ite_true, ite_false] at hw ⊢
  · obtain ⟨n, rfl, hn, hle, ho⟩ := hw
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, hle, ho,
      core.option.Option.ok_or]
  · obtain ⟨e, rfl⟩ := hw
    simp

/-- A key's `OneAsymmetricKey`, as `Key::write` writes it: without attributes. -/
def keyBody (k : high.pkcs8.Key) : List U8 :=
  encEnum (if k.v2 then 1 else 0) ++ (encAlgId k.algorithm.oid (k.algorithm.parameters.map anyV) ++
    (derTlv 4#u8 k.private_key.val ++ encOpt (encBits 0x81#u8) (k.public_key.map (·.val))))

theorem encOak_keyBody (k : high.pkcs8.Key) : encOak (keyV k none) = derTlv 48#u8 (keyBody k) := by
  simp [encOak, keyV, keyBody, encOpt]

set_option maxHeartbeats 1000000 in
theorem pkcs8_write_spec (k : high.pkcs8.Key) (out : Slice U8) (ha : algOk k.algorithm)
    (hl : (encOak (keyV k none)).length < 65536) :
    high.pkcs8.Key.write k out
      ⦃ r o => Writes out 0#usize (encOak (keyV k none)) r o ⦄ := by
  rw [encOak_keyBody] at hl ⊢
  have h0 := contents_lt _ _ hl
  obtain ⟨v2, a, sk, pk⟩ := k
  have hv : (encEnum (if v2 then 1 else 0)).length = 3 := by cases v2 <;> rfl
  simp only [keyBody, List.length_append, hv] at h0
  have h1 : (algBody a).length < 65536 :=
    contents_lt 48#u8 _ (by change (encAlgId _ _).length < _; omega)
  have h2 : sk.val.length < 65536 := contents_lt 4#u8 _ (by omega)
  have h3 : ∀ s, pk = some s → s.val.length + 1 < 65536 := by
    rintro s rfl
    have := contents_lt 0x81#u8 (0#u8 :: s.val) (by
      change (encBits _ _).length < _
      simp only [Option.map_some, encOpt] at h0; omega)
    simpa using this
  unfold high.pkcs8.Key.write
  apply WP.spec_bind (Pₘ := fun p => p.1 = pk ∧
    p.2.val = (encOpt (encBits 0x81#u8) (pk.map (·.val))).length)
  · rcases pk with _ | s
    · simp [encOpt]
    · step with bit_string_len_spec s.len 0x81#u8 s.val (by simp) (by simpa using h3 s rfl) as ⟨j, hj⟩
      simpa [encOpt] using hj
  rintro ⟨p, n⟩ ⟨hp1, hn⟩
  simp only at hp1 hn
  subst hp1
  step with algorithm_body_len_spec a ha h1 as ⟨a', m, ha', hm⟩
  subst ha'
  step with encoded_length_spec m 48#u8 (algBody a') hm.symm (by omega) as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step with encoded_length_spec sk.len 4#u8 sk.val (by simp) (by simpa using h2) as ⟨j, hj⟩
  have hs : (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add 3#usize i) j) n).val = (keyBody ⟨v2, a', sk, p⟩).length := by
    simp only [keyBody, List.length_append, hv]
    rw [encAlgId_algBody] at h0 ⊢
    have e1 := sat_add 3#usize i (by scalar_tac)
    have e2 := sat_add (core.num.Usize.saturating_add 3#usize i) j (by scalar_tac)
    rw [sat_add _ _ (by scalar_tac), e2, e1, hi, hj, hn]
    simp [Nat.add_assoc]
  have h := write_seq_spec out 0#usize _ (by rw [hs]; exact contents_lt _ _ hl)
  rw [hs] at h
  refine writes_then h fun next o _ => ?_
  refine writes_then (A := encEnum (if v2 then 1 else 0)) ?_ fun next o _ => ?_
  · have hb : (Array.to_slice (Array.make 1#usize [core.convert.num.FromU8Bool.from v2])).val =
        [byte (if v2 then 1 else 0)] := by cases v2 <;> rfl
    have := write_tlv_spec o next 2#u8
      (Array.to_slice (Array.make 1#usize [core.convert.num.FromU8Bool.from v2])) (by simp [hb])
    rw [hb] at this
    simp only [high.asn1.Tag.INTEGER]
    exact this
  refine writes_then (write_algorithm_spec o next a' m ha h1 hm) fun next o _ => ?_
  refine writes_then (write_octet_string_spec o next sk h2) fun next o hfit => ?_
  rcases p with _ | s
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact writes_nil next o hfit
  · simp only [public_key_eq]
    exact write_bit_string_spec o next 0x81#u8 s (h3 s rfl)

/-- `Key::encode` writes the `OneAsymmetricKey`, if it fits. -/
theorem pkcs8_encode_spec (k : high.pkcs8.Key) (output : Slice U8) (ha : algOk k.algorithm)
    (hl : (encOak (keyV k none)).length < 65536) :
    high.pkcs8.Key.encode k output ⦃ r _ =>
      if (encOak (keyV k none)).length ≤ output.length then
        ∃ s, r = .Ok s ∧ s.val = encOak (keyV k none)
      else r = .Err .WrongLength ⦄ := by
  unfold high.pkcs8.Key.encode
  step with pkcs8_write_spec k output ha hl as ⟨r, o, hw⟩
  replace hw := hw.zero
  by_cases hf : (encOak (keyV k none)).length ≤ output.length <;>
    simp only [hf, ite_true, ite_false] at hw ⊢
  · obtain ⟨n, rfl, hn, hle, ho⟩ := hw
    simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle, ho]
  · obtain ⟨e, rfl⟩ := hw
    simp

/-- RFC 8410's `OneAsymmetricKey` of a seed or scalar `sk`, wrapped in its
second OCTET STRING, with its public key exactly when it is version 2. -/
def encCurve (oid : high.asn1.ObjectId) (sk : List U8) (pk : Option (List U8)) : List U8 :=
  encOak ⟨if pk.isSome then 1 else 0, oid, none, derTlv 4#u8 sk, none, pk⟩

/-- `pkcs8::encode_curve` writes a 32-byte key's document, if it fits, and
refuses any other length. -/
theorem encode_curve_spec (key : Slice U8) (pub : Option (Slice U8)) (oid : high.asn1.ObjectId)
    (output : Slice U8) (ho : OidOk oid) (hk : key.length < 65536)
    (hl : (encCurve oid key.val (pub.map (·.val))).length < 65536) :
    high.pkcs8.encode_curve key pub oid output ⦃ r _ =>
      if key.length = 32 ∧ (encCurve oid key.val (pub.map (·.val))).length ≤ output.length then
        ∃ s, r = .Ok s ∧ s.val = encCurve oid key.val (pub.map (·.val))
      else r = .Err .WrongLength ⦄ := by
  unfold high.pkcs8.encode_curve
  step as ⟨s, back, hs, hback⟩
  have hw := write_octet_string_spec s 0#usize key hk
  step with hw as ⟨r, s1, hw⟩
  have hw1 := hw.1
  replace hw := hw.zero
  have hsl : s.length = 34 := by
    have := congrArg List.length hs
    simpa using this
  rw [derTlv_length, hsl] at hw
  by_cases h32 : key.length = 32
  · have h32' : key.val.length = 32 := h32
    simp only [h32', show 32 < 128 by omega, show 32 + 2 ≤ 34 by omega, ite_true] at hw
    obtain ⟨n, rfl, hn, hle, ht⟩ := hw
    have hval : (Array.to_slice (back s1)).val = derTlv 4#u8 key.val := by
      rw [← ht, hn, List.take_of_length_le (by change s1.length ≤ _; omega), hback]
      simp [Array.to_slice, Array.from_slice, show s1.val.length = 34 by change s1.length = _; omega]
    simp only [hn, lift, bind_ok]
    step with oid_clone_spec as ⟨o', ho'⟩
    subst ho'
    simp only [high.pkcs8.Key.construct, bind_ok]
    have he : encOak (keyV ⟨core.option.Option.is_some pub, ⟨o', none⟩,
        Array.to_slice (back s1), pub⟩ none) = encCurve o' key.val (pub.map (·.val)) := by
      rw [encCurve, keyV, hval]
      cases pub <;> rfl
    have := pkcs8_encode_spec ⟨core.option.Option.is_some pub, ⟨o', none⟩,
      Array.to_slice (back s1), pub⟩ output ⟨ho, by simp⟩ (by rw [he]; exact hl)
    rw [he] at this
    simpa only [h32, true_and] using this
  · have h32' : key.val.length ≠ 32 := h32
    simp only [h32, false_and, ite_false]
    have hL : key.val.length + (if key.val.length < 128 then 2 else if key.val.length < 256 then 3
        else 4) ≠ 34 := by split_ifs <;> omega
    generalize key.val.length + (if key.val.length < 128 then 2 else if key.val.length < 256 then 3
      else 4) = L at hw hL
    by_cases hc : L ≤ 34 <;> simp only [hc, ite_true, ite_false] at hw
    · obtain ⟨n, rfl, hn, -⟩ := hw
      simp only [hn]
      simp
    · obtain ⟨e, rfl⟩ := hw
      simp

/-- An empty big-endian integer is 0, an `RSAPrivateKey`'s version. -/
theorem derTlv_uint_nil : derTlv 2#u8 (derUInt (beNat [])) = encEnum 0 := by
  simp [encEnum, derUInt, beNat, beMin, leNat]

/-- `rsa::write_private` writes the `RSAPrivateKey` of the integers it is
given, which may have leading zeros. -/
theorem rsa_write_private_spec (c : high.rsa.Components) (out : Slice U8)
    (hc : ∀ v ∈ [c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi], v.length + 1 < 65536)
    (hl : (encRsaPriv (componentsV c)).length < 65536) :
    high.rsa.write_private c out
      ⦃ r o => Writes out 0#usize (encRsaPriv (componentsV c)) r o ⦄ := by
  obtain ⟨n, e, d, p, q, dp, dq, qi⟩ := c
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨hn, he, hd, hp, hq, hdp, hdq, hqi⟩ := hc
  have h0 := contents_lt _ _ hl
  have hv : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
  have hv' : (Array.to_slice (Std.Array.empty U8)).length + 1 < 65536 := by
    simp [Slice.length, hv]
  simp only [componentsV, ← derTlv_uint_nil, ← hv, List.length_append] at h0
  unfold high.rsa.write_private
  simp only [lift, bind_ok]
  step with uint_len_spec _ hv' as ⟨i0, h0'⟩
  step with uint_len_spec n hn as ⟨i1, h1⟩
  step with uint_len_spec e he as ⟨i2, h2⟩
  step with uint_len_spec d hd as ⟨i3, h3⟩
  step with uint_len_spec p hp as ⟨i4, h4⟩
  step with uint_len_spec q hq as ⟨i5, h5⟩
  step with uint_len_spec dp hdp as ⟨i6, h6⟩
  step with uint_len_spec dq hdq as ⟨i7, h7⟩
  step with uint_len_spec qi hqi as ⟨i8, h8⟩
  rw [← h0', ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8] at h0
  have s1 := sat_add i0 i1 (by scalar_tac)
  have s2 := sat_add _ i2 (by rw [s1]; scalar_tac)
  have s3 := sat_add _ i3 (by rw [s2, s1]; scalar_tac)
  have s4 := sat_add _ i4 (by rw [s3, s2, s1]; scalar_tac)
  have s5 := sat_add _ i5 (by rw [s4, s3, s2, s1]; scalar_tac)
  have s6 := sat_add _ i6 (by rw [s5, s4, s3, s2, s1]; scalar_tac)
  have s7 := sat_add _ i7 (by rw [s6, s5, s4, s3, s2, s1]; scalar_tac)
  have s8 := sat_add _ i8 (by rw [s7, s6, s5, s4, s3, s2, s1]; scalar_tac)
  rw [s7, s6, s5, s4, s3, s2, s1] at s8
  have h := write_seq_spec out 0#usize _ (by rw [s8]; exact h0)
  rw [s8, h0', h1, h2, h3, h4, h5, h6, h7, h8] at h
  simp only [componentsV, encRsaPriv, ← derTlv_uint_nil, ← hv]
  rw [derTlv, ← List.cons_append]
  simp only [List.length_append, List.append_assoc] at h ⊢
  simp only [← Nat.add_assoc] at h ⊢
  exact writes_then h fun next o _ => writes_then (write_uint_spec o next _ hv') fun next o _ =>
    writes_then (write_uint_spec o next n hn) fun next o _ =>
    writes_then (write_uint_spec o next e he) fun next o _ =>
    writes_then (write_uint_spec o next d hd) fun next o _ =>
    writes_then (write_uint_spec o next p hp) fun next o _ =>
    writes_then (write_uint_spec o next q hq) fun next o _ =>
    writes_then (write_uint_spec o next dp hdp) fun next o _ =>
    writes_then (write_uint_spec o next dq hdq) fun next o _ => write_uint_spec o next qi hqi

/-- An `ECPrivateKey`'s curve field, if there is one. -/
def encCurveField (curve : Option high.asn1.ObjectId) : List U8 :=
  encOpt (fun o => derTlv 0xa0#u8 (encOid o)) curve

theorem curve_len_spec (curve : Option high.asn1.ObjectId) (hc : ∀ o, curve = some o → OidOk o) :
    high.sec1.curve_len curve ⦃ n => n.val = (encCurveField curve).length ⦄ := by
  unfold high.sec1.curve_len
  rcases curve with _ | o
  · simp [encCurveField, encOpt]
  have ho := hc o rfl
  have ho16 : (oidBytes o).length ≤ 16 := by rw [oidBytes_length ho]; exact ho
  step with oid_as_ref_spec o ho as ⟨s, hs⟩
  step with encoded_length_spec s.len 6#u8 (oidBytes o) (by simp [hs]) (by simp [hs]; omega) as ⟨n, hn⟩
  have hoid : (encOid o).length = n.val := hn.symm
  exact encoded_length_spec n 0xa0#u8 (encOid o) hoid
    (by rw [hn, derTlv_length]; split_ifs <;> omega)

theorem write_curve_spec (out : Slice U8) (pos : Usize) (curve : Option high.asn1.ObjectId)
    (hc : ∀ o, curve = some o → OidOk o) (hp : pos.val ≤ out.length) :
    high.sec1.write_curve out pos curve ⦃ r o => Writes out pos (encCurveField curve) r o ⦄ := by
  unfold high.sec1.write_curve
  rcases curve with _ | o
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact writes_nil pos out hp
  have ho := hc o rfl
  have ho16 : (oidBytes o).length ≤ 16 := by rw [oidBytes_length ho]; exact ho
  step with oid_as_ref_spec o ho as ⟨s, hs⟩
  step with encoded_length_spec s.len 6#u8 (oidBytes o) (by simp [hs]) (by simp [hs]; omega) as ⟨n, hn⟩
  have h := begin_spec out pos 0xa0#u8 n (by rw [hn, derTlv_length]; split_ifs <;> omega)
  have h' := fun o next => write_tlv_spec o next 6#u8 s (by rw [hs]; omega)
  rw [hn] at h
  simp only [hs] at h'
  simp only [sec1_curve_eq, high.asn1.Tag.OBJECT_ID]
  exact writes_then h fun next o _ => h' o next

/-- `sec1::write` writes the `ECPrivateKey` of a private and a public key,
naming the curve if it is given one. -/
theorem sec1_write_spec (sk pk : Slice U8) (curve : Option high.asn1.ObjectId) (out : Slice U8)
    (hc : ∀ o, curve = some o → OidOk o)
    (hl : (encEcPk ⟨sk.val, curve, some pk.val⟩).length < 65536) :
    high.sec1.write sk pk curve out
      ⦃ r o => Writes out 0#usize (encEcPk ⟨sk.val, curve, some pk.val⟩) r o ⦄ := by
  have h0 := contents_lt _ _ hl
  change (encEnum 1 ++ derTlv 4#u8 sk.val ++ encCurveField curve ++
    derTlv 0xa1#u8 (encBits 3#u8 pk.val)).length < 65536 at h0
  have hv : (encEnum 1).length = 3 := rfl
  simp only [List.length_append, hv] at h0
  have h1 : sk.val.length < 65536 := contents_lt 4#u8 _ (by omega)
  have h2 : (encBits 3#u8 pk.val).length < 65536 := contents_lt 0xa1#u8 _ (by omega)
  have h3 : pk.val.length + 1 < 65536 := by simpa using contents_lt 3#u8 (0#u8 :: pk.val) h2
  unfold high.sec1.write
  simp only [lift, bind_ok]
  step with bit_string_len_spec pk.len 3#u8 pk.val (by simp) (by simpa using h3) as ⟨b, hb⟩
  step with encoded_length_spec sk.len 4#u8 sk.val (by simp) (by simpa using h1) as ⟨i, hi⟩
  step with curve_len_spec curve hc as ⟨j, hj⟩
  step with encoded_length_spec b 0xa1#u8 (encBits 3#u8 pk.val) hb.symm (by omega) as ⟨k, hk⟩
  rw [← hi, ← hj, ← hk] at h0
  have s1 := sat_add 3#usize i (by scalar_tac)
  have s2 := sat_add _ j (by rw [s1]; scalar_tac)
  have s3 := sat_add _ k (by rw [s2, s1]; scalar_tac)
  rw [s2, s1] at s3
  have h := write_seq_spec out 0#usize _ (by rw [s3]; exact h0)
  rw [s3, hi, hj, hk] at h
  have he : encEcPk ⟨sk.val, curve, some pk.val⟩ = (48#u8 :: derLen (3 + (derTlv 4#u8 sk.val).length +
      (encCurveField curve).length + (derTlv 0xa1#u8 (encBits 3#u8 pk.val)).length)) ++
      (encEnum 1 ++ (derTlv 4#u8 sk.val ++ (encCurveField curve ++
        ((0xa1#u8 :: derLen (encBits 3#u8 pk.val).length) ++ encBits 3#u8 pk.val)))) := by
    simp only [encEcPk, encOpt, encCurveField, ← hv, ← List.length_append]
    simp [derTlv]
  rw [he]
  refine writes_then h fun next o _ => ?_
  refine writes_then (A := encEnum 1) ?_ fun next o _ => ?_
  · have hb : (Array.to_slice (Array.make 1#usize [1#u8])).val = [byte 1] := by decide
    have := write_tlv_spec o next 2#u8 (Array.to_slice (Array.make 1#usize [1#u8])) (by simp [hb])
    rw [hb] at this
    simp only [high.asn1.Tag.INTEGER]
    exact this
  refine writes_then (write_octet_string_spec o next sk h1) fun next o hfit => ?_
  refine writes_then (write_curve_spec o next curve hc hfit) fun next o _ => ?_
  have hx := begin_spec o next 0xa1#u8 b (by rw [hb]; exact h2)
  rw [hb] at hx
  simp only [sec1_public_key_eq, high.asn1.Tag.BIT_STRING]
  exact writes_then hx fun next o _ => write_bit_string_spec o next 3#u8 pk h3

/-! ## Round trips

The readers accept exactly what the encoders write, so an accepted key
re-encodes to the same octets and a written one reads back. -/

theorem readBits_encBits (tag : U8) (c t : List U8) (hc : c.length + 1 < 65536) :
    readBits tag (encBits tag c ++ t) = some (c, t) := by
  simp [readBits, encBits, readTlv_derTlv tag (0#u8 :: c) t (by simpa using hc)]

theorem readOid_encOid {c : List U8} (t : List U8) (hc : c.length ≤ 16) :
    readOid (encOid (mkOid c) ++ t) = some (mkOid c, t) := by
  simp [readOid, encOid, oidBytes_mkOid hc, readTlv_derTlv 6#u8 c t (by omega), hc]

theorem encOid_length {c : List U8} (hc : c.length ≤ 16) :
    (encOid (mkOid c)).length = c.length + 2 := by
  rw [encOid, oidBytes_mkOid hc, derTlv_length, ite_eq_left (by omega)]

theorem readAlgId_encAlgId {c : List U8} (t : List U8) (hc : c.length ≤ 16) :
    readAlgId (encAlgId (mkOid c) none ++ t) = some ((mkOid c, none), t) := by
  have h := readOid_encOid [] hc
  have hl := encOid_length hc
  simp [readAlgId, encAlgId, encOpt, readTlv_derTlv 48#u8 (encOid (mkOid c)) t (by omega),
    List.append_nil (encOid _) ▸ h, readOptAny]

/-- `decodeSpki` accepts, for one algorithm with absent parameters, exactly
the encoding of the key it returns. -/
theorem decodeSpki_iff {c l k : List U8} (hc : c.length ≤ 16) (hl : l.length < 65536) :
    decodeSpki [mkOid c] none l = some k ↔ l = encSpki ((mkOid c, none), k) := by
  refine ⟨decodeSpki_der, ?_⟩
  rintro rfl
  have h0 := contents_lt _ _ hl
  have h1 : (0#u8 :: k).length < 65536 := by
    rw [List.length_append] at h0
    exact contents_lt 3#u8 _ (by change (encBits 3#u8 k).length < _; simp only at h0; omega)
  have h3 := readTlv_derTlv 48#u8 _ [] h0
  have h4 := readBits_encBits 3#u8 k [] (by simpa using h1)
  rw [List.append_nil] at h3 h4
  simp [decodeSpki, readSpki, whole, readSpkiT, encSpki, h3, readAlgId_encAlgId _ hc, h4]

theorem readOak_version {l : List U8} {k : OakV} (h : readOak l = some k) : k.version < 2 := by
  have hT : ∀ t, readOakT l = some (k, t) → k.version < 2 := by
    intro t h
    unfold readOakT at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, -⟩ := h
    have := (readEnum_sound (by assumption : readEnum [0, 1] _ = some _)).2
    simp at this
    dsimp only
    omega
  unfold readOak whole at h
  split at h
  · rename_i hr; cases h; exact hT _ hr
  · simp at h

/-- `decodeCurve` accepts exactly the encodings of the key, and of its public
key if there is one, in a document of version 1 or, only without a public key,
0 (RFC 5208's), with any attributes. -/
theorem decodeCurve_iff {c l sk : List U8} {pk : Option (List U8)} (hc : c.length ≤ 16)
    (hl : l.length < 65536) :
    decodeCurve (mkOid c) l = some (sk, pk) ↔ ∃ v ats, v < 2 ∧ (v = 0 → pk = none) ∧
      l = encOak ⟨v, mkOid c, none, derTlv 4#u8 sk, ats, pk⟩ := by
  constructor
  · intro h
    unfold decodeCurve decodePkcs8 at h
    rcases hr : readOak l with _ | k <;> rw [hr] at h <;> simp only at h
    · simp at h
    split_ifs at h with hk
    obtain ⟨hv, ha, hp⟩ := hk
    simp only [List.mem_singleton] at ha
    rcases hw : readTlv 4#u8 k.key with _ | ⟨s, _ | ⟨y, ys⟩⟩ <;> simp [whole, hw] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd := (readOak_der hr).1
    have hver := readOak_version hr
    have hs := (readTlv_sound hw).1
    rw [List.append_nil] at hs
    refine ⟨k.version, k.attrs, hver, hv, ?_⟩
    rw [hd, ← ha, ← hp, ← hs]
  · rintro ⟨v, ats, hv, hpk, rfl⟩
    have h0 := contents_lt _ _ hl
    simp only [List.length_append] at h0
    have hen : ∀ t, readEnum [0, 1] (encEnum v ++ t) = some (v, t) := by
      intro t
      rw [readEnum, encEnum, readInt, readTlv_derTlv 2#u8 _ t (by simp)]
      interval_cases v <;> simp [minimalInt]
    have h4 : (derTlv 4#u8 sk).length < 65536 := contents_lt 4#u8 _ (by omega)
    have hkey := fun t => readTlv_derTlv 4#u8 (derTlv 4#u8 sk) t h4
    have hsk := readTlv_derTlv 4#u8 sk [] (contents_lt 4#u8 _ h4)
    rw [List.append_nil] at hsk
    have hpub : readCtx 0x81#u8 (readBits 0x81#u8) (encOpt (encBits 0x81#u8) pk) = some (pk, []) := by
      rcases pk with _ | k
      · rfl
      · have := contents_lt 0x81#u8 (0#u8 :: k) (by
          change (encBits _ _).length < _; simp only [encOpt] at h0; omega)
        have h9 := readBits_encBits 0x81#u8 k [] (by simpa using this)
        obtain ⟨u, hu⟩ : ∃ u, encBits 0x81#u8 k = 0x81#u8 :: u := ⟨_, rfl⟩
        rw [List.append_nil, hu] at h9
        simp [encOpt, hu, readCtx, h9]
    have hats : readCtx 0xa0#u8 (readTlv 0xa0#u8)
        (encOpt (derTlv 0xa0#u8) ats ++ encOpt (encBits 0x81#u8) pk) =
        some (ats, encOpt (encBits 0x81#u8) pk) := by
      rcases ats with _ | a
      · rcases pk with _ | k
        · rfl
        · obtain ⟨u, hu⟩ : ∃ u, encBits 0x81#u8 k = 0x81#u8 :: u := ⟨_, rfl⟩
          simp [encOpt, hu, readCtx]
      · have h9 := readTlv_derTlv 0xa0#u8 a (encOpt (encBits 0x81#u8) pk) (contents_lt 0xa0#u8 _ (by
          simp only [encOpt] at h0 ⊢; omega))
        obtain ⟨u, hu⟩ : ∃ u, derTlv 0xa0#u8 a = 0xa0#u8 :: u := ⟨_, rfl⟩
        simp only [encOpt, hu, List.cons_append] at h9 ⊢
        simp [readCtx, h9]
    have h8 := readTlv_derTlv 48#u8 _ [] (contents_lt _ _ hl)
    simp only [List.append_assoc, List.append_nil] at h8
    simp [decodeCurve, decodePkcs8, readOak, whole, readOakT, encOak, List.append_assoc, h8, hen,
      readAlgId_encAlgId _ hc, hkey, hats, hpub]
    rw [ite_eq_left hpk]
    simp [hsk]

/-- What `encCurve` writes, `decodeCurve` reads back. -/
theorem decodeCurve_encCurve {c sk : List U8} {pk : Option (List U8)} (hc : c.length ≤ 16)
    (hl : (encCurve (mkOid c) sk pk).length < 65536) :
    decodeCurve (mkOid c) (encCurve (mkOid c) sk pk) = some (sk, pk) :=
  (decodeCurve_iff hc hl).mpr ⟨_, none, by split <;> omega, by cases pk <;> simp, rfl⟩

/-- What `encEcPk` writes for `curve`, or for none, `decodeSec1` reads back. -/
theorem decodeSec1_encEcPk {c sk : List U8} {named pk : Option (List U8)} (hc : c.length ≤ 16)
    (hn : named = none ∨ named = some c)
    (hl : (encEcPk ⟨sk, named.map mkOid, pk⟩).length < 65536) :
    decodeSec1 (mkOid c) (encEcPk ⟨sk, named.map mkOid, pk⟩) = some (sk, pk) := by
  have h0 := contents_lt _ _ hl
  simp only [List.length_append] at h0
  have hen : ∀ t, readEnum [1] (encEnum 1 ++ t) = some (1, t) := by
    intro t
    rw [readEnum, encEnum, readInt, readTlv_derTlv 2#u8 _ t (by simp)]
    simp [minimalInt]
  have hsk := fun t => readTlv_derTlv 4#u8 sk t (contents_lt 4#u8 _ (by omega))
  have hpub : readCtx 0xa1#u8 (readExplicit 0xa1#u8 (readBits 3#u8))
      (encOpt (fun c => derTlv 0xa1#u8 (encBits 3#u8 c)) pk) = some (pk, []) := by
    rcases pk with _ | k
    · rfl
    · simp only [encOpt] at h0
      have h1 : (encBits 3#u8 k).length < 65536 := contents_lt 0xa1#u8 _ (by omega)
      have h2 : k.length + 1 < 65536 := by simpa using contents_lt 3#u8 (0#u8 :: k) h1
      have h3 := readTlv_derTlv 0xa1#u8 (encBits 3#u8 k) [] h1
      have h4 := readBits_encBits 3#u8 k [] h2
      rw [List.append_nil] at h3 h4
      have h5 : readExplicit 0xa1#u8 (readBits 3#u8) (derTlv 0xa1#u8 (encBits 3#u8 k)) =
          some (k, []) := by simp [readExplicit, h3, h4]
      obtain ⟨u, hu⟩ : ∃ u, derTlv 0xa1#u8 (encBits 3#u8 k) = 0xa1#u8 :: u := ⟨_, rfl⟩
      rw [hu] at h5
      simp [encOpt, hu, readCtx, h5]
  have hcurve : readCtx 0xa0#u8 (readExplicit 0xa0#u8 readOid)
      (encOpt (fun o => derTlv 0xa0#u8 (encOid o)) (named.map mkOid) ++
        encOpt (fun c => derTlv 0xa1#u8 (encBits 3#u8 c)) pk) =
      some (named.map mkOid, encOpt (fun c => derTlv 0xa1#u8 (encBits 3#u8 c)) pk) := by
    rcases hn with rfl | rfl
    · rcases pk with _ | k
      · rfl
      · obtain ⟨u, hu⟩ : ∃ u, derTlv 0xa1#u8 (encBits 3#u8 k) = 0xa1#u8 :: u := ⟨_, rfl⟩
        simp [encOpt, hu, readCtx]
    · have hlen := encOid_length hc
      have h1 := fun t => readTlv_derTlv 0xa0#u8 (encOid (mkOid c)) t (by omega)
      have h2 := readOid_encOid [] hc
      rw [List.append_nil] at h2
      have h3 : ∀ t, readExplicit 0xa0#u8 readOid (derTlv 0xa0#u8 (encOid (mkOid c)) ++ t) =
          some (mkOid c, t) := by intro t; simp [readExplicit, h1, h2]
      obtain ⟨u, hu⟩ : ∃ u, derTlv 0xa0#u8 (encOid (mkOid c)) = 0xa0#u8 :: u := ⟨_, rfl⟩
      simp only [hu, List.cons_append] at h3
      simp [encOpt, hu, readCtx, h3]
  have h8 := readTlv_derTlv 48#u8 _ [] (contents_lt _ _ hl)
  simp only [List.append_assoc, List.append_nil] at h8
  have hr : readEcPk (encEcPk ⟨sk, named.map mkOid, pk⟩) = some ⟨sk, named.map mkOid, pk⟩ := by
    simp [readEcPk, whole, readEcPkT, encEcPk, List.append_assoc, h8, hen, hsk, hcurve, hpub]
  rw [decodeSec1, hr]
  rcases hn with rfl | rfl <;> simp

/-- What `encRsaPriv` writes, `privateComponents` reads back, each integer
in its minimal nonnegative form. -/
theorem privateComponents_encRsaPriv {k : RsaPrivV} (hl : (encRsaPriv k).length < 65536) :
    privateComponents (encRsaPriv k) = some ⟨derUInt (beNat k.n), derUInt (beNat k.e),
      derUInt (beNat k.d), derUInt (beNat k.p), derUInt (beNat k.q), derUInt (beNat k.dp),
      derUInt (beNat k.dq), derUInt (beNat k.qi)⟩ := by
  have h0 := contents_lt _ _ hl
  simp only [List.length_append] at h0
  have hen : ∀ t, readEnum [0, 1] (encEnum 0 ++ t) = some (0, t) := by
    intro t
    rw [readEnum, encEnum, readInt, readTlv_derTlv 2#u8 _ t (by simp)]
    simp [minimalInt]
  have hint : ∀ x t, (derTlv 2#u8 (derUInt x)).length < 65536 →
      readInt (derTlv 2#u8 (derUInt x) ++ t) = some (derUInt x, t) := by
    intro x t hx
    simp [readInt, readTlv_derTlv 2#u8 (derUInt x) t (contents_lt _ _ hx), minimalInt_derUInt]
  have h1 := fun t => hint (beNat k.n) t (by omega)
  have h2 := fun t => hint (beNat k.e) t (by omega)
  have h3 := fun t => hint (beNat k.d) t (by omega)
  have h4 := fun t => hint (beNat k.p) t (by omega)
  have h5 := fun t => hint (beNat k.q) t (by omega)
  have h6 := fun t => hint (beNat k.dp) t (by omega)
  have h7 := fun t => hint (beNat k.dq) t (by omega)
  have h8 := hint (beNat k.qi) [] (by omega)
  have h9 := readTlv_derTlv 48#u8 _ [] (contents_lt _ _ hl)
  simp only [List.append_assoc, List.append_nil] at h8 h9
  simp [privateComponents, readRsaPriv, whole, readRsaPrivT, encRsaPriv, List.append_assoc, h9, hen,
    h1, h2, h3, h4, h5, h6, h7, h8, isNeg_derUInt]

end rind.der
