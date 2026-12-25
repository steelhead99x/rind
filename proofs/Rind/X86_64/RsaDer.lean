module
public import Rind.X86_64.RsaKey
public import Rind.Der.Keys
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa
open rind.der (byte byte_val derLen derTlv derUInt derUInt_length derUInt_of_minimal
  beNat_cons_zero beMin beMin_length_le encRsaPub minimalInt isNeg)

/-!
# The PKCS#1 public key cached by OAEP

Each translated encoder advances the cursor by the length of its DER value
and preserves the bytes already written. The modulus has room for one sign
octet. The public exponent fits in 33 bits, so its eight bytes are positive.
-/

namespace rind.x86_64
open rind.x86_64.rsa

namespace rsaDer

private theorem get_mut_prefix_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = n.val ∧
        p.val = s.val.take n.val ∧
        ∀ p', p'.length = n.val → (back (some p')).val = s.val.setSlice! 0 p'.val ⦄ := by
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hn, ite_true, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left hn]
  · simp [List.slice]
  · intro p' hp'
    simp [hp']

/-- The indexed loop shared by `to_bytes` and `to_bytes_asn1` writes the low
`i` words at the back, preserving any prefix before the first word. -/
theorem to_bytes_asn1_loop_spec {N : Usize} (words : Std.Array U64 N) (req : Usize) (out0 : Slice U8)
    (iter : core.ops.range.Range Usize) (hreq : 8 * iter.end.val ≤ req.val) (hlen : out0.length = req.val)
    (hN : iter.end.val ≤ N.val) (hstart : iter.start.val ≤ iter.end.val) (out : Slice U8)
    (hinv : out.length = req.val ∧ ∃ L : List U8, L.length = 8 * iter.start.val ∧
      out.val = out0.val.take (req.val - 8 * iter.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take iter.start.val)) :
    low.posint.PosInt.to_bytes_asn1_loop iter words req out ⦃ o =>
      o.length = req.val ∧ ∃ L, o.val = out0.val.take (req.val - 8 * iter.end.val) ++ L ∧
        beNat L = wordsNat (words.val.take iter.end.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_asn1_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      x.2.length = req.val ∧ ∃ L : List U8, L.length = 8 * x.1.start.val ∧
      x.2.val = out0.val.take (req.val - 8 * x.1.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take x.1.start.val))
  · rintro ⟨it, o⟩ ⟨he, hs, hol, L, hL, ho, hLv⟩
    simp only at he hs hol hL ho hLv
    have h2 : it.end.val = iter.end.val := by rw [he]
    unfold low.posint.PosInt.to_bytes_asn1_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · omega
      rw [this] at hLv hL ho
      simp only [WP.spec_ok]
      exact ⟨hol, L, ho, hLv⟩
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      have hwl : words.val.length = N.val := by simp
      have hoL : o.length = o.val.length := rfl
      have h0L : out0.length = out0.val.length := rfl
      step as ⟨i1, hi1⟩
      step as ⟨e, he1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, back, hs1, hs2, hback⟩
      step as ⟨w, hw⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1v⟩
      step as ⟨s2, hs2v⟩
      have hbl : s1.val.length = 8 := by simp [hs1v, ha1]
      have hs1' : s1.val = w.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by simp [hs1v, ha1]
      refine ⟨by rw [hend1, he], by omega, by simp [hback, hs2v]; omega,
        ⟨s1.val ++ L, by simp [hbl, hL, hst]; ring, ?_, ?_⟩, by omega⟩
      · rw [hback, hs2v]
        rw [Slice.setSlice!_val]
        have hsplit := take_eq_take_append_slice out0.val i2.val e.val (by omega)
        have hA : (out0.val.take i2.val).length = i2.val := by simp; omega
        have hset := setSlice!_append (out0.val.take i2.val) (out0.val.slice i2.val e.val) L s1.val
          (by rw [hbl, length_slice _ _ _ (by omega)]; omega)
        rw [hA] at hset
        rw [ho, show req.val - 8 * it.start.val = e.val by omega, hsplit, hset, hst,
          show req.val - 8 * (it.start.val + 1) = i2.val by omega]
        simp
      · rw [beNat_append, hLv, hL, hst, List.take_add_one, wordsNat_append,
          List.getElem?_eq_getElem (by omega)]
        rw [hs1', beNat_toBEBytes, hw]
        simp [wordsNat, List.length_take, hwl, show min it.start.val N.val = it.start.val by omega]
        rw [show (256 : Nat) ^ (8 * it.start.val) = 2 ^ (64 * it.start.val) by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf]
        ring
  · exact ⟨rfl, hstart, hinv⟩


private theorem integer_spec (bytes : Slice U8) (hn : isNeg bytes.val = false) :
    high.asn1.Integer.new bytes ⦃ i => i.twos_complement.val = derUInt (beNat bytes.val) ⦄ := by
  unfold high.asn1.Integer.new
  by_cases he : bytes.length = 0
  · have hv : bytes.val = [] := List.length_eq_zero_iff.mp he
    simp only [core.slice.Slice.is_empty, he, decide_true, ite_true, bind_ok, lift, WP.spec_ok, hv]
    rfl
  simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  unfold high.asn1.Integer.new_loop
  apply WP.spec_bind (Pₘ := fun s : Slice U8 => s.val = derUInt (beNat bytes.val))
  · apply loop.spec_decr_nat Slice.length (fun s : Slice U8 =>
      s.val ≠ [] ∧ isNeg s.val = false ∧ beNat s.val = beNat bytes.val)
    · rintro s ⟨hne, hs, hv⟩
      unfold high.asn1.Integer.new_loop.body
      rw [← hv]
      rcases h : s.val with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · contradiction
      · have hl : ¬ s.len > 1#usize := by simp [UScalar.lt_equiv, h]
        simp only [hl, ite_false, WP.spec_ok]
        rw [h] at hs ⊢
        exact derUInt_of_minimal rfl hs
      · have hl : s.len > 1#usize := by simp [UScalar.lt_equiv, h]
        have hx : s.index_usize 0#usize = ok x := by simp [Slice.index_usize, h]
        have hy : s.index_usize 1#usize = ok y := by simp [Slice.index_usize, h]
        have h1 : (1#usize).val ≤ s.length := by simp [Slice.length, h]
        have hsign : x.val < 128 := by simpa [h, isNeg] using hs
        simp only [hl, ite_true, hx, hy, bind_ok]
        split
        · rename_i hlt
          have hyl : y.val < 128 := by scalar_tac
          simp only [bind_ok]
          split
          · rename_i hnz
            simp only [WP.spec_ok, h]
            exact derUInt_of_minimal (by simp [minimalInt, hyl]; scalar_tac) (by simpa [h] using hs)
          · rename_i hz
            have hzero : x = 0#u8 := by apply UScalar.eq_of_val_eq; simpa using hz
            simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
              h1, ite_true, bind_ok, WP.spec_ok]
            simp [Slice.drop, Slice.length, h, hzero, isNeg, hyl, beNat_cons_zero]
        · rename_i hge
          have hyg : ¬ y.val < 128 := by scalar_tac
          simp only [bind_ok]
          split
          · simp only [WP.spec_ok, h]
            exact derUInt_of_minimal (by simp [minimalInt, hyg]; omega) (by simpa [h] using hs)
          · rename_i hz
            have : x.val = 255 := by simpa using hz
            omega
    · exact ⟨by simpa [Slice.length] using he, hn, rfl⟩
  · intro s hs; exact (WP.spec_ok _).mpr hs

private def Written (out : Slice U8) (pos : Usize) (bytes : List U8)
    (r : core.result.Result Usize high.asn1.Error) (out' : Slice U8) : Prop :=
  ∃ next, r = .Ok next ∧ next.val = pos.val + bytes.length ∧
    out'.length = out.length ∧ out'.val.take next.val = out.val.take pos.val ++ bytes

private theorem append_spec (out : Slice U8) (pos : Usize) (bytes : Slice U8)
    (h : pos.val + bytes.length ≤ out.length) :
    high.asn1.append out pos bytes ⦃ r o => Written out pos bytes.val r o ⦄ := by
  unfold high.asn1.append
  rw [ite_eq_right (show ¬ pos > out.len by scalar_tac)]
  step as ⟨rem, hrem⟩
  rw [ite_eq_right (show ¬ bytes.len > rem by scalar_tac)]
  step as ⟨last, hlast⟩
  step as ⟨s, back, hsl, _, hb⟩
  step as ⟨s', hs'⟩
  · scalar_tac
  refine ⟨last, rfl, hlast, by simp [hb, hs'], ?_⟩
  rw [hb, hs', Slice.setSlice!_val, List.setSlice!]
  have hl : (out.val.take pos.val ++ bytes.val).length = last.val := by
    simp only [List.length_append, List.length_take, hlast, Slice.len_val, Slice.length] at *
    omega
  rw [min_eq_left (show bytes.val.length ≤ out.val.length - pos.val by unfold Slice.length at h; omega),
    List.take_length, ← hl, List.take_left]

private def space (n : Nat) := n + if n < 128 then 2 else if n < 256 then 3 else 4

private theorem space_spec (tag : U8) (c : List U8) :
    (derTlv tag c).length = space c.length ∧ space c.length ≤ c.length + 4 := by
  unfold derTlv space derLen
  split_ifs <;> simp

private theorem sat (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.val] at h
  rw [UScalar.max_USize_eq, min_eq_right h, Nat.mod_eq_of_lt]
  simp only [Usize.max, Usize.numBits] at h
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

private theorem length_spec (n : Usize) (hn : n.val < 65536) :
    high.asn1.encoded_length_for n ⦃ len => len.val = space n.val ⦄ := by
  unfold high.asn1.encoded_length_for
  rw [ite_eq_left (show 0#usize ≤ n by scalar_tac)]
  split
  · simp only [WP.spec_ok, sat n 2#usize (by scalar_tac), space, ite_eq_left (show n.val < 128 by scalar_tac)]
    rfl
  rw [ite_eq_left (show 128#usize ≤ n by scalar_tac)]
  split
  · simp only [WP.spec_ok, sat n 3#usize (by scalar_tac), space, ite_eq_right (show ¬ n.val < 128 by scalar_tac),
      ite_eq_left (show n.val < 256 by scalar_tac)]
    rfl
  rw [ite_eq_left (show 256#usize ≤ n by scalar_tac), ite_eq_left (show n ≤ 65535#usize by scalar_tac)]
  simp only [WP.spec_ok, sat n 4#usize (by scalar_tac), space, ite_eq_right (show ¬ n.val < 128 by scalar_tac),
    ite_eq_right (show ¬ n.val < 256 by scalar_tac)]
  rfl

private theorem begin_spec (out : Slice U8) (pos : Usize) (tag : U8) (n : Usize)
    (hn : n.val < 65536) (hc : pos.val + (tag :: derLen n.val).length ≤ out.length) :
    high.asn1.begin out pos tag n ⦃ r o => Written out pos (tag :: derLen n.val) r o ⦄ := by
  have cast (x : Usize) : UScalar.cast .U8 x = byte x.val := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, byte_val]; rfl
  unfold high.asn1.begin
  simp only [derLen] at hc ⊢
  split
  · have h : n.val < 128 := by scalar_tac
    simp only [h, ite_true, lift, bind_ok, cast] at hc ⊢
    exact append_spec _ _ _ hc
  · have h : ¬ n.val < 128 := by scalar_tac
    simp only [h, ite_false] at hc ⊢
    split
    · have h' : n.val < 256 := by scalar_tac
      simp only [h', ite_true, lift, bind_ok, cast] at hc ⊢
      exact append_spec _ _ _ hc
    · have h' : ¬ n.val < 256 := by scalar_tac
      simp only [h', ite_false, show n < 65536#usize by scalar_tac, ite_true] at hc ⊢
      step as ⟨hi, hhi⟩
      · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      have hv : hi.val = n.val / 256 := by rw [hhi, Nat.shiftRight_eq_div_pow]
      simp only [lift, bind_ok, cast, hv]
      exact append_spec _ _ _ hc

private theorem encode_integer_spec (i : high.asn1.Integer) (out : Slice U8) (pos : Usize)
    (hn : i.twos_complement.length < 65536)
    (hc : pos.val + (derTlv 2#u8 i.twos_complement.val).length ≤ out.length) :
    high.asn1.Type.encode.default high.asn1.Integer.Insts.RindHighAsn1Type i out pos ⦃ r o =>
      Written out pos (derTlv 2#u8 i.twos_complement.val) r o ⦄ := by
  have hc' : pos.val + (2#u8 :: derLen i.twos_complement.length).length + i.twos_complement.length ≤ out.length := by
    simpa [derTlv, Slice.length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
  simp only [high.asn1.Type.encode.default,
    high.asn1.Integer.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.INTEGER, bind_ok,
    high.asn1.Integer.Insts.RindHighAsn1Type.encode_with_tag]
  step with begin_spec out pos 2#u8 i.twos_complement.len hn (by simpa using le_trans (Nat.le_add_right _ _) hc')
    as ⟨r, o, hwritten⟩
  obtain ⟨next, hr, hp, hl, hw⟩ := hwritten
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_mono (append_spec o next i.twos_complement (by rw [hp, hl]; exact hc'))
  rintro ⟨r, o'⟩ ⟨last, hr, hn', hl', hw'⟩
  refine ⟨last, hr, ?_, hl'.trans hl, ?_⟩
  · rw [hn', hp]; simp [derTlv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · rw [hw', hw]; simp [derTlv]

private theorem body_spec (k : high.asn1.pkix.RSAPublicKey)
    (hn : k.modulus.twos_complement.length ≤ 1025) (he : k.publicExponent.twos_complement.length ≤ 8) :
    high.asn1.pkix.RSAPublicKey.body_len k ⦃ len =>
      len.val = (derTlv 2#u8 k.modulus.twos_complement.val ++ derTlv 2#u8 k.publicExponent.twos_complement.val).length ⦄ := by
  unfold high.asn1.pkix.RSAPublicKey.body_len high.asn1.Integer.Insts.RindHighAsn1Type.encoded_len
  step with length_spec k.modulus.twos_complement.len (by scalar_tac) as ⟨n, hnv⟩
  simp only [lift, bind_ok]
  step with length_spec k.publicExponent.twos_complement.len (by scalar_tac) as ⟨e, hev⟩
  obtain ⟨hnl, hn'⟩ := space_spec 2#u8 k.modulus.twos_complement.val
  obtain ⟨hel, he'⟩ := space_spec 2#u8 k.publicExponent.twos_complement.val
  simp only [Slice.len_val] at hnv hev
  unfold Slice.length at hn he hnv hev
  have h0 := sat 0#usize n (by scalar_tac)
  rw [sat _ _ (by rw [h0]; scalar_tac), h0, hnv, hev, List.length_append, hnl, hel]
  simp

private theorem encode_spec (k : high.asn1.pkix.RSAPublicKey) (out : Slice U8)
    (hn : k.modulus.twos_complement.length ≤ 1025) (he : k.publicExponent.twos_complement.length ≤ 8)
    (hc : out.length = 1088) :
    high.asn1.Type.encode.default high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type k out 0#usize ⦃ r o =>
      Written out 0#usize (derTlv 48#u8
        (derTlv 2#u8 k.modulus.twos_complement.val ++ derTlv 2#u8 k.publicExponent.twos_complement.val)) r o ⦄ := by
  let a := derTlv 2#u8 k.modulus.twos_complement.val
  let b := derTlv 2#u8 k.publicExponent.twos_complement.val
  have ha : a.length ≤ 1029 := by
    obtain ⟨h, h'⟩ := space_spec 2#u8 k.modulus.twos_complement.val
    unfold a; rw [h]; unfold Slice.length at hn; omega
  have hb : b.length ≤ 12 := by
    obtain ⟨h, h'⟩ := space_spec 2#u8 k.publicExponent.twos_complement.val
    unfold b; rw [h]; unfold Slice.length at he; omega
  unfold high.asn1.Type.encode.default
  simp only [high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.TAG, high.asn1.Tag.SEQUENCE,
    bind_ok, high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.encode_with_tag]
  step with body_spec k hn he as ⟨len, hl⟩
  change len.val = (a ++ b).length at hl
  have hh : (48#u8 :: derLen len.val).length ≤ 4 := by unfold derLen; split_ifs <;> simp
  have hlen : len.val = a.length + b.length := by rw [hl, List.length_append]
  step with begin_spec out 0#usize 48#u8 len (by omega) (by scalar_tac) as ⟨r, o, hw⟩
  obtain ⟨start, rfl, hstart, hol, ho⟩ := hw
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with encode_integer_spec k.modulus o start (by omega) (by change start.val + a.length ≤ _; scalar_tac)
    as ⟨r, o', hw⟩
  obtain ⟨mid, rfl, hmid, hol', ho'⟩ := hw
  change mid.val = start.val + a.length at hmid
  simp only [bind_ok]
  step with encode_integer_spec k.publicExponent o' mid (by omega) (by change mid.val + b.length ≤ _; scalar_tac)
    as ⟨r, o'', hw⟩
  obtain ⟨last, rfl, hlast, hol'', ho''⟩ := hw
  change last.val = mid.val + b.length at hlast
  simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨last, rfl, ?_, hol''.trans (hol'.trans hol), ?_⟩
  · change last.val = _ + (derTlv 48#u8 (a ++ b)).length
    rw [hlast, hmid, hstart, hl]; simp only [derTlv, List.length_cons, List.length_append]; omega
  · rw [ho'', ho', ho, hl]; simp [derTlv, a, b]

private theorem to_bytes_asn1_spec {N : Usize} (p : low.posint.PosInt N) (out : Slice U8)
    (hN : p.used.val ≤ N.val) (hlen : 8 * p.used.val + 1 ≤ out.length) :
    low.posint.PosInt.to_bytes_asn1 p out ⦃ r _ => ∃ s, r = .Ok s ∧ isNeg s.val = false ∧
      beNat s.val = wordsNat (p.words.val.take p.used.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_asn1
  step as ⟨n, hn⟩
  step as ⟨req, hreq⟩
  step with get_mut_prefix_spec out req (by scalar_tac) as ⟨opt, back, buf, hopt, hbuf, _, _⟩
  simp only [hopt]
  step as ⟨s, hs⟩
  have hl : s.length = req.val := by simp [hs, hbuf]
  have hz : s.val.take 1 = [0#u8] := by
    have hne : buf.val ≠ [] := by
      intro he
      simp [Slice.length, he] at hbuf
      scalar_tac
    rw [hs, Slice.set_val_eq]
    cases hb : buf.val
    · contradiction
    · rfl
  step with to_bytes_asn1_loop_spec p.words req s { start := 0#usize, «end» := p.used } (by simp; scalar_tac)
    hl (by simpa using hN) (by simp) s ⟨hl, [], by simp, by simp; exact hl.le, by simp [beNat, leNat, wordsNat_nil]⟩
    as ⟨o, _, L, ho, hov⟩
  refine ⟨o, rfl, ?_⟩
  rw [ho, show req.val - 8 * p.used.val = 1 by scalar_tac, hz]
  exact ⟨rfl, (beNat_cons_zero _).trans hov⟩

set_option maxHeartbeats 600000 in
theorem to_pkcs1_der_spec (h : Runs) (key : high.rsa.VerifyingKey) {N E : Nat}
    (hk : KeyLoaded key N E) (he : E < 2 ^ 33) (out : Slice U8) (hl : out.length = 1088) :
    high.rsa.VerifyingKey.to_pkcs1_der key out ⦃ r out' => ∃ s, r = .Ok s ∧ s.val = encRsaPub N E ∧
      out'.length = 1088 ∧ out'.val.take s.length = s.val ⦄ := by
  have hw : key.nInt.used.val ≤ 128 := hk.1.2.1
  let e := key.e.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)
  have hel : e.length = 8 := by simp [e]
  have hev : beNat e = E := (beNat_toBEBytes key.e).trans hk.2.2.1
  have hen : isNeg e = false := by
    cases h' : e with
    | nil => rfl
    | cons x xs =>
      rw [h', List.length_cons] at hel
      rw [h'] at hev
      have hx : x = 0#u8 := by
        by_contra hx
        have hh := rind.spec.beNat_ge_of_head (t := xs) hx
        rw [hev, show xs.length = 7 by omega] at hh
        norm_num at hh he
        omega
      rw [hx]; rfl
  have hn : (derUInt N).length ≤ 1025 := by
    have hN := wordsNat_lt' (lowWords key.nInt key.nInt.used.val)
    rw [hk.2.1, lowWords_length _ (by exact hw)] at hN
    have hM : (beMin N).length ≤ 1024 := by
      rw [beMin_length_le, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
      exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))
    have := derUInt_length N
    omega
  have he' : (derUInt E).length ≤ 8 := by
    have : (beMin E).length ≤ 7 := (beMin_length_le _ _).mpr (by norm_num at he ⊢; omega)
    have := derUInt_length E
    omega
  unfold high.rsa.VerifyingKey.to_pkcs1_der
  step with new_public_spec h
  step with key_modulus_spec key hw as ⟨m, hm⟩
  subst m
  step as ⟨buf, back, hbuf, _⟩
  have hb : buf.length = 1025 := by rw [Slice.length, hbuf]; exact Array.property _
  step with to_bytes_asn1_spec key.nInt buf hw (by omega) as ⟨r, _, bytes, hr, hs, hv⟩
  simp only [hr]
  step as ⟨exp, hexp⟩
  step with integer_spec bytes hs as ⟨i, hi⟩
  step as ⟨b, hb⟩
  have hbe : b.val = e := by simp [hb, hexp, e]
  step with integer_spec b (by rw [hbe]; exact hen) as ⟨j, hj⟩
  rw [hbe, hev] at hj
  rw [hv] at hi
  change i.twos_complement.val = derUInt (wordsNat (lowWords key.nInt key.nInt.used.val)) at hi
  rw [hk.2.1] at hi
  step with encode_spec ⟨i, j⟩ out (by simpa [Slice.length, hi] using hn)
    (by simpa [Slice.length, hj] using he') hl as ⟨r, o, hw⟩
  obtain ⟨used, rfl, hu, hol, ho⟩ := hw
  simp only [hi, hj, UScalar.ofNatCore_val_eq, List.take_zero, List.nil_append] at ho
  have hfit : used.val ≤ o.length := by
    have ha := (space_spec 2#u8 (derUInt N))
    have hb' := (space_spec 2#u8 (derUInt E))
    have hc := space_spec 48#u8 (derTlv 2#u8 (derUInt N) ++ derTlv 2#u8 (derUInt E))
    simp only [hi, hj] at hu
    rw [hu, hol, hl, hc.1]
    rw [List.length_append, ha.1, hb'.1] at *
    scalar_tac
  step as ⟨s, hsl, hsv⟩
  refine ⟨s, rfl, ?_, hol.trans hl, ?_⟩
  · simpa [hsl, List.slice, encRsaPub] using ho
  · simp [hsl, List.slice]

/-- The encoding of a loaded key fits the public-key buffer. -/
theorem pkcs1_der_fits (h : Runs) {key : high.rsa.VerifyingKey} {N E : Nat}
    (hk : KeyLoaded key N E) (he : E < 2 ^ 33) :
    high.rsa.VerifyingKey.to_pkcs1_der key (Array.repeat 1088#usize 0#u8).to_slice ⦃ r _ =>
      ∃ s, r = .Ok s ∧ s.val = encRsaPub N E ∧ s.length ≤ 1088 ⦄ := by
  apply WP.spec_mono (to_pkcs1_der_spec h key hk he _ (by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1088#usize 0#u8).property))
  rintro ⟨r, out⟩ ⟨s, rfl, hs, hl, ht⟩
  refine ⟨s, rfl, hs, ?_⟩
  have h := congrArg List.length ht
  rw [List.length_take] at h
  unfold Slice.length at *
  omega

end rsaDer
end rind.x86_64
