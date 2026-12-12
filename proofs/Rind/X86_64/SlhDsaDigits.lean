module
public import Rind.X86_64.Funs
public import Rind.SlhDsaWots
import Rind.Bytes
public section

/-! FIPS 205 integer decoding and WOTS+ chain lengths. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaDigits

private theorem toInt_beNat (bytes : List U8) : toInt (bytes.map (·.bv)) = rind.spec.beNat bytes := by
  induction bytes using List.reverseRecOn with
  | nil => rfl
  | append_singleton bytes b ih =>
    simp only [List.map_append, List.map_singleton]
    rw [toInt, List.foldl_append, ← toInt, ih, rind.spec.beNat_append]
    simp [rind.spec.beNat, rind.spec.leNat, Nat.mul_comm]

private theorem to_int_loop_spec (bytes : Slice U8) (hmax : bytes.length ≤ 8)
    (iter : core.ops.range.Range Usize) (v : U64)
    (he : iter.end.val = bytes.length) (hi : iter.start.val ≤ bytes.length)
    (hv : v.val = toInt ((bytes.val.take iter.start.val).map (·.bv))) :
    mid.slhdsa.to_int_loop iter bytes v ⦃ out => out.val = toInt (bytes.val.map (·.bv)) ⦄ := by
  unfold mid.slhdsa.to_int_loop
  apply loop.spec_decr_nat (fun x => bytes.length - x.1.start.val)
    (fun x => x.1.end.val = bytes.length ∧ x.1.start.val ≤ bytes.length ∧
      x.2.val = toInt ((bytes.val.take x.1.start.val).map (·.bv)))
  · rintro ⟨it, total⟩ ⟨he', hi', hv'⟩
    simp only at he' hi' hv' ⊢
    unfold mid.slhdsa.to_int_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hs, hEnd⟩
      subst o
      step*
      have hi' : it.start.val < bytes.val.length := by
        simpa [he', Slice.length] using hlt
      have hvb : total.val < 2 ^ 56 := by
        rw [hv']
        calc
          toInt ((bytes.val.take it.start.val).map (·.bv)) < 256 ^ it.start.val := by
            rw [toInt_beNat]
            simpa [Nat.min_eq_left hi'.le] using rind.spec.beNat_lt (bytes.val.take it.start.val)
          _ ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ 56 := by norm_num
      have hb : i2.val < 256 := i2.hBounds
      have hor : (i1 ||| core.convert.num.FromU64U8.from i2).val = total.val * 256 + i2.val := by
        rw [UScalar.val_or, i1_post, core.convert.num.FromU64U8.from_val_eq,
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
          show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.shiftLeft_eq,
          ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      rw [hor, hv', hs, List.take_succ_eq_append_getElem hi', List.map_append, i2_post]
      simp [toInt, Nat.mul_comm]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = bytes.length := by omega
      simp [hv', hEq, Slice.length]
  · exact ⟨he, hi, hv⟩

/-- The digest's tree and leaf bytes give FIPS 205's big-endian integer. -/
theorem to_int_spec (bytes : Slice U8) (hmax : bytes.length ≤ 8) :
    mid.slhdsa.to_int bytes ⦃ out => out.val = toInt (bytes.val.map (·.bv)) ⦄ := by
  unfold mid.slhdsa.to_int
  exact to_int_loop_spec bytes hmax _ _ (by simp) (by simp) (by simp [toInt])

private def digits (message : Slice U8) (i : Nat) : List Nat :=
  ((message.val.take i).map (·.bv)).flatMap nibbles

private def checksum (ds : List Nat) (acc : Nat := 0) : Nat :=
  ds.foldl (fun c d => c + (15 - d)) acc

private theorem checksum_le (xs : List Byte) (c : Nat) :
    checksum (xs.flatMap nibbles) c ≤ c + 30 * xs.length := by
  induction xs generalizing c with
  | nil => simp [checksum]
  | cons x xs ih =>
    simp only [List.flatMap_cons, nibbles, List.cons_append, List.nil_append, checksum, List.foldl_cons,
      List.length_cons]
    have h := ih (c + (15 - x.toNat / 16) + (15 - x.toNat % 16))
    unfold checksum at h
    omega

private theorem complement_val (x : U8) (hx : x.val < 16) : (x ^^^ 15#u8).val = 15 - x.val := by
  rw [UScalar.val_xor, show (15#u8 : U8).val = 15 from rfl]
  have h : ∀ v < 16, v ^^^ 15 = 15 - v := by decide
  exact h _ hx

private theorem take_set_succ {α : Type} (xs : List α) (i : Nat) (x : α) (hi : i < xs.length) :
    (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.take_set_of_le (by omega),
    List.getElem_set_self]

private theorem digits_succ (message : Slice U8) (i : Nat) (hi : i < message.val.length) :
    digits message (i + 1) = digits message i ++ nibbles message.val[i].bv := by
  simp only [digits, List.take_succ_eq_append_getElem hi, List.map_append, List.flatMap_append,
    List.map_singleton, List.flatMap_singleton]

private theorem chain_lengths_loop_spec (message : Slice U8) (n : Usize) (hn : n.val ≤ 32)
    (hlen : n.val ≤ message.length) (iter : core.ops.range.Range Usize) (out : Array U8 67#usize) (s : U32)
    (he : iter.end = n) (hi : iter.start.val ≤ n.val)
    (hd : (out.val.take (2 * iter.start.val)).map (·.val) = digits message iter.start.val)
    (hs : s.val = checksum (digits message iter.start.val)) :
    mid.slhdsa.chain_lengths_loop iter message out s ⦃ r =>
      (r.1.val.take (2 * n.val)).map (·.val) = digits message n.val ∧
      r.2.val = checksum (digits message n.val) ⦄ := by
  unfold mid.slhdsa.chain_lengths_loop
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧
      (x.2.1.val.take (2 * x.1.start.val)).map (·.val) = digits message x.1.start.val ∧
      x.2.2.val = checksum (digits message x.1.start.val))
  · rintro ⟨it, cur, sum⟩ ⟨he', hi', hd', hs'⟩
    simp only at he' hi' hd' hs' ⊢
    unfold mid.slhdsa.chain_lengths_loop.body
    have hEnd : it.end.val = n.val := congrArg (·.val) he'
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hstart, hend⟩
      subst o
      have hidx : it.start.val < message.val.length := by
        change n.val ≤ message.val.length at hlen
        omega
      have hsum : sum.val ≤ 30 * it.start.val := by
        rw [hs']
        simpa [digits, Nat.min_eq_left hidx.le] using
          checksum_le ((message.val.take it.start.val).map (·.bv)) 0
      step as ⟨byte, hbyte⟩
      step as ⟨high, hhigh, _⟩
      step as ⟨low, hlow, _⟩
      have hhigh' : high.val = byte.val / 16 := by
        simpa [Nat.shiftRight_eq_div_pow] using hhigh
      have hlow' : low.val = byte.val % 16 := by
        rw [hlow, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hb : byte.val < 256 := byte.hBounds
      have hhx := complement_val high (by omega)
      have hlx := complement_val low (by omega)
      step as ⟨first, hfirst⟩
      step as ⟨part, hpart⟩
      step as ⟨second, hsecond⟩
      step as ⟨full, hfull⟩
      simp only [lift, bind_ok]
      have highComplement : (core.convert.num.FromU32U8.from (high ^^^ 15#u8)).val = 15 - high.val := by
        rw [core.convert.num.FromU32U8.from_val_eq, hhx]
      have lowComplement : (core.convert.num.FromU32U8.from (low ^^^ 15#u8)).val = 15 - low.val := by
        rw [core.convert.num.FromU32U8.from_val_eq, hlx]
      step as ⟨contrib, hcontrib⟩ <;> try (simp only [highComplement, lowComplement]; scalar_tac)
      have hcontrib' : contrib.val = (15 - high.val) + (15 - low.val) := by
        rw [hcontrib, highComplement, lowComplement]
      have hcontribBound : contrib.val ≤ 30 := by omega
      step as ⟨total, htotal⟩
      refine ⟨hend.trans he', by omega, ?_, ?_, by omega⟩
      · have hfirstBound : first.val < cur.val.length := by simp; omega
        have hsecondBound : second.val < (cur.val.set first.val high).length := by simp; omega
        rw [hstart, hfull, hpart, Array.set_val_eq, Array.set_val_eq,
          show 2 * (it.start.val + 1) = second.val + 1 by omega,
          take_set_succ _ _ _ hsecondBound, hsecond, take_set_succ _ _ _ hfirstBound, hfirst,
          List.map_append, List.map_append, hd', digits_succ _ _ hidx]
        simp [nibbles, ← hbyte, hhigh', hlow', List.append_assoc]
      · rw [hstart, digits_succ _ _ hidx, htotal, hcontrib', hs']
        simp [checksum, nibbles, ← hbyte, hhigh', hlow', Nat.add_assoc]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = n.val := by omega
      simpa [hEq] using And.intro hd' hs'
  · exact ⟨he, hi, hd, hs⟩

private theorem checksumDigit (x : U32) :
    ((UScalar.cast .U8 x) &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    UScalar.cast_val_eq]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- The populated prefix contains FIPS 205's WOTS+ message and checksum digits. -/
theorem chain_lengths_spec {Self Pub Sec : Type}
    (params : mid.slhdsa.Params Self Pub Sec) (P : Params) (n : Usize)
    (hn : params.N = ok n) (hwidth : n.val = P.n)
    (hwidths : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (message : Slice U8) (hmsg : P.n ≤ message.length) :
    mid.slhdsa.chain_lengths params message ⦃ r =>
      ((r.val.take (2 * P.n + 3)).map (·.val)) = wotsMsg P (message.val.map (·.bv)) ⦄ := by
  have hnMax : n.val ≤ 32 := by omega
  have hnMessage : n.val ≤ message.length := by omega
  have hlen : P.n ≤ (message.val.map (·.bv)).length := by simpa [Slice.length] using hmsg
  unfold mid.slhdsa.chain_lengths
  simp only [hn, bind_ok]
  step with chain_lengths_loop_spec message n hnMax hnMessage
    { start := 0#usize, «end» := n } (Array.repeat 67#usize 0#u8) 0#u32 rfl (by simp)
    (by simp [digits]) (by simp [digits, checksum]) as ⟨arr, sum, hprefix, hsum⟩
  step as ⟨first, hfirst⟩
  step as ⟨upper, hupper, _⟩
  simp only [lift, bind_ok]
  step as ⟨a, ha⟩
  step as ⟨middle, hmiddle, _⟩
  step as ⟨second, hsecond⟩
  step as ⟨b, hb⟩
  step as ⟨third, hthird⟩
  step as ⟨c, hc⟩
  have hi : first.val < arr.val.length := by simp; omega
  have hj : second.val < a.val.length := by simp; omega
  have hk : third.val < b.val.length := by simp; omega
  rw [show 2 * P.n + 3 = third.val + 1 by omega,
    hc, Array.set_val_eq, take_set_succ _ _ _ hk,
    show third.val = second.val + 1 by omega,
    hb, Array.set_val_eq, take_set_succ _ _ _ hj,
    hsecond, ha, Array.set_val_eq, take_set_succ _ _ _ hi,
    hfirst, List.map_append, List.map_append, List.map_append, hprefix,
    List.map_singleton, List.map_singleton, List.map_singleton,
    checksumDigit, checksumDigit, checksumDigit, hupper, hmiddle,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsum,
    wotsMsg_nibbles P _ hlen (checksum_width P hwidths)]
  simp [digits, checksum, hwidth, List.append_assoc]

end rind.x86_64.SlhDsaDigits
