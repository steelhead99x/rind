module
public import Rind.X86_64.RsaBytes
-- BEGIN x86_64
public import Rind.X86_64.VgRsa
-- END x86_64
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA's public operation on AVX-512 IFMA

On a CPU whose AVX-512 IFMA check passes, `RsaPublicKey::public_op` runs
pyca/verified-garbage's public operation for 2048-, 3072-, and 4096-bit
moduli with `e = 65537`, through `public_ifma`, which `VgRsa.lean`'s axiom
states, and `public_op_bytes` runs it on the signature's bytes directly.
This proves their glue: the key's block of precomputed words, the
exponent's bytes, and the input's and the result's bytes or words.

The `-- portable:` lines and the sections marked as this target's alone are
kept for the portable backend's copy, which `admin/prove` no longer writes
while that proof is parked (quest/m1/rsa-verify-portable-four-product.md):
its `public_op` has no IFMA path, and its `public_op_spec` takes no
`IfmaCheckReturns`.
-/

namespace rind.x86_64

-- BEGIN x86_64
/-! ## `VG.Spec.Rsa`'s encodings, as rind's -/

theorem vg_os2ip_map_bv (l : List U8) : VG.Spec.Rsa.os2ip (l.map (·.bv)) = beNat l :=
  os2ip_bv l

theorem vg_i2osp_length (x k : Nat) : (VG.Spec.Rsa.i2osp x k).length = k := by
  simp [VG.Spec.Rsa.i2osp]

theorem vg_i2osp_succ (x k : Nat) :
    VG.Spec.Rsa.i2osp x (k + 1) = VG.Spec.Rsa.i2osp (x / 256) k ++ [BitVec.ofNat 8 x] := by
  simp only [VG.Spec.Rsa.i2osp, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    congr 3
    omega
  · simp

theorem vg_os2ip_append_one (l : List VG.Byte) (b : VG.Byte) :
    VG.Spec.Rsa.os2ip (l ++ [b]) = 256 * VG.Spec.Rsa.os2ip l + b.toNat := by
  simp [VG.Spec.Rsa.os2ip, List.foldl_append]

/-- I2OSP then OS2IP gives back a number below `256^k`. -/
theorem vg_os2ip_i2osp (x k : Nat) (h : x < 256 ^ k) : VG.Spec.Rsa.os2ip (VG.Spec.Rsa.i2osp x k) = x := by
  induction k generalizing x with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rw [vg_i2osp_succ, vg_os2ip_append_one, ih _ (by rw [pow_succ] at h; omega)]
    simp only [BitVec.toNat_ofNat]
    omega

theorem vg_powMod (a e m : Nat) : VG.Spec.Rsa.powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [VG.Spec.Rsa.powMod]
    split
    · subst_vars; simp
    · rename_i he
      simp only
      rw [ih _ (by omega)]
      have hsplit : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      split
      · rename_i h2
        rw [hsplit, h2, pow_zero, mul_one, ← Nat.mul_mod]
      · rename_i h2
        have h1 : e % 2 = 1 := by omega
        rw [hsplit, h1, pow_one, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2))]
        simp [Nat.mul_mod]

/-- `toWords` reads back the words of `wordsNat`. -/
theorem vg_toWords_wordsNat (l : List U64) : VG.Spec.Rsa.toWords (wordsNat l) l.length = l.map (·.bv) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [VG.Spec.Rsa.toWords, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [wordsNat_cons]; apply BitVec.eq_of_toNat_eq
      simp [UScalar.bv_toNat, Nat.add_mul_mod_self_left]
    · rw [← ih]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, wordsNat_cons]
      congr 1
      rw [show 64 * (i + 1) = 64 + 64 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by simpa using a.hBounds), Nat.zero_add]
-- END x86_64

/-! ## `to_bytes_fixed` and `from_secret_bytes` -/

/-- Word `q` of `l` is `wordsNat l`'s digit `q` in base `2^64`. -/
theorem word_val (l : List U64) (q : Nat) (hq : q < l.length) :
    l[q]!.val = wordsNat l / 2 ^ (64 * q) % 2 ^ 64 := by
  have h := wordsNat_take_drop l q
  have hlen : (l.take q).length = q := by simp; omega
  rw [hlen, List.drop_eq_getElem_cons hq, wordsNat_cons] at h
  have hA := wordsNat_lt' (l.take q)
  rw [hlen] at hA
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa using l[q].hBounds)]
  simp [getElem!_pos l q hq]

/-- Byte `r` of digit `q` in base `2^64` is digit `8q + r` in base 256. -/
theorem byte_of_word (X q r : Nat) (hr : r < 8) :
    X / 2 ^ (64 * q) % 2 ^ 64 / 2 ^ (8 * r) % 256 = X / 256 ^ (8 * q + r) % 256 := by
  rw [show (2 : Nat) ^ 64 = 2 ^ (8 * r) * 2 ^ (64 - 8 * r) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)),
    Nat.div_div_eq_div_mul, ← pow_add, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
  congr 3
  ring

/-- `to_bytes_fixed`'s loop, with the low `i` bytes written at the back of
`out`. -/
theorem to_bytes_fixed_loop_spec {N : Usize} (self : low.posint.PosInt N) (out0 : Slice U8) (len : Usize)
    (hN : len.val ≤ 8 * N.val) (iter : core.ops.range.Range Usize)
    (hend : iter.end = len) (hstart : iter.start.val ≤ len.val) (out : Slice U8)
    (hinv : out.length = len.val ∧ out.val.take (len.val - iter.start.val) = out0.val.take (len.val - iter.start.val) ∧
      beNat (out.val.drop (len.val - iter.start.val)) = wordsNat self.words.val % 256 ^ iter.start.val) :
    low.posint.PosInt.to_bytes_fixed_loop iter self out len ⦃ o =>
      o.length = len.val ∧ beNat o.val = wordsNat self.words.val % 256 ^ len.val ⦄ := by
  unfold low.posint.PosInt.to_bytes_fixed_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × low.posint.PosInt N × Slice U8 => x.1.end = len ∧
      x.1.start.val ≤ len.val ∧ x.2.1 = self ∧ x.2.2.length = len.val ∧
      x.2.2.val.take (len.val - x.1.start.val) = out0.val.take (len.val - x.1.start.val) ∧
      beNat (x.2.2.val.drop (len.val - x.1.start.val)) = wordsNat self.words.val % 256 ^ x.1.start.val)
  · rintro ⟨it, s0, o⟩ ⟨he, hs, rfl, hol, hot, hov⟩
    simp only at he hs hol hot hov
    unfold low.posint.PosInt.to_bytes_fixed_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have hev : it.end.val = len.val := by rw [he]
      have : it.start.val = len.val := by
        split at hop
        · simp at hop
        · omega
      rw [this, Nat.sub_self, List.drop_zero] at hov
      simp only [WP.spec_ok]
      exact ⟨hol, hov⟩
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have hev : it.end.val = len.val := by rw [he]
      have hwl : s0.words.val.length = N.val := by simp
      step as ⟨i1, hi1⟩
      have hi1N : i1 < N := by scalar_tac
      rw [ite_eq_left hi1N]
      step*
      have hj : i6.val = len.val - (it.start.val + 1) := by omega
      have hoL : o.val.length = len.val := hol
      have hsv : s.val = o.val.set i6.val i7 := by rw [s_post]; simp
      have hbyte : i7.val = wordsNat s0.words.val / 256 ^ it.start.val % 256 := by
        rw [i7_post, UScalar.cast_val_eq, i4_post, x_post, Nat.shiftRight_eq_div_pow, i3_post, i2_post]
        have hw := word_val s0.words.val i1.val (by scalar_tac)
        rw [getElem!_pos _ _ (by scalar_tac)] at hw
        rw [hw, hi1]
        simp only [UScalarTy.U8_numBits_eq]
        rw [show (2 : Nat) ^ 8 = 256 by norm_num, byte_of_word _ _ _ (Nat.mod_lt _ (by norm_num)),
          Nat.div_add_mod]
      have hdrop : (o.val.set i6.val i7).drop i6.val = i7 :: o.val.drop (i6.val + 1) := by
        rw [List.drop_set, ite_eq_right (lt_irrefl _), Nat.sub_self, List.drop_eq_getElem_cons (by omega)]
        rfl
      have h1e : iter1.end.val = it.end.val := by rw [hend1]
      refine ⟨by rw [hend1, he], by omega, ?_, ?_, ?_, by omega⟩
      · show s.val.length = _
        rw [hsv, List.length_set, hoL]
      · rw [hst, ← hj, hsv, List.take_set_of_le (le_refl _)]
        have := congrArg (List.take i6.val) hot
        simp only [List.take_take] at this
        rwa [Nat.min_eq_left (by omega)] at this
      · rw [hst, ← hj, hsv, hdrop, show i7 :: o.val.drop (i6.val + 1) = [i7] ++ o.val.drop (i6.val + 1) from rfl,
          beNat_append, show i6.val + 1 = len.val - it.start.val by omega, hov, List.length_drop, hoL,
          show len.val - (len.val - it.start.val) = it.start.val by omega, Nat.mod_pow_succ]
        simp only [beNat, leNat, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, Nat.ofDigits_singleton]
        rw [hbyte]
        ring
  · exact ⟨hend, hstart, rfl, hinv⟩


/-- `to_bytes_fixed` writes the low `out.length` bytes of the value,
big-endian, for an `out` no wider than the value's words. -/
theorem to_bytes_fixed_spec {N : Usize} (self : low.posint.PosInt N) (out : Slice U8)
    (hN : out.length ≤ 8 * N.val) :
    low.posint.PosInt.to_bytes_fixed self out ⦃ o =>
      o.length = out.length ∧ beNat o.val = wordsNat self.words.val % 256 ^ out.length ⦄ := by
  unfold low.posint.PosInt.to_bytes_fixed
  exact to_bytes_fixed_loop_spec self out out.len hN _ rfl (by simp) out
    ⟨rfl, rfl, by simp [beNat, leNat, Nat.mod_one]⟩

-- BEGIN x86_64
/-- Setting word `q` adds its change, at its place. -/
theorem wordsNat_set (l : List U64) (q : Nat) (v : U64) (hq : q < l.length) :
    wordsNat (l.set q v) + l[q].val * 2 ^ (64 * q) = wordsNat l + v.val * 2 ^ (64 * q) := by
  have hs : l.set q v = l.take q ++ v :: l.drop (q + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hq]
  have hl : l = l.take q ++ l[q] :: l.drop (q + 1) := by
    conv_lhs => rw [← List.take_append_drop q l, List.drop_eq_getElem_cons hq]
  have hlen : (l.take q).length = q := by simp; omega
  conv_rhs => rw [hl]
  rw [hs, wordsNat_append, wordsNat_append, wordsNat_cons, wordsNat_cons, hlen]
  ring

set_option maxHeartbeats 1000000 in
/-- `from_secret_bytes`'s loop, with the low `i` bytes read: the words hold
the number they encode. -/
theorem from_secret_bytes_loop2_spec {N : Usize} (bytes : Slice U8) (len : Usize) (hlen : bytes.length = len.val)
    (hN : len.val ≤ 8 * N.val) (iter : core.ops.range.Range Usize) (hend : iter.end = len)
    (hstart : iter.start.val ≤ len.val) (r : low.posint.PosInt N)
    (hinv : wordsNat r.words.val = beNat (bytes.val.drop (len.val - iter.start.val))) :
    low.posint.PosInt.from_secret_bytes_loop2 iter bytes r len ⦃ o =>
      o.used = r.used ∧ wordsNat o.words.val = beNat bytes.val ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes_loop2
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × low.posint.PosInt N => x.1.end = len ∧
      x.1.start.val ≤ len.val ∧ x.2.used = r.used ∧
      wordsNat x.2.words.val = beNat (bytes.val.drop (len.val - x.1.start.val)))
  · rintro ⟨it, r1⟩ ⟨he, hs, hu, hv⟩
    simp only at he hs hu hv
    have hev : it.end.val = len.val := by rw [he]
    unfold low.posint.PosInt.from_secret_bytes_loop2.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = len.val := by
        split at hop
        · simp at hop
        · omega
      rw [this, Nat.sub_self, List.drop_zero] at hv
      simp only [WP.spec_ok]
      exact ⟨hu, hv⟩
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have hwl : r1.words.val.length = N.val := by simp
      have h1e : iter1.end.val = it.end.val := by rw [hend1]
      step*
      have hbl : bytes.val.length = len.val := hlen
      set st := it.start.val with hstv
      set V := wordsNat r1.words.val
      have hVlt : V < 2 ^ (64 * (st / 8) + 8 * (st % 8)) := by
        have := beNat_lt (bytes.val.drop (len.val - st))
        rw [List.length_drop, hbl, show len.val - (len.val - st) = st by omega,
          show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul] at this
        rw [show 64 * (st / 8) + 8 * (st % 8) = 8 * st by omega, hv]; exact this
      have hblt : bytes.val[i2.val].val < 2 ^ 8 := by have := (bytes.val[i2.val]).hBounds; simpa using this
      have hb : i4.val = bytes.val[i2.val].val := by
        rw [i4_post, i3_post, UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have := hblt
        simp only [UScalarTy.U64_numBits_eq]
        omega
      have hi7 : i7.val = bytes.val[i2.val].val * 2 ^ (8 * (st % 8)) := by
        rw [i7_post, Nat.shiftLeft_eq, hb, i6_post, i5_post]
        apply Nat.mod_eq_of_lt
        calc bytes.val[i2.val].val * 2 ^ (8 * (st % 8)) < 2 ^ 8 * 2 ^ (8 * (st % 8)) :=
              Nat.mul_lt_mul_of_pos_right hblt (by positivity)
          _ = 2 ^ (8 + 8 * (st % 8)) := by rw [← pow_add]
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ U64.size := by simp [U64.size, U64.numBits]
      have hi9 : i9.val = V / 2 ^ (64 * (st / 8)) := by
        have hw := word_val r1.words.val i8.val (by scalar_tac)
        rw [getElem!_pos _ _ (by scalar_tac)] at hw
        rw [i9_post, hw, i8_post]
        apply Nat.mod_eq_of_lt
        calc V / 2 ^ (64 * (st / 8)) < 2 ^ (8 * (st % 8)) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [Nat.add_comm]
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hi9lt : i9.val < 2 ^ (8 * (st % 8)) := by
        rw [hi9, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [Nat.add_comm]
      have hi10 : i10.val = i9.val + bytes.val[i2.val].val * 2 ^ (8 * (st % 8)) := by
        rw [i10_post, UScalar.val_or, hi7, ← Nat.shiftLeft_eq, Nat.lor_comm,
          ← Nat.shiftLeft_add_eq_or_of_lt hi9lt, Nat.add_comm]
      have hset := wordsNat_set r1.words.val i8.val i10 (by scalar_tac)
      have ha : wordsNat a.val = V + bytes.val[i2.val].val * 256 ^ st := by
        rw [a_post]
        simp only [Std.Array.set_val_eq]
        have h9 : (r1.words.val)[i8.val]'(by scalar_tac) = i9 := by rw [i9_post]
        rw [h9, hi10, i8_post] at hset
        have hp : (256 : Nat) ^ st = 2 ^ (8 * (st % 8)) * 2 ^ (64 * (st / 8)) := by
          rw [← pow_add, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega
        rw [hp, ← Nat.mul_assoc]
        rw [Nat.add_mul] at hset
        rw [i8_post]
        show _ = wordsNat r1.words.val + _
        omega
      refine ⟨by rw [hend1, he], by omega, hu, ?_, by omega⟩
      have hd : bytes.val.drop i2.val = bytes.val[i2.val] :: bytes.val.drop (i2.val + 1) :=
        List.drop_eq_getElem_cons _
      have hdrop : bytes.val.drop (len.val - iter1.start.val) =
          [bytes.val[i2.val]] ++ bytes.val.drop (len.val - st) := by
        rw [show len.val - iter1.start.val = i2.val by omega, hd, show i2.val + 1 = len.val - st by omega]
        rfl
      have hdl : (bytes.val.drop (len.val - st)).length = st := by
        rw [List.length_drop, hbl]; omega
      rw [ha, hv, hdrop, beNat_append, hdl]
      simp only [beNat, leNat, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, Nat.ofDigits_singleton]
      ring
  · exact ⟨hend, hstart, rfl, hinv⟩

/-- `from_secret_bytes` reads big-endian bytes no wider than its words as the
number they encode, in `⌈len / 8⌉` words. -/
theorem from_secret_bytes_spec (bytes : Slice U8) (hN : bytes.length ≤ 1024) :
    low.posint.PosInt.from_secret_bytes 128#usize bytes ⦃ r => ∃ p, r = .Ok p ∧
      p.used.val = (bytes.length + 7) / 8 ∧ wordsNat p.words.val = beNat bytes.val ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes low.posint.PosInt.zero
  step as ⟨i1, hi1⟩
  have hbl : bytes.length = bytes.val.length := rfl
  have hle : ¬ (Slice.len bytes > i1) := by
    intro h; have : (Slice.len bytes).val > i1.val := h; simp at this; omega
  simp only [hle, ↓reduceIte]
  step with from_secret_bytes_loop2_spec bytes (Slice.len bytes) (by simp) (by simp; omega)
    { start := 0#usize, «end» := Slice.len bytes } rfl (by simp)
    { words := Array.repeat 128#usize 0#u64, used := 0#usize }
    (by rw [Array.repeat_val, wordsNat_replicate_zero]; simp [beNat, leNat]) as ⟨r1, hu, hv⟩
  unfold core.num.Usize.div_ceil
  simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_, hv⟩
  rw [UScalar.ofNatCore_val_eq]
  simp
-- END x86_64

/-- The modulus's length in bytes is RFC 8017's `k`. -/
theorem modulus_len_bytes_spec (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key) :
    mid.rsa_pub.RsaPublicKey.modulus_len_bytes key ⦃ r =>
      r.val = octetLen (wordsNat (lowWords key.nInt key.nInt.used)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := hinv
  unfold mid.rsa_pub.RsaPublicKey.modulus_len_bytes
  step with div_ceil_spec key.bits 8#usize (by decide) as ⟨r, hr⟩
  rw [hr, hb, octetLen]
  rfl

/-- `k` bytes hold any number below the modulus. -/
theorem lt_octetLen (N x : Nat) (hx : x < N) : x < 256 ^ octetLen N := by
  calc x < N := hx
    _ < 2 ^ N.size := Nat.lt_size_self N
    _ ≤ 2 ^ (8 * octetLen N) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
    _ = 256 ^ octetLen N := by rw [pow_mul]; norm_num

-- BEGIN x86_64
/-- `RsaIfma::check`'s CPU check returns, whichever features it finds. -/
def IfmaCheckReturns : Prop := ∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = ok t

/-- `RsaIfma::check` returns a token only for the exponent 65537 and a
256-, 384-, or 512-byte modulus, on a CPU whose check returns. -/
theorem rsa_ifma_check_spec (k : Usize) (e : U64) (hcpu : IfmaCheckReturns) :
    low.x86_64.rsa_ifma.RsaIfma.check k e ⦃ o => o.isSome → e.val = 65537 ∧
      (k.val = 256 ∨ k.val = 384 ∨ k.val = 512) ⦄ := by
  obtain ⟨t, ht⟩ := hcpu
  unfold low.x86_64.rsa_ifma.RsaIfma.check
  split
  · simp
  · rename_i he
    have he' : e.val = 65537 := by simpa using he
    split <;> (cases t <;> simp_all [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual])

/-- `public_ifma` writes `x^65537 mod n` to the `k`-byte `out` for a
`k`-byte `x` below a 2048-, 3072-, or 4096-bit modulus, by
pyca/verified-garbage's public operation, or refuses an `x` not below it. -/
theorem public_ifma_spec (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key)
    (ifma : low.x86_64.rsa_ifma.RsaIfma)
    (hk : octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 256 ∨
      octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 384 ∨
      octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 512)
    (out x : Slice U8) (hout : out.length = octetLen (wordsNat (lowWords key.nInt key.nInt.used)))
    (hx : x.length = out.length) :
    mid.rsa_pub.RsaPublicKey.public_ifma key ifma out x ⦃ r => r.2.length = out.length ∧ match r.1 with
      | .Ok () => beNat x.val < wordsNat (lowWords key.nInt key.nInt.used) ∧
          beNat r.2.val = beNat x.val ^ 65537 % wordsNat (lowWords key.nInt key.nInt.used)
      | .Err _ => wordsNat (lowWords key.nInt key.nInt.used) ≤ beNat x.val ⦄ := by
  obtain ⟨hk2, hku, hodd, -, hmont, -, -, hs1, hs2, htop, -⟩ := hinv
  have hwk : key.wU.val ≤ 128 := hku
  have hwu : key.nInt.used.val = key.wU.val := rfl
  have hn := lowWords_blockInt key 0 hwk (by omega)
  have hm := lowWords_blockInt key key.wU.val hwk (by omega)
  -- The modulus `N` of `w` words and `k` bytes.
  generalize hN : wordsNat (lowWords key.nInt key.nInt.used) = N at *
  generalize hK : out.length = K at *
  have hNw : N < 2 ^ (64 * key.wU.val) := by
    have := wordsNat_lt' (lowWords key.nInt key.nInt.used); rwa [lowWords_length _ hku, hN] at this
  have hsz1 := Nat.size_le.mpr hNw
  have hsz2 := Nat.lt_size.mpr htop
  have hw : (K + 7) / 8 = key.wU.val := by rw [hout, octetLen]; exact (by omega)
  have hNk : N < 256 ^ K := by
    rw [hout]
    calc N < 2 ^ N.size := Nat.lt_size_self N
      _ ≤ 2 ^ (8 * octetLen N) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ = 256 ^ octetLen N := by rw [pow_mul]; norm_num
  unfold mid.rsa_pub.RsaPublicKey.public_ifma
  step with key_words_spec key as ⟨w, hw'⟩
  subst hw'
  step as ⟨i1, hi1⟩
  step as ⟨s, s_post, s_post1⟩
  simp only [lift, bind_ok]
  -- The block's first `2w` words: `N`'s, then `R² mod N`'s.
  have hs : s.val = lowWords key.nInt key.nInt.used ++ lowWords key.mInt key.nInt.used := by
    have hn' : lowWords key.nInt key.nInt.used = key.pre.val.take key.wU.val := by
      rw [List.drop_zero] at hn; exact hn
    have hm' : lowWords key.mInt key.nInt.used = (key.pre.val.drop key.wU.val).take key.wU.val := hm
    rw [s_post, hn', hm', Array.val_to_slice, List.slice, Nat.sub_zero, List.drop_zero, hi1, two_mul,
      List.take_add]
  have hsl : s.length = 2 * key.wU.val := by
    rw [Slice.length, hs, List.length_append, lowWords_length _ hku, lowWords_length _ hku]; omega
  have he1v : (Array.to_slice mid.rsa_pub.RsaPublicKey.public_ifma.E).val.map (·.bv) = [1#8, 0#8, 1#8] := by
    simp [mid.rsa_pub.RsaPublicKey.public_ifma.E, Array.val_to_slice]
  have he1l : (Array.to_slice mid.rsa_pub.RsaPublicKey.public_ifma.E).length = 3 := by
    have := congrArg List.length he1v; simpa using this
  have hk8 : VG.Spec.Rsa.lenValid out.length := by
    unfold VG.Spec.Rsa.lenValid; rcases hk with h | h | h <;> omega
  have hpre : s.length = VG.Spec.Rsa.precomputedWords out.length := by
    unfold VG.Spec.Rsa.precomputedWords VG.Spec.Rsa.modulusWords
    rw [hsl, hK]; omega
  have hmv : VG.Spec.Rsa.modulusValid N K = true := by
    simp only [VG.Spec.Rsa.modulusValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨hodd, Nat.lt_size.mp (by omega)⟩, Nat.size_le.mp hs2⟩, ?_⟩
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
    exact Nat.lt_size.mp (by rw [hout]; unfold octetLen; omega)
  have hpc : VG.Spec.Rsa.publicPrecompute (VG.Spec.Rsa.i2osp N K) = some (s.val.map (·.bv)) := by
    unfold VG.Spec.Rsa.publicPrecompute
    simp only [vg_os2ip_i2osp N K hNk, vg_i2osp_length, hmv, ↓reduceIte, Option.some.injEq]
    rw [show VG.Spec.Rsa.modulusWords K = key.wU.val by unfold VG.Spec.Rsa.modulusWords; omega,
      hs, List.map_append, ← vg_toWords_wordsNat (lowWords key.nInt key.nInt.used),
      ← vg_toWords_wordsNat (lowWords key.mInt key.nInt.used), lowWords_length _ hku,
      lowWords_length _ hku, hN, hmont]
    rfl
  have hpo : VG.Spec.Rsa.publicOpChecked (VG.Spec.Rsa.i2osp N K)
      ((Array.to_slice mid.rsa_pub.RsaPublicKey.public_ifma.E).val.map (·.bv)) (x.val.map (·.bv)) =
      if beNat x.val < N then some (VG.Spec.Rsa.i2osp (beNat x.val ^ 65537 % N) K) else none := by
    have he65537 : VG.Spec.Rsa.os2ip [1#8, 0#8, 1#8] = 65537 := by decide
    simp only [VG.Spec.Rsa.publicOpChecked, VG.Spec.Rsa.publicOp, VG.Spec.Rsa.encrypt, he1v, he65537,
      show VG.Spec.Rsa.exponentValid 65537 = true by decide, ↓reduceIte, vg_os2ip_i2osp N K hNk,
      vg_i2osp_length, hmv, vg_os2ip_map_bv, vg_powMod]
    split <;> simp
  step with rsa_ifma_public_spec ifma out s (Array.to_slice mid.rsa_pub.RsaPublicKey.public_ifma.E) x hk8 hpre
    (by rw [hx, hK]) (by omega) (by rw [he1l]; omega) as ⟨b, out1, hW⟩
  have hW' := hW (VG.Spec.Rsa.i2osp N K) (by rw [vg_i2osp_length, hK]) hpc
  rw [hpo, hK] at hW'
  split at hW'
  · rename_i hlt
    obtain ⟨rfl, hout1⟩ := hW'
    have hl : out1.val.length = K := by
      have := congrArg List.length hout1; rwa [List.length_map, vg_i2osp_length] at this
    have hR : beNat x.val ^ 65537 % N < N := Nat.mod_lt _ (by omega)
    simp only [↓reduceIte, WP.spec_ok]
    refine ⟨hl, hlt, ?_⟩
    rw [← vg_os2ip_map_bv, hout1, vg_os2ip_i2osp _ _ (lt_trans hR hNk)]
  · rename_i hge
    obtain ⟨rfl, hout1⟩ := hW'
    have hl : out1.val.length = K := by
      have := congrArg List.length hout1; rwa [List.length_map, List.length_replicate] at this
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨hl, by omega⟩

/-- `public_op_ifma` raises `c`, below the modulus, to the exponent 65537
modulo a 2048-, 3072-, or 4096-bit modulus by pyca/verified-garbage's
public operation. -/
theorem public_op_ifma_spec (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key)
    (ifma : low.x86_64.rsa_ifma.RsaIfma) (he : key.e.val = 65537)
    (hk : octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 256 ∨
      octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 384 ∨
      octetLen (wordsNat (lowWords key.nInt key.nInt.used)) = 512)
    (c : RsaInt) (hc : wordsNat c.words.val < wordsNat (lowWords key.nInt key.nInt.used)) :
    mid.rsa_pub.RsaPublicKey.public_op_ifma key ifma c ⦃ r => ∃ m, r = .Ok m ∧
      m.used = key.nInt.used ∧
      wordsNat (lowWords m key.nInt.used) =
        wordsNat c.words.val ^ key.e.val % wordsNat (lowWords key.nInt key.nInt.used) ⦄ := by
  have hinv' := hinv
  obtain ⟨hk2, hku, hodd, -, hmont, -, -, hs1, hs2, htop, -⟩ := hinv'
  unfold mid.rsa_pub.RsaPublicKey.public_op_ifma
  step with modulus_len_bytes_spec key hinv as ⟨k, hkv⟩
  have hkle : k.val ≤ 512 := by rcases hk with h | h | h <;> omega
  generalize hN : wordsNat (lowWords key.nInt key.nInt.used) = N at *
  have hNw : N < 2 ^ (64 * key.nInt.used.val) := by
    have := wordsNat_lt' (lowWords key.nInt key.nInt.used); rwa [lowWords_length _ hku, hN] at this
  have hsz1 := Nat.size_le.mpr hNw
  have hsz2 := Nat.lt_size.mpr htop
  have hw : (k.val + 7) / 8 = key.nInt.used.val := by rw [hkv, octetLen]; omega
  have hNk : N < 256 ^ k.val := by
    rw [hkv]
    calc N < 2 ^ N.size := Nat.lt_size_self N
      _ ≤ 2 ^ (8 * octetLen N) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ = 256 ^ octetLen N := by rw [pow_mul]; norm_num
  have hCk : wordsNat c.words.val < 256 ^ k.val := lt_trans hc hNk
  have hr : (Array.repeat 1024#usize 0#u8).val.length = 1024 := by
    rw [Array.repeat_val, List.length_replicate]; rfl
  step as ⟨s, back, s_post, s_post1, s_post2⟩
  step with to_bytes_fixed_spec c s (by rw [s_post1]; simp; omega) as ⟨s1, hs1l, hs1v⟩
  step as ⟨s2, back1, s2_post, s2_post1, s2_post2⟩
  step as ⟨s3, s3_post, s3_post1⟩
  have hs1l' : s1.val.length = k.val := by rw [← s_post1]; exact hs1l
  have hs3 : s3.val = s1.val := by
    have := take_setSlice! (Array.repeat 1024#usize 0#u8).val s1.val 0 (by omega)
    rw [List.take_zero, List.nil_append, zero_add] at this
    rw [s3_post, Array.val_to_slice, s_post2, List.slice, Nat.sub_zero, List.drop_zero, ← hs1l', this]
  have hC : beNat s3.val = wordsNat c.words.val := by
    rw [hs3, hs1v, s_post1, Nat.mod_eq_of_lt hCk]
  step with public_ifma_spec key hinv ifma (by rw [hN]; exact hk) s2 s3 (by rw [s2_post1, hN, hkv])
    (by rw [s3_post1, s2_post1]) as ⟨r, s4, hs4l, hr4⟩
  rw [hN, hC] at hr4
  split at hr4
  · obtain ⟨-, hs4v⟩ := hr4
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hs4l' : s4.val.length = k.val := by rw [← s2_post1]; exact hs4l
    have hR : wordsNat c.words.val ^ 65537 % N < N := Nat.mod_lt _ (by omega)
    step as ⟨s5, s5_post, s5_post1⟩
    have hs5 : s5.val = s4.val := by
      have := take_setSlice! (Array.repeat 1024#usize 0#u8).val s4.val 0 (by omega)
      rw [List.take_zero, List.nil_append, zero_add] at this
      rw [s5_post, Array.val_to_slice, s2_post2, List.slice, Nat.sub_zero, List.drop_zero, ← hs4l', this]
    apply WP.spec_mono (from_secret_bytes_spec s5 (by rw [s5_post1]; omega))
    rintro r ⟨m, rfl, hmu, hmv'⟩
    refine ⟨m, rfl, ?_, ?_⟩
    · rw [UScalar.eq_equiv, hmu, s5_post1, hw]
    · rw [lowWords, wordsNat_take_mod, hmv', hs5, hs4v, he, Nat.mod_eq_of_lt (lt_trans hR hNw)]
  · exfalso; omega

-- END x86_64

/-- RSAVP1: `public_op` raises `c` to the public exponent modulo the
modulus, or refuses a `c` not below it. -/
theorem public_op_spec (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key)
    (hP : MontProducts key.nInt.used.val) (hifma : IfmaCheckReturns) (c : RsaInt) (hcu : c.used.val ≤ 128)
    (hcz : wordsNat (c.words.val.drop c.used.val) = 0) :
    mid.rsa_pub.RsaPublicKey.public_op key c ⦃ r => match r with
      | .Ok m => wordsNat (lowWords c c.used) < wordsNat (lowWords key.nInt key.nInt.used) ∧
          m.used = key.nInt.used ∧
          wordsNat (lowWords m key.nInt.used) =
            wordsNat (lowWords c c.used) ^ key.e.val % wordsNat (lowWords key.nInt key.nInt.used)
      | .Err _ => wordsNat (lowWords key.nInt key.nInt.used) ≤ wordsNat (lowWords c c.used) ⦄ := by
  have hinv' := hinv
  obtain ⟨hk2, hk, hodd, hn0, hmont, he, he3, _⟩ := hinv'
  unfold mid.rsa_pub.RsaPublicKey.public_op
  step with key_modulus_spec key hk as ⟨n, hn⟩
  subst hn
  step with less_than_spec c key.nInt hcu hk as ⟨b, hb⟩
  unfold low.ct.into_public
  simp only [bind_ok]
  split
  · rename_i hge
    simp only [WP.spec_ok]
    by_contra hlt
    have : b = 1#u64 := UScalar.eq_of_val_eq (by rw [hb]; split <;> first | rfl | omega)
    simp [this] at hge
  · rename_i hlt
    have hlt : wordsNat (lowWords c c.used) < wordsNat (lowWords key.nInt key.nInt.used) := by
      by_contra h
      have : b = 0#u64 := UScalar.eq_of_val_eq (by rw [hb]; split <;> first | rfl | omega)
      simp [this] at hlt
    have hNR : wordsNat (lowWords key.nInt key.nInt.used) < 2 ^ (64 * key.nInt.used.val) := by
      have := wordsNat_lt' (lowWords key.nInt key.nInt.used); rwa [lowWords_length _ hk] at this
    have hR : Nat.Coprime (2 ^ (64 * key.nInt.used.val)) (wordsNat (lowWords key.nInt key.nInt.used)) :=
      coprime_two_pow_odd hodd _
    -- `expand` keeps `c`'s value, which its words above `used` hold none of.
    unfold low.posint.PosInt.expand
    simp only [bind_ok]
    have hcw : wordsNat c.words.val = wordsNat (lowWords c c.used) := by
      rw [wordsNat_take_drop c.words.val c.used, hcz, Nat.mul_zero, Nat.add_zero]; rfl
    have hc1 : wordsNat (lowWords ({ c with used := key.nInt.used } : RsaInt) key.nInt.used) =
        wordsNat (lowWords c c.used) := by
      simp only [lowWords]; rw [wordsNat_take_mod, hcw]
      exact Nat.mod_eq_of_lt (lt_trans hlt hNR)
    -- BEGIN x86_64
    -- With the exponent 65537 and a 2048-, 3072-, or 4096-bit modulus, on a
    -- CPU with AVX-512 IFMA, pyca/verified-garbage's public operation.
    step with modulus_len_bytes_spec key hinv as ⟨kb, hkb⟩
    step with rsa_ifma_check_spec kb key.e hifma as ⟨o, ho⟩
    cases o
    case some ifma =>
      obtain ⟨he', hk'⟩ := ho rfl
      rw [hkb] at hk'
      apply WP.spec_mono (public_op_ifma_spec key hinv ifma he' hk' _ (by rw [hcw]; exact hlt))
      rintro r ⟨m, rfl, hmu, hmv⟩
      exact ⟨hlt, hmu, by rw [hmv, hcw]⟩
    -- END x86_64
    step with key_montifier_spec key hk as ⟨pi, hpi⟩
    subst hpi
    -- Otherwise, square-and-multiply.
    -- `to_montgomery` takes `c` to `c·R`.
    unfold low.posint.PosInt.to_montgomery low.posint.PosInt.mont_mul low.posint.PosInt.zero
    step with mont_neg_inverse_spec key.nInt (by omega) hk hodd as ⟨n0', hn0'⟩
    have hmlt : wordsNat (lowWords key.mInt key.nInt.used) < wordsNat (lowWords key.nInt key.nInt.used) := by
      rw [hmont]; exact Nat.mod_lt _ (by omega)
    step with mont_mul_into_spec _ key.mInt _ key.nInt n0' hP hk
      (mont_args_of _ _ key.nInt n0' hk hk2 (by omega) hodd hn0' (by rw [hc1]; exact hlt) hmlt) as ⟨cm, hcmu, hcmr, _⟩
    obtain ⟨hcmN, hcmv⟩ := mont_result_of hcmr
    rw [lowWords_length _ hk, hc1, hmont] at hcmv
    have hcmC : wordsNat (lowWords cm key.nInt.used) ≡
        wordsNat (lowWords c c.used) * 2 ^ (64 * key.nInt.used.val) [MOD wordsNat (lowWords key.nInt key.nInt.used)] := by
      apply mont_cancel hR
      refine hcmv.trans ?_
      unfold Nat.ModEq
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    step as ⟨a, ha⟩
    subst ha
    step with ilog2_spec key.e (by omega) as ⟨L, hL⟩
    step as ⟨iter, hiter⟩
    have hL1 : 1 ≤ L.val := by
      rw [hL]; exact Nat.le_log2 (by omega) |>.mpr (by omega)
    have hL64 : L.val < 64 := by
      rw [hL]; exact (Nat.log2_lt (by omega)).mpr (by have := key.e.hBounds; simpa using this)
    step with public_op_loop_spec key.nInt key.e key.n0 _ a hP hk hk2 hodd hn0 he (by rw [hc1]; exact hlt)
      hcmN (by rw [hc1]; exact hcmC) iter (by rw [hiter]; rfl) (by rw [hiter]; exact hL64) a _ true
      (by
        rw [hiter]
        simp only [ExpInv, ↓reduceIte, show L.val ≠ 0 by omega]
        refine ⟨hcmu, hcmN, ?_⟩
        rw [hL, div_pow_log2 _ (by omega), pow_one, hc1]
        exact hcmC) as ⟨a1, b3, in_a, hres⟩
    simp only [ExpInv, ↓reduceIte, hc1] at hres
    obtain ⟨hu, hN, hv⟩ := hres
    split <;> rename_i hin <;> simp only [hin, ↓reduceIte] at hu hN hv <;> simp only [WP.spec_ok] <;>
      exact ⟨hlt, hu, (Nat.mod_eq_of_lt hN).symm.trans hv⟩

/-- RSAVP1 on bytes: `public_op_bytes` writes `x^e mod n` to the `k`-byte
`out` for a `k`-byte `x` below the modulus, or refuses an `x` not below
it. -/
theorem public_op_bytes_spec (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key)
    (hP : MontProducts key.nInt.used.val) (hifma : IfmaCheckReturns) (x out : Slice U8)
    (hout : out.length = octetLen (wordsNat (lowWords key.nInt key.nInt.used))) (hx : x.length = out.length) :
    mid.rsa_pub.RsaPublicKey.public_op_bytes key x out ⦃ r => r.2.length = out.length ∧ match r.1 with
      | .Ok () => beNat x.val < wordsNat (lowWords key.nInt key.nInt.used) ∧
          beNat r.2.val = beNat x.val ^ key.e.val % wordsNat (lowWords key.nInt key.nInt.used)
      | .Err _ => wordsNat (lowWords key.nInt key.nInt.used) ≤ beNat x.val ⦄ := by
  have hinv' := hinv
  obtain ⟨hk2, hk, hodd, -, -, -, -, hs1, hs2, htop, -⟩ := hinv'
  unfold mid.rsa_pub.RsaPublicKey.public_op_bytes
  step with modulus_len_bytes_spec key hinv as ⟨k, hkv⟩
  have hxk : x.len = k := by rw [UScalar.eq_equiv, Slice.len_val, hx, hout, hkv]
  have hok : out.len = k := by rw [UScalar.eq_equiv, Slice.len_val, hout, hkv]
  simp only [hxk, hok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  generalize hN : wordsNat (lowWords key.nInt key.nInt.used) = N at *
  have hNw : N < 2 ^ (64 * key.nInt.used.val) := by
    have := wordsNat_lt' (lowWords key.nInt key.nInt.used); rwa [lowWords_length _ hk, hN] at this
  have hsz1 := Nat.size_le.mpr hNw
  have hsz2 := Nat.lt_size.mpr htop
  have hk1024 : out.length ≤ 1024 := by rw [hout, octetLen]; omega
  -- BEGIN x86_64
  -- With the exponent 65537 and a 2048-, 3072-, or 4096-bit modulus, on a
  -- CPU with AVX-512 IFMA, pyca/verified-garbage's public operation.
  step with rsa_ifma_check_spec k key.e hifma as ⟨o, ho⟩
  cases o
  case some ifma =>
    obtain ⟨he', hk'⟩ := ho rfl
    rw [hkv, ← hN] at hk'
    apply WP.spec_mono (public_ifma_spec key hinv ifma hk' out x (by rw [hout, hN]) hx)
    rintro ⟨r, o⟩ ⟨hl, hr⟩
    rw [hN] at hr
    rw [he']
    exact ⟨hl, hr⟩
  -- END x86_64
  -- Otherwise, `public_op` on the number `x` encodes.
  have hxl : x.val.length ≤ 1024 := by have : x.length = x.val.length := rfl; omega
  step with posint_from_bytes_spec x (beNat_lt_8192 _ hxl) as ⟨r, c, hr, hcu, hcz, hcv, _⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with public_op_spec key hinv hP hifma c hcu hcz as ⟨r2, hr2⟩
  rw [hN, hcv] at hr2
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hr2]
  | Ok m =>
    obtain ⟨hCN, hmu, hmv⟩ := hr2
    step with to_bytes_fixed_spec m out (by simp; omega) as ⟨o, hol, hov⟩
    refine ⟨hol, hCN, ?_⟩
    have hR : beNat x.val ^ key.e.val % N < N := Nat.mod_lt _ (by omega)
    have hdvd : 256 ^ out.length ∣ 2 ^ (64 * key.nInt.used.val) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
      exact Nat.pow_dvd_pow 2 (by rw [hout, octetLen]; omega)
    have hNk : N < 256 ^ out.length := by
      rw [hout]
      calc N < 2 ^ N.size := Nat.lt_size_self N
        _ ≤ 2 ^ (8 * octetLen N) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
        _ = 256 ^ octetLen N := by rw [pow_mul]; norm_num
    rw [hov, ← Nat.mod_mod_of_dvd _ hdvd, ← wordsNat_take_mod, ← lowWords, hmv,
      Nat.mod_eq_of_lt (lt_trans hR hNk)]

end rind.x86_64
