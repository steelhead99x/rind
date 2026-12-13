module
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.P256Ecdsa
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA signing on x86_64

`SigningKey`'s RSASSA-PKCS1-v1_5 and RSASSA-PSS signing with SHA-256 are RFC
8017's RSASSA-PKCS1-V1_5-SIGN and RSASSA-PSS-SIGN, as `Rind.Rsa` transliterates
them, with RSASP1 by the CRT, for a key meeting `PrivKeyInv`, the values
`RsaPrivateKey::new` computes. `encode_pss_sig` is EMSA-PSS-ENCODE over any
hash meeting `HashSpec` and any random source whose draws return, for the salt
the source drew, which the functional spec leaves out. Signing refuses only
where `private_op`'s fault check does, RSASP1's result raised to `e` modulo `n`
not being the encoded message's representative, and, for PSS, where the
random source fails. The system source's draws are `Rind.X86_64.P256Ecdsa`'s
`Draws`, given its `Fills`.

Key loading is `Rind.X86_64.RsaLoad`'s.
-/

namespace rind.spec.rsa

theorem os2ip_append (A B : List Byte) : os2ip (A ++ B) = os2ip A * 256 ^ B.length + os2ip B := by
  unfold os2ip
  rw [List.foldl_append]
  generalize hA : A.foldl (fun x b => 256 * x + b.toNat) 0 = a
  clear hA
  induction B generalizing a with
  | nil => simp
  | cons b B ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (256 * 0 + b.toNat)]
    ring

theorem os2ip_lt (A : List Byte) : os2ip A < 256 ^ A.length := by
  induction A using List.reverseRecOn with
  | nil => simp [os2ip]
  | append_singleton A b ih =>
    rw [os2ip_append, List.length_append, List.length_singleton, pow_one, pow_succ]
    have hb : os2ip [b] = b.toNat := by simp [os2ip]
    have := b.isLt
    rw [hb]
    have h8 : (2 : Nat) ^ 8 = 256 := by norm_num
    rw [h8] at this
    nlinarith

/-- A number is at least `2^(size - 1)`, its top bit. -/
theorem two_pow_size_le (n : Nat) (h : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
  by_contra hc
  have := (Nat.size_le).mpr (show n < 2 ^ (n.size - 1) by omega)
  have : 0 < n.size := Nat.size_pos.mpr h
  omega

/-- EMSA-PKCS1-v1_5's encoding, which starts with a zero octet, has a
representative below `n`. -/
theorem emsaPkcs1v15Encode_lt (H : List Byte → List Byte) (di M : List Byte) (n : Nat) (hn : 0 < n)
    (EM : List Byte) (h : emsaPkcs1v15Encode H di M (octetLen n) = some EM) : os2ip EM < n := by
  unfold emsaPkcs1v15Encode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hk
    cases h
    set T := di ++ H M
    rw [show ([0x00, 0x01] : List Byte) = [0x00] ++ [0x01] from rfl, List.append_assoc, List.append_assoc,
      List.append_assoc, os2ip_append]
    simp only [show os2ip [0x00] = 0 by rfl, zero_mul, zero_add]
    have hl : ([0x01] ++ (List.replicate (octetLen n - T.length - 3) 0xff ++ ([0x00] ++ T))).length =
        octetLen n - 1 := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
    calc _ < 256 ^ ([0x01] ++ (List.replicate (octetLen n - T.length - 3) 0xff ++ ([0x00] ++ T))).length :=
          os2ip_lt _
      _ = 2 ^ (8 * (octetLen n - 1)) := by rw [hl, pow_mul]; norm_num
      _ ≤ 2 ^ (n.size - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold octetLen; omega)
      _ ≤ n := two_pow_size_le n hn

theorem mgf1_length (H : List Byte → List Byte) (hLen : Nat) (hL : 0 < hLen)
    (hH : ∀ m, (H m).length = hLen) (seed : List Byte) (n : Nat) : (mgf1 H hLen seed n).length = n := by
  unfold mgf1
  rw [List.length_take, List.length_flatMap]
  have : (List.map (fun a => (H (seed ++ (BitVec.ofNat 32 a).toBEBytes)).length)
      (List.range ((n + hLen - 1) / hLen))) = List.replicate ((n + hLen - 1) / hLen) hLen := by
    apply List.ext_getElem <;> simp [hH]
  rw [this, List.sum_replicate, smul_eq_mul]
  apply min_eq_left
  have h1 := Nat.div_add_mod (n + hLen - 1) hLen
  have h2 := Nat.mod_lt (n + hLen - 1) hL
  rw [Nat.mul_comm] at h1
  omega

/-- EMSA-PSS's encoding is `emLen` octets whose representative is below
`2^emBits`, as its leftmost `8 emLen - emBits` bits are zero. -/
theorem emsaPssEncode_lt (H : List Byte → List Byte) (hLen : Nat) (hL : 0 < hLen)
    (hH : ∀ m, (H m).length = hLen) (M salt : List Byte) (emBits : Nat) (EM : List Byte)
    (h : emsaPssEncode H hLen M salt emBits = some EM) :
    EM.length = (emBits + 7) / 8 ∧ os2ip EM < 2 ^ emBits := by
  unfold emsaPssEncode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hk
    cases h
    set emLen := (emBits + 7) / 8
    set DB := List.replicate (emLen - salt.length - hLen - 2) (0x00 : Byte) ++ [0x01] ++ salt
    set H' := H (List.replicate 8 0x00 ++ H M ++ salt)
    set t := 8 * emLen - emBits
    have hDB : DB.length = emLen - hLen - 1 := by
      simp only [DB, List.length_append, List.length_replicate, List.length_singleton]; omega
    have hX : (List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1))).length = emLen - hLen - 1 := by
      rw [List.length_zipWith, hDB, mgf1_length H hLen hL hH]; simp
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1)) = x :: xs := by
      cases hc : List.zipWith (· ^^^ ·) DB (mgf1 H hLen H' (emLen - hLen - 1)) with
      | nil => rw [hc] at hX; simp at hX; omega
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [hxs] at hX ⊢
    simp only [List.modifyHead_cons, List.cons_append]
    have hH'l : H'.length = hLen := hH _
    have hlen : (xs ++ H' ++ [0xbc]).length = emLen - 1 := by
      simp only [List.length_append, List.length_singleton, hH'l]; simp at hX; omega
    refine ⟨by simp only [List.length_cons, hlen]; omega, ?_⟩
    rw [show (x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)) :: (xs ++ H' ++ [0xbc]) =
      [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] ++ (xs ++ H' ++ [0xbc]) from rfl, os2ip_append, hlen]
    have hb : os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] < 2 ^ (8 - t) := by
      simp only [os2ip, List.foldl_cons, List.foldl_nil, mul_zero, zero_add, BitVec.toNat_and,
        BitVec.toNat_ofNat]
      have ht : t ≤ 7 := by omega
      have h1 : (2 ^ (8 - t) - 1) % 2 ^ 8 = 2 ^ (8 - t) - 1 := by
        apply Nat.mod_eq_of_lt
        have : 2 ^ (8 - t) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 0 < 2 ^ (8 - t) := by positivity
        omega
      rw [h1]
      have := Nat.and_le_right (n := x.toNat) (m := 2 ^ (8 - t) - 1)
      have : 0 < 2 ^ (8 - t) := by positivity
      omega
    have hr := os2ip_lt (xs ++ H' ++ [0xbc])
    rw [hlen] at hr
    have hpow : (2 : Nat) ^ emBits = 2 ^ (8 - t) * 256 ^ (emLen - 1) := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow]
    have h1 : os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] + 1 ≤ 2 ^ (8 - t) := hb
    calc _ < os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] * 256 ^ (emLen - 1) + 256 ^ (emLen - 1) := by omega
      _ = (os2ip [x &&& BitVec.ofNat 8 (2 ^ (8 - t) - 1)] + 1) * 256 ^ (emLen - 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1

end rind.spec.rsa

namespace rind.x86_64

/-- A private key's modulus. -/
abbrev keyN (key : mid.rsa_priv.RsaPrivateKey) : Nat := wordsNat (lowWords key.public.nInt key.public.nInt.used)

/-- What signing returns for the encoded message `EM` with `key`: RSASP1 of
`EM`'s representative by the CRT, as the modulus's `k` octets, which
`private_op`'s fault check found raised to `e` modulo `n` is that
representative, or `Fault` where it is not. -/
def SignedAs (key : mid.rsa_priv.RsaPrivateKey) (EM : List U8) :
    core.result.Result (Slice U8) error.Error → Prop
  | .Ok s => i2osp (keyRsasp1 key (beNat EM)) (octetLen (keyN key)) = some (bv s.val) ∧
      keyRsasp1 key (beNat EM) ^ key.public.e.val % keyN key = beNat EM
  | .Err e => e = .Fault ∧ keyRsasp1 key (beNat EM) ^ key.public.e.val % keyN key ≠ beNat EM

private theorem get_mut_prefix_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = n.val ∧
        p.val = s.val.take n.val ∧
        ∀ p', p'.length = n.val → (back (some p')).val = s.val.setSlice! 0 p'.val ⦄ := by
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hn, ite_true, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left hn]
  · simp [List.slice]
  · intro p' hp'
    simp [hp']

private theorem get_mut_range_spec (s : Slice U8) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨i, j⟩
      ⦃ r back => ∃ p, r = some p ∧ p.length = j.val - i.val ∧
        ∀ p', (back (some p')).val =
          if p'.length = j.val - i.val then s.val.setSlice! i.val p'.val else s.val ⦄ := by
  have hij' : i ≤ j := by scalar_tac
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, hij', hj, and_self, ite_true, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by unfold Slice.length at hj; omega)
  · intro p'
    split <;> simp

private theorem get_mut_byte_spec (s : Slice U8) (n : Usize) (hn : n.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U8) s n
      ⦃ r back => r = some s.val[n.val]! ∧ ∀ b, (back (some b)).val = s.val.set n.val b ⦄ := by
  have setSome (values : List U8) (i : Nat) (b : U8) : values.set_opt i (some b) = values.set i b := by
    induction values generalizing i with
    | nil => simp
    | cons _ _ ih =>
      cases i with
      | zero => simp
      | succ i => rw [List.set_opt_cons_nzero' _ _ _ _ (Nat.succ_pos _)]; simp [ih]
  unfold core.slice.Slice.get_mut
  simp [hn, WP.uncurry'_pair, setSome]

private theorem get_range_spec (s : Slice U8) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨i, j⟩
      ⦃ r => ∃ p, r = some p ∧ p.length = j.val - i.val ∧ p.val = s.val.slice i.val j.val ⦄ := by
  have hij' : i ≤ j := by scalar_tac
  unfold core.slice.Slice.get
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, hij', hj, and_self, ite_true, WP.spec_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by unfold Slice.length at hj; omega)
  · simp

/-- `to_bytes`'s loop, with `i` words written at the back of `out`'s first
`8 used` bytes: those bytes read as the low `i` words. -/
private theorem to_bytes_loop_spec {N : Usize} (words : Std.Array U64 N) (req : Usize) (out0 : Slice U8)
    (iter : core.ops.range.Range Usize) (hreq : req.val = 8 * iter.end.val) (hlen : out0.length = req.val)
    (hN : iter.end.val ≤ N.val) (hstart : iter.start.val ≤ iter.end.val) (out : Slice U8)
    (hinv : out.length = req.val ∧ ∃ L : List U8, L.length = 8 * iter.start.val ∧
      out.val = out0.val.take (req.val - 8 * iter.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take iter.start.val)) :
    low.posint.PosInt.to_bytes_loop iter words req out ⦃ o =>
      o.length = req.val ∧ beNat o.val = wordsNat (words.val.take iter.end.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      x.2.length = req.val ∧ ∃ L : List U8, L.length = 8 * x.1.start.val ∧
      x.2.val = out0.val.take (req.val - 8 * x.1.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take x.1.start.val))
  · rintro ⟨it, o⟩ ⟨he, hs, hol, L, hL, ho, hLv⟩
    simp only at he hs hol hL ho hLv
    have h2 : it.end.val = iter.end.val := by rw [he]
    unfold low.posint.PosInt.to_bytes_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · omega
      rw [this] at hLv hL ho
      simp only [WP.spec_ok]
      refine ⟨hol, ?_⟩
      rw [ho, show req.val - 8 * iter.end.val = 0 by omega]
      simpa using hLv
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

/-- `to_bytes` writes a number of at most `N` words as `8 used` big-endian
bytes, given room for them. -/
private theorem to_bytes_spec {N : Usize} (p : low.posint.PosInt N) (out : Slice U8) (hN : p.used.val ≤ N.val)
    (hlen : 8 * p.used.val ≤ out.length) :
    low.posint.PosInt.to_bytes p out ⦃ r _ => ∃ s, r = .Ok s ∧ s.length = 8 * p.used.val ∧
      beNat s.val = wordsNat (p.words.val.take p.used.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes
  step as ⟨req, hreq⟩
  have hle : req ≤ out.length := by scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle, ↓reduceIte]
  have hl0 : (Slice.from (out.val.slice 0 req.val) (by scalar_tac) : Slice U8).length = req.val := by
    simp [Slice.length]; scalar_tac
  step with to_bytes_loop_spec p.words req _ { start := 0#usize, «end» := p.used } (by simp [hreq]; ring) hl0
    (by simpa using hN) (by simp) _ ⟨hl0, [], by simp, by simp, by simp [beNat, leNat, wordsNat_nil]⟩
    as ⟨o, hol, hov⟩
  exact ⟨o, rfl, by omega, hov⟩

/-- A nonzero byte makes the big-endian value positive. -/
theorem beNat_pos (l : List U8) (h : ∃ x ∈ l, x ≠ 0#u8) : 0 < beNat l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, beNat_append]
    by_cases ha : a = 0#u8
    · have : ∃ x ∈ t, x ≠ 0#u8 := by
        obtain ⟨x, hx, hx0⟩ := h
        simp at hx; rcases hx with rfl | hx
        · exact absurd ha hx0
        · exact ⟨x, hx, hx0⟩
      have := ih this; positivity
    · have : 0 < a.val := by
        rcases Nat.eq_zero_or_pos a.val with h0 | h0
        · exact absurd (by simpa [UScalar.eq_equiv] using h0) ha
        · exact h0
      have : beNat [a] = a.val := by simp [beNat, leNat]
      have : 0 < 256 ^ t.length := by positivity
      nlinarith

/-- `from_secret_bytes`'s check of the bytes beyond its width: whether those
read so far are all zero. -/
theorem from_secret_bytes_loop0_spec (bytes : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val ≤ bytes.length) (hstart : iter.start.val ≤ iter.end.val) (high : U8)
    (hhigh : high.val = 0 ↔ ∀ x ∈ bytes.val.take iter.start.val, x = 0#u8) :
    low.posint.PosInt.from_secret_bytes_loop0 iter bytes high ⦃ a =>
      a.val = 0 ↔ ∀ x ∈ bytes.val.take iter.end.val, x = 0#u8 ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      (x.2.val = 0 ↔ ∀ y ∈ bytes.val.take x.1.start.val, y = 0#u8))
  · rintro ⟨it, a⟩ ⟨he, hs, ha⟩
    simp only at he hs ha
    have h2 : it.end.val = iter.end.val := by rw [he]
    have hbL : bytes.length = bytes.val.length := rfl
    unfold low.posint.PosInt.from_secret_bytes_loop0.body
    step as ⟨o, iter1, ho, hend1⟩
    cases o with
    | none =>
      have : it.start.val = iter.end.val := by
        split at ho
        · simp at ho
        · omega
      simp only [WP.spec_ok]
      rw [ha, this]
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at ho
      simp only [hlt, ↓reduceIte, Option.some.injEq] at ho
      obtain ⟨rfl, hst⟩ := ho
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      step as ⟨b, hb⟩
      step as ⟨a1, ha1⟩
      refine ⟨by rw [hend1, he], by omega, ?_, by omega⟩
      rw [ha1, UScalar.val_or, Nat.or_eq_zero_iff, ha, hst, List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ y (hy | rfl)
        · exact h1 y hy
        · rw [← hb]; simpa [UScalar.eq_equiv] using h2
      · intro h
        refine ⟨fun y hy => h y (Or.inl hy), ?_⟩
        have := h _ (Or.inr rfl)
        rw [← hb] at this
        simpa [UScalar.eq_equiv] using this
  · exact ⟨rfl, hstart, hhigh⟩

/-- `i2osp` reads its excess bytes with the same loop as `from_secret_bytes`. -/
private theorem i2osp_loop_spec (excess : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val = excess.length) (hstart : iter.start.val ≤ iter.end.val) (any : U8)
    (hany : any.val = 0 ↔ ∀ x ∈ excess.val.take iter.start.val, x = 0#u8) :
    high.rsa.i2osp_loop iter excess any ⦃ a => a.val = 0 ↔ ∀ x ∈ excess.val, x = 0#u8 ⦄ := by
  have hloop : high.rsa.i2osp_loop iter excess any =
      low.posint.PosInt.from_secret_bytes_loop0 iter excess any := rfl
  rw [hloop]
  have htake : excess.val.take iter.end.val = excess.val := by
    rw [hend, show excess.length = excess.val.length from rfl, List.take_length]
  simpa only [htake] using from_secret_bytes_loop0_spec excess iter (by rw [hend]) hstart any hany

/-- I2OSP: `i2osp` writes `x` to all of `out` if it fits in that many bytes,
and refuses it otherwise. -/
private theorem i2osp_spec (x : RsaInt) (out : Slice U8) (hu : x.used.val ≤ 128) :
    high.rsa.i2osp x out ⦃ r out' =>
      (wordsNat (lowWords x x.used) < 256 ^ out.length →
        r = .Ok () ∧ out'.length = out.length ∧ beNat out'.val = wordsNat (lowWords x x.used)) ∧
      (256 ^ out.length ≤ wordsNat (lowWords x x.used) → r = .Err .WrongLength) ⦄ := by
  unfold high.rsa.i2osp
  step as ⟨s, _p, hs⟩
  have hsl : s.length = 1024 := by
    simp only [Slice.length, hs, Array.repeat_val, List.length_replicate]; rfl
  step with to_bytes_spec x s (by simpa using hu) (by omega) as ⟨r, _q, val, hr, hvl, hvv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  have hsat := usize_saturating_sub_val val.len out.len
  have hvL : val.length = val.val.length := rfl
  have hoL : out.length = out.val.length := rfl
  simp only [lift]
  step as ⟨excess, bytes1, hel, hbl, hev, hbv⟩
  · rw [hsat]; simp
  rw [hsat] at hel hbl hev hbv
  simp only [Slice.len_val] at hel hbl hev hbv
  step with i2osp_loop_spec excess { start := 0#usize, «end» := excess.len } (by simp) (by simp)
    0#u8 (by simp) as ⟨any, hany⟩
  simp only [low.ct.into_public, bind_ok]
  have hX : wordsNat (lowWords x x.used) = beNat val.val := by rw [hvv]; rfl
  rw [hX]
  have hsplit : beNat val.val = beNat excess.val * 256 ^ bytes1.length + beNat bytes1.val := by
    rw [← beNat_append, hev, hbv, List.take_append_drop]
  have hbl' : bytes1.length = min val.length out.length := by rw [hbl]; omega
  split
  · rename_i hne
    simp only [WP.spec_ok]
    have hne' : any.val ≠ 0 := by
      intro h0
      have : any = 0#u8 := by rw [UScalar.eq_equiv]; simpa using h0
      simp [this] at hne
    have hnz : ∃ y ∈ excess.val, y ≠ 0#u8 := by
      by_contra hc
      push Not at hc
      exact hne' (hany.mpr hc)
    have hpos := beNat_pos _ hnz
    have hbo : bytes1.length = out.length := by
      have : 0 < excess.val.length := by
        obtain ⟨y, hy, _⟩ := hnz; exact List.length_pos_of_mem hy
      have : excess.length = excess.val.length := rfl
      omega
    refine ⟨fun hlt => ?_, fun _ => rfl⟩
    exfalso
    rw [hsplit, hbo] at hlt
    have := Nat.mul_le_mul_right (256 ^ out.length) hpos
    omega
  · rename_i heq
    have hz : any.val = 0 := by simpa [UScalar.eq_equiv] using heq
    have hall := hany.mp hz
    have hex0 : beNat excess.val = 0 := beNat_zeros _ hall
    have hlt : beNat val.val < 256 ^ out.length := by
      rw [hsplit, hex0, zero_mul, zero_add]
      calc beNat bytes1.val < 256 ^ bytes1.val.length := beNat_lt _
        _ ≤ 256 ^ out.length := Nat.pow_le_pow_right (by norm_num) (by
          have : bytes1.length = bytes1.val.length := rfl; omega)
    step as ⟨i7, hi7⟩
    step as ⟨zv, vs, bk, hz1, hz2, hz3, hz4, hback⟩
    step as ⟨zeroes1, hzl, hzv⟩
    · simp
    have hb7 : bytes1.length = out.length - i7.val := by
      have : bytes1.len.val = bytes1.length := rfl
      have : out.len.val = out.length := rfl
      omega
    step as ⟨value1, hval1⟩
    have hbk := hback zeroes1 value1 (by rw [hzl, hz1]) (by rw [hval1, hb7])
    refine ⟨fun _ => ⟨hbk.2, ?_⟩, fun hge => absurd hlt (by omega)⟩
    rw [hbk.1, hzv, hval1, beNat_append, beNat_zeros _ (by simp), zero_mul, zero_add, hsplit, hex0,
      zero_mul, zero_add]

/-- `to_signature` writes `c`, below `n`, to the first `k` bytes of
`signature`, the modulus's length, given room for them. -/
theorem to_signature_spec (key : high.rsa.SigningKey) (hinv : PubKeyInv key.public) (c : RsaInt)
    (hcu : c.used.val ≤ 128) (hcN : wordsNat (lowWords c c.used) < keyN key)
    (signature : Slice U8) (hroom : octetLen (keyN key) ≤ signature.length) :
    high.rsa.SigningKey.to_signature key c signature ⦃ r sig' =>
      ∃ s, r = .Ok s ∧ s.length = octetLen (keyN key) ∧ beNat s.val = wordsNat (lowWords c c.used) ∧
        sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  unfold high.rsa.SigningKey.to_signature mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv as ⟨k, hkv⟩
  have hk : k.val ≤ signature.length := by rw [hkv]; exact hroom
  step with get_mut_prefix_spec signature k hk as ⟨prefixResult, back, s1, hr0, hs1l, _, hback⟩
  subst prefixResult
  step with i2osp_spec c s1 hcu as ⟨r, s2, hi, _⟩
  obtain ⟨rfl, hs2l, hs2v⟩ := hi (by rw [hs1l, hkv]; exact lt_octetLen _ _ hcN)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  rw [hs1l] at hs2l
  refine ⟨s2, rfl, by rw [hs2l, hkv], hs2v, ?_, ?_⟩
  · show (back (some s2)).val.length = signature.val.length
    rw [hback s2 hs2l, List.length_setSlice!]
  · rw [hback s2 hs2l]
    have hfit : s2.val.length ≤ signature.val.length := by
      change s2.length ≤ signature.length
      rw [hs2l]
      exact hk
    have h := take_setSlice! signature.val s2.val 0 (by simpa only [zero_add] using hfit)
    simpa [Slice.length] using h

/-- The CRT's result for a representative below `n` is below `n`. -/
theorem keyRsasp1_lt (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key) (c : Nat) :
    keyRsasp1 key c < keyN key := by
  obtain ⟨-, -, -, -, -, -, hp1, hq1, hn, -⟩ := hinv
  unfold keyN keyRsasp1
  rw [hn]
  exact rsasp1Crt_lt _ _ _ _ _ _ (by omega) (by omega)

/-- `_sign_pkcs1`, given a buffer at least as long as the modulus, signs the
EMSA-PKCS1-v1_5 encoding of `M`, given its hash and `DigestInfo`. -/
theorem sign_pkcs1_core_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → MontProducts key.p.used.val ∧
      (key.p.used.val = 16 ∨ key.p.used.val = 32) ∧ NoRsazPair key.p.used.val)
    (signature digest_info hash : Slice U8) (hT : digest_info.length + hash.length + 11 ≤ 128)
    (hroom : octetLen (keyN key) ≤ signature.length) (H : List Byte → List Byte) (M : List Byte)
    (hH : H M = bv hash.val) :
    high.rsa.SigningKey._sign_pkcs1 key signature digest_info hash ⦃ r sig' =>
      ∃ EM : List U8, emsaPkcs1v15Encode H (bv digest_info.val) M (octetLen (keyN key)) = some (bv EM) ∧
        SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  have hpub := hinv.1
  obtain ⟨-, hk, hodd, -, -, -, -, hs1, hs2, -, -⟩ := hpub
  unfold high.rsa.SigningKey._sign_pkcs1 mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv.1 as ⟨k, hkv⟩
  have hk128 : 128 ≤ k.val := by rw [hkv, octetLen]; omega
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  split
  · rename_i hlt
    exfalso
    have h1 : signature.len.val < k.val := hlt
    have h2 : signature.len.val = signature.length := rfl
    unfold keyN at hroom
    omega
  · step as ⟨m1, _b, hm1, hm1l, _⟩
    step with encode_pkcs1_sig_spec m1 digest_info hash (by omega) as ⟨m2, hm2⟩
    have hm2l : m2.val.length = k.val := by
      rw [hm2]; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      have : m1.length = k.val := hm1l
      have : digest_info.length = digest_info.val.length := rfl
      have : hash.length = hash.val.length := rfl
      omega
    have hEM : emsaPkcs1v15Encode H (bv digest_info.val) M (octetLen (keyN key)) = some (bv m2.val) := by
      unfold emsaPkcs1v15Encode
      have hTl : (bv digest_info.val ++ H M).length = digest_info.length + hash.length := by
        simp [hH, bv]
      dsimp only
      rw [hTl, ← hkv, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hm2, hm1l, hH, bv_pkcs1]
    have hlt : beNat m2.val < keyN key := by
      rw [← os2ip_bv]
      exact emsaPkcs1v15Encode_lt _ _ _ _ (by unfold keyN; omega) _ hEM
    step with posint_from_bytes_spec m2 (beNat_lt_8192 _ (by omega)) as ⟨r, c, hr, hcu, hcz, hcv, _⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with private_op_spec havx t hadx hifma key hinv hPn hcrt c hcu hcz as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      simp only [PrivateOpResult] at hr1
      rcases hr1 with ⟨-, hge⟩ | ⟨rfl, -, hne⟩
      · exfalso; unfold keyN at hlt; rw [hcv] at hge; omega
      · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok, bind_tc_ok]
        refine (WP.spec_ok _).mpr ?_
        simp only [WP.uncurry'_pair]
        exact ⟨m2.val, hEM, ⟨rfl, by rw [hcv] at hne; exact hne⟩, fun s h => nomatch h⟩
    | Ok sv =>
      obtain ⟨-, hsu, hsv, hchk⟩ := hr1
      simp only [low.ct.into_public, bind_ok]
      have hsN : wordsNat (lowWords sv sv.used) < keyN key := by
        rw [hsv]; exact keyRsasp1_lt key hinv _
      step with to_signature_spec key hinv.1 sv (by rw [hsu]; exact hk) hsN signature hroom
        as ⟨r2, sig', s, hr2, hsl, hsb, hsig'l, hsig'v⟩
      subst hr2
      refine ⟨m2.val, hEM, ?_, fun s' h => by injection h with h; subst h; exact ⟨hsig'l, hsig'v⟩⟩
      simp only [SignedAs]
      refine ⟨?_, by rw [hcv] at hchk; exact hchk⟩
      rw [← hcv, ← hsv, ← hsb, ← hsl, i2osp_beNat]

/-- RSASSA-PKCS1-V1_5-SIGN with SHA-256: `sign_pkcs1_sha256` signs the
EMSA-PKCS1-v1_5 encoding of `message` with SHA-256's `DigestInfo`. -/
theorem sign_pkcs1_sha256_spec (h : Runs) (hb : Sha256Blocks)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → MontProducts key.p.used.val ∧
      (key.p.used.val = 16 ∨ key.p.used.val = 32) ∧ NoRsazPair key.p.used.val)
    (signature message : Slice U8) (hm : message.length ≤ maxInput)
    (hroom : octetLen (keyN key) ≤ signature.length) :
    high.rsa.SigningKey.sign_pkcs1_sha256 key signature message ⦃ r sig' =>
      ∃ EM : List U8, emsaPkcs1v15Encode sha256.hash digestInfoSha256 (bv message.val)
          (octetLen (keyN key)) = some (bv EM) ∧
        SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  unfold high.rsa.SigningKey.sign_pkcs1_sha256
  step with new_secret_spec h
  have hs := sha256_hashSpec hb
  have hh := hs.hash_spec message hm
  rw [hs.hash_default] at hh
  step with hh as ⟨d, hdl, hdv⟩
  step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
  rw [← digestinfo_sha256.1]
  exact sign_pkcs1_core_spec h.2.2.2 t hadx hifma key hinv hPn hcrt signature _ sh
    (by rw [digestinfo_sha256.2, hshl, hdl]; norm_num) hroom sha256.hash (bv message.val) (by rw [hshv, hdv])

/-! ## EMSA-PSS-ENCODE -/

theorem setSlice!_take_prefix {α : Type _} (r s : List α) (i : Nat) (hi : i ≤ r.length) :
    (r.setSlice! i s).take i = r.take i := by
  simp only [List.setSlice!]
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take, min_self]

/-- What `encode_pss_sig` writes after masking, from the encoded message's
parts: `maskedDB`, then `H`, then `0xbc`. -/
theorem pss_encoded (Z s8 h : List U8) (dbLen emLen : Nat) (m : U8) (hZ : Z.length = emLen)
    (hs8 : s8.length = dbLen) (hd : 1 ≤ dbLen) (hh : dbLen + h.length + 1 = emLen) :
    (((s8 ++ Z.drop dbLen).set 0 ((s8 ++ Z.drop dbLen)[0]! &&& m)).setSlice! dbLen h).set (emLen - 1) 188#u8 =
      s8.set 0 (s8[0]! &&& m) ++ h ++ [188#u8] := by
  have hhd : (s8 ++ Z.drop dbLen)[0]! = s8[0]! := by
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_append_left]
  rw [hhd, List.set_append_left _ _ (by omega)]
  have hl : (Z.drop dbLen).length = h.length + 1 := by simp; omega
  obtain ⟨Y, y, hY⟩ : ∃ Y y, Z.drop dbLen = Y ++ [y] := by
    refine ⟨(Z.drop dbLen).dropLast, (Z.drop dbLen).getLast (by intro h'; simp [h'] at hl), ?_⟩
    exact (List.dropLast_append_getLast _).symm
  have hYl : Y.length = h.length := by
    have := congrArg List.length hY; simp at this; omega
  rw [hY, ← List.append_assoc]
  have hsl : (s8.set 0 (s8[0]! &&& m)).length = dbLen := by simp [hs8]
  rw [show dbLen = (s8.set 0 (s8[0]! &&& m)).length from hsl.symm, setSlice!_append _ _ _ _ hYl.symm]
  have : emLen - 1 = (s8.set 0 (s8[0]! &&& m) ++ h).length := by simp only [List.length_append, hsl]; omega
  rw [this, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  simp

section
variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B L max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

set_option maxHeartbeats 2000000 in
/-- EMSA-PSS-ENCODE: `encode_pss_sig` refuses a salt too long for `out`, and
otherwise writes RFC 8017's encoding of `M` with the salt it reads back from
the buffer `rng` filled, or fails as the draw does. -/
theorem encode_pss_sig_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) {T : Type} (rinst : mid.rng.RandomSource T) (hd : Draws rinst) (rng : T)
    (out : Slice U8) (em_bits : Usize) (hem : out.length = (em_bits.val + 7) / 8) (hem1024 : out.length ≤ 1024)
    (hash : Slice U8) (M : List Byte) (hmh : bv hash.val = H M) (s_len : Usize) (hsl : s_len.val ≤ 65535) :
    high.pkcs1.encode_pss_sig inst rinst out em_bits rng hash s_len ⦃ r =>
      match r.1 with
      | .Ok () => ∃ salt : List U8, salt.length = s_len.val ∧
          emsaPssEncode H L M (bv salt) em_bits.val = some (bv r.2.1.val)
      | .Err e => e = .RngFailed ∨ (out.length < L + s_len.val + 2 ∧ e = .KeyRejected .RsaModulus) ⦄ := by
  have hHL := hs.out.2.2.2.2
  have hmL : hash.length = L := by rw [← hHL M, ← hmh, bv_length]
  have hn : out.len.val = out.length := rfl
  have hhn : hash.len.val = L := hmL
  have hoL : out.length = out.val.length := rfl
  unfold high.pkcs1.encode_pss_sig
  simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, lift, bind_ok]
  have hcut := Usize.checked_sub_bv_spec out.len hash.len
  split
  · rename_i hnone
    rw [hnone] at hcut
    exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
  · rename_i non_hash_len hsome
    rw [hsome] at hcut
    obtain ⟨hHfit, hnH, _⟩ := hcut
    have hcut := Usize.checked_sub_bv_spec non_hash_len 1#usize
    split
    · rename_i hnone
      rw [hnone] at hcut
      exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
    · rename_i db_len hsome
      rw [hsome] at hcut
      obtain ⟨hDbfit, hdb, _⟩ := hcut
      have hcut := Usize.checked_sub_bv_spec db_len s_len
      split
      · rename_i hnone
        rw [hnone] at hcut
        exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
      · rename_i salt_start hsome
        rw [hsome] at hcut
        obtain ⟨hSaltfit, hss, _⟩ := hcut
        have hcut := Usize.checked_sub_bv_spec salt_start 1#usize
        split
        · rename_i hnone
          rw [hnone] at hcut
          exact (WP.spec_ok _).2 (Or.inr ⟨by scalar_tac, rfl⟩)
        · rename_i ps_len hsome
          rw [hsome] at hcut
          obtain ⟨hPsfit, hps, _⟩ := hcut
          have hge : L + s_len.val + 2 ≤ out.length := by scalar_tac
          have hpsv : ps_len.val = out.length - L - s_len.val - 2 := by scalar_tac
          have hssv : salt_start.val = out.length - L - 1 - s_len.val := by scalar_tac
          have hdbv : db_len.val = out.length - L - 1 := by scalar_tac
          step with get_mut_prefix_spec out ps_len (by omega) as ⟨psResult, back, ps, hpsResult, hpsl, _, hback⟩
          subst psResult
          step as ⟨ps0, hps0l, hps0v⟩
          have hps0L : ps0.length = ps_len.val := hps0l.trans hpsl
          have hpreL : (back (some ps0)).length = out.length := by
            show (back (some ps0)).val.length = out.val.length
            rw [hback ps0 hps0L, List.length_setSlice!]
          step with get_mut_byte_spec (back (some ps0)) ps_len (by omega) as ⟨sepResult, backSep, hsepResult, hbackSep⟩
          subst sepResult
          set Z0 := backSep (some 1#u8) with hZ0
          have hZ0l : Z0.length = out.length := by
            show Z0.val.length = out.val.length
            rw [hZ0, hbackSep, List.length_set]
            exact hpreL
          step with get_mut_range_spec Z0 salt_start db_len (by omega) (by omega) as
            ⟨saltResult, backSalt, salt, hsaltResult, _, hbackSalt⟩
          subst saltResult
          step with hd rng salt as ⟨r, rng1, salt1, hr⟩
          rcases r with ⟨⟩ | e
          · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            set Z := backSalt (some salt1) with hZ
            have hZl : Z.length = out.length := by
              show Z.val.length = out.val.length
              rw [hZ, hbackSalt]
              split
              · rw [List.length_setSlice!]
                exact hZ0l
              · exact hZ0l
            step with get_range_spec Z salt_start db_len (by omega) (by omega) as
              ⟨drawnResult, drawn, hdrawnResult, hdrawnl, hdrawnv⟩
            subst drawnResult
            have hdrawnL : drawn.val.length = s_len.val := by show drawn.length = _; omega
            step with hnew as ⟨ctx, hctx⟩
            let zero8 := (Array.repeat 8#usize 0#u8).to_slice
            have hzv : zero8.val = List.replicate 8 0#u8 := by
              simp only [zero8, Std.Array.to_slice, Array.repeat_val] <;> rfl
            have hzl : zero8.length = 8 := by
              show zero8.val.length = 8
              rw [hzv, List.length_replicate]
            step with hs.update [] ctx zero8 hctx (by simp only [List.length_nil, hzl]; omega)
              as ⟨ctx1, hctx1⟩
            step with hs.update zero8.val ctx1 hash hctx1 (by simp only [hzv, List.length_replicate]; omega)
              as ⟨ctx2, hctx2⟩
            have hhL : hash.val.length = L := hmL
            step with hs.update (zero8.val ++ hash.val) ctx2 drawn hctx2
              (by simp only [List.length_append, hzv, List.length_replicate]; omega) as ⟨ctx3, hctx3⟩
            step with hs.finish (zero8.val ++ hash.val ++ drawn.val) ctx3 hctx3
              (by simp only [List.length_append, hzv, List.length_replicate]; omega) as ⟨d, hdl, hdv⟩
            step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
            rw [hdl] at hshl
            have hhEq : sh.len = hash.len := by rw [UScalar.eq_equiv]; exact hshl.trans hhn.symm
            simp only [hhEq, massert, ite_true, bind_ok]
            step with get_mut_prefix_spec Z db_len (by omega) as ⟨dbResult, backDb, db, hdbResult, hdbL, hdbv', hbackDb⟩
            subst dbResult
            step with mgf1_xor_spec hs hnew hL sh (by omega) hash.len hhn db (by omega) as ⟨masked, hmaskedl, hmaskedv⟩
            have hmaskedL : masked.length = db_len.val := hmaskedl.trans hdbL
            set W := backDb (some masked) with hW
            have hWl : W.length = out.length := by
              show W.val.length = out.val.length
              rw [hW, hbackDb masked hmaskedL, List.length_setSlice!]
              exact hZl
            step as ⟨bits, hbits⟩ by scalar_tac
            step as ⟨excess, hexcess⟩ by scalar_tac
            step as ⟨mask, hmaskVal, _⟩ by scalar_tac
            step with get_mut_byte_spec W 0#usize (by scalar_tac) as ⟨topResult, backTop, htopResult, hbackTop⟩
            subst topResult
            dsimp only
            set V := backTop (some (W.val[0]! &&& mask)) with hV
            have hVl : V.length = out.length := by
              show V.val.length = out.val.length
              rw [hV, hbackTop, List.length_set]
              exact hWl
            have hcut := Usize.checked_sub_bv_spec out.len 1#usize
            split
            · rename_i hnone
              rw [hnone] at hcut
              scalar_tac
            · rename_i trailer hsome
              rw [hsome] at hcut
              obtain ⟨_, htrailer, _⟩ := hcut
              have htrailer' : trailer.val = out.length - 1 := by scalar_tac
              step with get_mut_range_spec V db_len trailer (by omega) (by omega) as
                ⟨hOutResult, backHash, hOut, hhOutResult, hhOutl, hbackHash⟩
              subst hOutResult
              have hcopyLen : hOut.length = sh.length := by omega
              step as ⟨copied, hcopied⟩
              have hshL : sh.val.length = L := hshl
              have hcopiedL : copied.length = trailer.val - db_len.val := by
                show copied.val.length = _
                rw [hcopied]
                omega
              set V' := backHash (some copied) with hV'
              have hV'v : V'.val = V.val.setSlice! db_len.val sh.val := by
                rw [hV', hbackHash, ite_eq_left hcopiedL, hcopied]
              have hV'l : V'.length = out.length := by
                show V'.val.length = out.val.length
                rw [hV'v, List.length_setSlice!]
                exact hVl
              step with get_mut_byte_spec V' trailer (by omega) as ⟨endResult, backEnd, hendResult, hbackEnd⟩
              subst endResult
              simp only [WP.spec_ok]
              refine ⟨drawn.val, hdrawnL, ?_⟩
              have hps0v' : ps0.val = List.replicate ps_len.val 0#u8 := by rw [hps0v, hpsl]
              have hpre : (back (some ps0)).val.take ps_len.val = List.replicate ps_len.val 0#u8 := by
                rw [hback ps0 hps0L]
                have hfit : 0 + ps0.val.length ≤ out.val.length := by
                  rw [hps0v', List.length_replicate, zero_add, ← hoL]
                  omega
                simpa only [hps0v', List.length_replicate, zero_add, List.take_zero, List.nil_append] using
                  take_setSlice! out.val ps0.val 0 hfit
              have hZ0pre : Z0.val.take salt_start.val = List.replicate ps_len.val 0#u8 ++ [1#u8] := by
                have hfit : ps_len.val < (back (some ps0)).val.length := by
                  change ps_len.val < (back (some ps0)).length
                  omega
                rw [hZ0, hbackSep, show salt_start.val = ps_len.val + 1 by omega, take_set_succ _ _ _ hfit, hpre]
              have hZpre : Z.val.take salt_start.val = List.replicate ps_len.val 0#u8 ++ [1#u8] := by
                have hfit : salt_start.val ≤ Z0.val.length := by
                  change salt_start.val ≤ Z0.length
                  omega
                rw [hZ, hbackSalt]
                split
                · rw [setSlice!_take_prefix _ _ _ hfit, hZ0pre]
                · exact hZ0pre
              have hDB : db.val = List.replicate ps_len.val 0#u8 ++ [1#u8] ++ drawn.val := by
                have htake : db.val = Z.val.take db_len.val := hdbv'
                have hslice : drawn.val = Z.val.slice salt_start.val db_len.val := hdrawnv
                rw [htake, take_eq_take_append_slice _ salt_start.val _ (by omega), hZpre, hslice]
              have hmaskedVLen : masked.val.length = db_len.val := hmaskedL
              have hWv : W.val = masked.val ++ Z.val.drop db_len.val := by
                have hfit : masked.val.length ≤ Z.val.length := by change masked.length ≤ Z.length; omega
                rw [hW, hbackDb masked hmaskedL, setSlice!_zero _ _ hfit, hmaskedVLen]
              have hfinal : (backEnd (some 188#u8)).val =
                  masked.val.set 0 (masked.val[0]! &&& mask) ++ sh.val ++ [188#u8] := by
                rw [hbackEnd, hV'v, hV, hbackTop, hWv, htrailer']
                exact pss_encoded Z.val masked.val sh.val db_len.val out.length mask hZl hmaskedL (by omega) (by omega)
              have hmask : mask.bv = BitVec.ofNat 8 (2 ^ (8 - (8 * out.length - em_bits.val)) - 1) := by
                apply BitVec.eq_of_toNat_eq
                rw [mask_toNat _ (by omega)]
                show mask.val = _
                rw [hmaskVal, hexcess, hbits, hn]
                rfl
              have hH' : bv sh.val = H (List.replicate 8 0x00 ++ H M ++ bv drawn.val) := by
                rw [hshv, hdv, ← hmh]
                have hz : (Array.repeat 8#usize 0#u8).to_slice.val = List.replicate 8 0#u8 := hzv
                simp [bv, hz]
              have hDBb : List.replicate (out.length - s_len.val - L - 2) (0x00 : Byte) ++ [0x01] ++ bv drawn.val =
                  bv db.val := by
                rw [hDB, show ps_len.val = out.length - s_len.val - L - 2 by omega]
                simp [bv, List.map_replicate]
              unfold emsaPssEncode
              have hsL : (bv drawn.val).length = s_len.val := by rw [bv_length, hdrawnL]
              dsimp only
              rw [hsL, ← hem, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
              congr 1
              rw [hfinal, ← hH', hDBb, show out.length - L - 1 = db.length by omega, ← hmaskedv, ← hmask,
                ← bv_set_head _ (by omega)]
              simp [bv]
          · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            left
            exact hr e rfl

end

/-- `PssSalt::len` is the salt length it names. -/
theorem pss_salt_len_of (salt : high.rsa.PssSalt) (em_len h_len : Usize) (hh : h_len.val ≤ 64)
    (hem : em_len.val ≤ 1024) :
    high.rsa.PssSalt.len salt em_len h_len ⦃ x => x.val = pssSaltLen em_len.val h_len.val salt ∧ x.val ≤ 65535 ⦄ := by
  unfold high.rsa.PssSalt.len
  cases salt with
  | Hash =>
    show (ok h_len : Result Usize) ⦃ x => _ ⦄
    simp only [WP.spec_ok, pssSaltLen]
    exact ⟨trivial, by omega⟩
  | Max =>
    show (do
      let i ← h_len + 2#usize
      ok (core.num.Usize.saturating_sub em_len i) : Result Usize) ⦃ x => _ ⦄
    step as ⟨i, hi⟩
    simp only [pssSaltLen]
    rw [usize_saturating_sub_val, hi]
    omega
  | Len l =>
    show core.convert.IntoFrom.into core.convert.FromUsizeU16 l ⦃ x => _ ⦄
    simp only [core.convert.IntoFrom.into, WP.spec_ok, pssSaltLen, core.convert.num.FromUsizeU16.from_val_eq]
    exact ⟨trivial, by scalar_tac⟩

section
variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B L max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

/-- `_sign_pss`, given a buffer at least as long as the modulus, refuses a
salt too long for its encoded message and a failed draw, and otherwise signs
the EMSA-PSS encoding of `message` with the salt it reads back from the
buffer the draw filled. -/
theorem sign_pss_core_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (hd : Draws mid.rng.SystemRandom.Insts.RindMidRngRandomSource)
    (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → MontProducts key.p.used.val ∧
      (key.p.used.val = 16 ∨ key.p.used.val = 32) ∧ NoRsazPair key.p.used.val)
    (salt : high.rsa.PssSalt) (signature message : Slice U8) (hm : message.length ≤ max)
    (hroom : octetLen (keyN key) ≤ signature.length) :
    high.rsa.SigningKey._sign_pss inst key salt signature message ⦃ r sig' =>
      (∃ e, r = .Err e ∧ (e = .RngFailed ∨ (e = .KeyRejected .RsaModulus ∧
        ((keyN key).size - 1 + 7) / 8 < L + pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt + 2))) ∨
      ∃ salt' : List U8, salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt ∧
        ∃ EM : List U8, emsaPssEncode H L (bv message.val) (bv salt') ((keyN key).size - 1) = some (bv EM) ∧
          SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  have hpub := hinv.1
  obtain ⟨-, hk, hodd, -, -, -, -, -, hs2, -, hbits⟩ := hpub
  have hL64 : L ≤ 64 := hs.out.2.1
  unfold high.rsa.SigningKey._sign_pss mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv.1 as ⟨k, hkv⟩
  split
  · rename_i hlt
    exfalso
    have h1 : signature.len.val < k.val := hlt
    have h2 : signature.len.val = signature.length := rfl
    unfold keyN at hroom
    omega
  · step with hs.hash_spec message hm as ⟨d, hdl, hdv⟩
    unfold mid.rsa_priv.RsaPrivateKey.modulus_len_bits mid.rsa_pub.RsaPublicKey.modulus_len_bits
    simp only [bind_ok]
    step as ⟨em_bits, hemb⟩
    have hemb' : em_bits.val = (keyN key).size - 1 := by rw [hemb, hbits]
    unfold core.num.Usize.div_ceil
    simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok]
    step as ⟨em1, _b, hem1, hem1l, _⟩
    have hemL : em1.length = ((keyN key).size - 1 + 7) / 8 := by rw [hem1l, hemb']; omega
    step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
    rw [hdl] at hshl
    step with pss_salt_len_of salt em1.len sh.len (by show sh.length ≤ 64; omega)
      (by show em1.length ≤ 1024; rw [hemL]; unfold keyN; omega) as ⟨sl, hslv, hslb⟩
    have hslv' : sl.val = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt := by
      rw [hslv, show em1.len.val = em1.length from rfl, hemL, show sh.len.val = sh.length from rfl, hshl]
    have hHL := hs.out.2.2.2.2
    step with encode_pss_sig_spec hs hnew hL hmax _ hd () em1 em_bits (by rw [hemL, hemb'])
      (by rw [hemL]; unfold keyN; omega) sh (bv message.val) (by rw [hshv, hdv]) sl hslb as ⟨r, em2, hr⟩
    rcases r with ⟨⟩ | e
    · obtain ⟨salt', hsl', henc⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, low.ct.public_slice]
      obtain ⟨hEMl, hEMlt⟩ := emsaPssEncode_lt H L hL hHL _ _ _ _ henc
      rw [bv_length] at hEMl
      have hlt : beNat em2.val < keyN key := by
        rw [← os2ip_bv]
        calc _ < 2 ^ ((keyN key).size - 1) := by rw [← hemb']; exact hEMlt
          _ ≤ keyN key := two_pow_size_le _ (by unfold keyN; omega)
      have hem2L : em2.val.length ≤ 1024 := by rw [hEMl, hemb']; unfold keyN; omega
      step with posint_from_bytes_spec em2 (beNat_lt_8192 _ hem2L) as ⟨r, c, hr, hcu, hcz, hcv, _⟩
      subst hr
      simp only [bind_ok]
      step with private_op_spec havx t hadx hifma key hinv hPn hcrt c hcu hcz as ⟨r1, hr1⟩
      have henc' : emsaPssEncode H L (bv message.val) (bv salt') ((keyN key).size - 1) = some (bv em2.val) := by
        rw [← hemb']; exact henc
      have hsl'' : salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt := by rw [hsl', hslv']
      cases r1 with
      | Err e =>
        simp only [PrivateOpResult] at hr1
        rcases hr1 with ⟨-, hge⟩ | ⟨rfl, -, hne⟩
        · exfalso; unfold keyN at hlt; rw [hcv] at hge; omega
        · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          refine (WP.spec_ok _).mpr ?_
          simp only [WP.uncurry'_pair]
          exact Or.inr ⟨salt', hsl'', em2.val, henc', ⟨rfl, by rw [hcv] at hne; exact hne⟩, fun s h => nomatch h⟩
      | Ok sv =>
        obtain ⟨-, hsu, hsv, hchk⟩ := hr1
        simp only [low.ct.into_public, bind_ok]
        have hsN : wordsNat (lowWords sv sv.used) < keyN key := by
          rw [hsv]; exact keyRsasp1_lt key hinv _
        step with to_signature_spec key hinv.1 sv (by rw [hsu]; exact hk) hsN signature hroom
          as ⟨r2, sig', s, hr2, hsl, hsb, hsig'l, hsig'v⟩
        subst hr2
        refine Or.inr ⟨salt', hsl'', em2.val, henc', ?_,
          fun s' h => by injection h with h; subst h; exact ⟨hsig'l, hsig'v⟩⟩
        simp only [SignedAs]
        refine ⟨?_, by rw [hcv] at hchk; exact hchk⟩
        rw [← hcv, ← hsv, ← hsb, ← hsl, i2osp_beNat]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine (WP.spec_ok _).mpr ?_
      simp only [WP.uncurry'_pair]
      left
      refine ⟨e, rfl, ?_⟩
      rcases hr with h | ⟨hl, he⟩
      · exact Or.inl h
      · right; refine ⟨he, ?_⟩; rw [hemL, hslv'] at hl; exact hl

end

/-- RSASSA-PSS-SIGN with SHA-256 and MGF1 with SHA-256: `sign_pss_sha256`
signs the EMSA-PSS encoding of `message` with a salt of the length `salt`
names, which the system random source drew, or refuses a salt too long for
the modulus, a failed draw, or what `private_op`'s fault check refuses. -/
theorem sign_pss_sha256_spec (h : Runs) (hb : Sha256Blocks) (hfill : Fills)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → MontProducts key.p.used.val ∧
      (key.p.used.val = 16 ∨ key.p.used.val = 32) ∧ NoRsazPair key.p.used.val)
    (salt : high.rsa.PssSalt) (signature message : Slice U8) (hm : message.length ≤ maxInput)
    (hroom : octetLen (keyN key) ≤ signature.length) :
    high.rsa.SigningKey.sign_pss_sha256 key salt signature message ⦃ r sig' =>
      (∃ e, r = .Err e ∧ (e = .RngFailed ∨ (e = .KeyRejected .RsaModulus ∧
        ((keyN key).size - 1 + 7) / 8 < 32 + pssSaltLen (((keyN key).size - 1 + 7) / 8) 32 salt + 2))) ∨
      ∃ salt' : List U8, salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) 32 salt ∧
        ∃ EM : List U8, emsaPssEncode sha256.hash 32 (bv message.val) (bv salt') ((keyN key).size - 1) =
            some (bv EM) ∧
          SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  unfold high.rsa.SigningKey.sign_pss_sha256
  step with new_secret_spec h
  exact sign_pss_core_spec (sha256_hashSpec hb) sha256_ctx_new_spec (by decide) maxInput_ge (system_draws hfill)
    h.2.2.2 t hadx hifma key hinv hPn hcrt salt signature message hm hroom

/-! ## The signing key's public key and width -/

/-- A private key's public key is a copy of its own. -/
theorem priv_public_key_spec (key : mid.rsa_priv.RsaPrivateKey) :
    mid.rsa_priv.RsaPrivateKey.public_key key ⦃ vk => vk = key.public ⦄ := by
  unfold mid.rsa_priv.RsaPrivateKey.public_key mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone
  step*
  subst a_post
  simp [core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, lift, WP.spec_ok]

/-- A signing key's public key is its own. -/
theorem signing_public_key_spec (hrun : Runs) (key : high.rsa.SigningKey) :
    high.rsa.SigningKey.public_key key ⦃ vk => vk = key.public ⦄ := by
  unfold high.rsa.SigningKey.public_key
  step with new_public_spec hrun
  step with priv_public_key_spec key as ⟨vk, hvk⟩
  exact hvk

/-- A signing key's modulus's length in bytes. -/
theorem signing_modulus_len_bytes_spec (hrun : Runs) (key : high.rsa.SigningKey) (hinv : PubKeyInv key.public) :
    high.rsa.SigningKey.modulus_len_bytes key ⦃ k => k.val = octetLen (keyN key) ⦄ := by
  unfold high.rsa.SigningKey.modulus_len_bytes
  step with new_public_spec hrun
  step with priv_public_key_spec key as ⟨vk, hvk⟩
  subst hvk
  exact modulus_len_bytes_spec key.public hinv

/-- A public key meeting `PubKeyInv` is the RSA public key its modulus and
exponent are, in exactly the modulus's words. -/
theorem keyLoaded_of_inv (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key) :
    KeyLoaded key (wordsNat (lowWords key.nInt key.nInt.used)) key.e.val := by
  refine ⟨hinv, rfl, rfl, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbits⟩ := hinv
  change key.wU.val = _
  rw [wU_val, hbits]

end rind.x86_64
