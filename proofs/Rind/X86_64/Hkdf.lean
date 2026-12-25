module
public import Rind.X86_64.Kdf.Funs
public import Rind.X86_64.HmacApi
public import Rind.X86_64.ChaChaQuic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# HKDF's API, `high::hkdf`

`Salt::extract` is RFC 5869's HKDF-Extract and `Prk::fill` its HKDF-Expand,
over HMAC with any of `high::hmac`'s hashes, down to `Rind.X86_64.HmacApi`.
`Salt`, `Prk`, and `KeyType` are translated in the second Aeneas pass.
`admin/prove` writes the aarch64 proof from this file by renaming the target.
-/

namespace rind.x86_64.kdf
open SharedStaticAlgorithm.Insts
open rind.x86_64.chacha20 (mid.chacha20.ChaCha20)

/-! ## Output of whole blocks

HKDF-Expand and PBKDF2 both write the first `L` bytes of `T(1) | T(2) | ...`
one `n`-byte block at a time. -/

theorem bv_append (x y : List U8) : bv (x ++ y) = bv x ++ bv y := List.map_append

theorem bv_take (x : List U8) (n : Nat) : bv (x.take n) = (bv x).take n := List.map_take ..

/-- `T(1) | ... | T(j)`. -/
def blocksOut (T : Nat → List Byte) (j : Nat) : List Byte :=
  (List.range j).flatMap fun i => T (i + 1)

section
variable (T : Nat → List Byte) (n : Nat) (hT : ∀ i, (T (i + 1)).length = n)

theorem blocksOut_succ (j : Nat) : blocksOut T (j + 1) = blocksOut T j ++ T (j + 1) := by
  simp [blocksOut, List.range_succ, List.flatMap_append]

include hT in
theorem blocksOut_length (j : Nat) : (blocksOut T j).length = j * n := by
  induction j with
  | zero => simp [blocksOut]
  | succ j ih => rw [blocksOut_succ, List.length_append, ih, hT]; ring

include hT in
theorem blocksOut_take (L j d : Nat) (hj : L ≤ j * n) :
    (blocksOut T (j + d)).take L = (blocksOut T j).take L := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, blocksOut_succ, List.take_append_of_le_length
      (by rw [blocksOut_length T n hT]; nlinarith), ih]

theorem ceilDiv_ge (L : Nat) (hn : 0 < n) : L ≤ (L + n - 1) / n * n := by
  have h1 := Nat.div_add_mod (L + n - 1) n
  have h2 := Nat.mod_lt (L + n - 1) hn
  rw [Nat.mul_comm] at h1
  omega

theorem ceilDiv_le (L j : Nat) (hn : 0 < n) (h : L ≤ j * n) : (L + n - 1) / n ≤ j := by
  have : (L + n - 1) / n < j + 1 := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.add_mul, one_mul]
    omega
  omega

include hT in
/-- Once `j` blocks cover the output, it is the first `L` bytes of `ceil(L / n)` blocks. -/
theorem prefix_done (hn : 0 < n) (out : List Byte) (j : Nat) (hL : out.length ≤ j * n)
    (hpre : out.take (j * n) = (blocksOut T j).take out.length) :
    out = (blocksOut T ((out.length + n - 1) / n)).take out.length := by
  have hK := ceilDiv_le n out.length j hn hL
  calc out = out.take (j * n) := (List.take_of_length_le hL).symm
    _ = (blocksOut T j).take out.length := hpre
    _ = _ := by
      rw [show j = (out.length + n - 1) / n + (j - (out.length + n - 1) / n) by omega,
        blocksOut_take T n hT _ _ _ (ceilDiv_ge n _ hn)]

include hT in
/-- Writing block `c' + 1`, cut to what is left of the output, at its offset. -/
theorem prefix_step (out blk : List U8) (c' : Nat) (hoff : c' * n < out.length)
    (hbl : blk.length = n) (hblk : bv blk = T (c' + 1))
    (hpre : (bv out).take (c' * n) = (blocksOut T c').take out.length) :
    (bv (out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n))))).take ((c' + 1) * n) =
      (blocksOut T (c' + 1)).take out.length := by
  have hOl := blocksOut_length T n hT c'
  rw [← bv_take, blocksOut_succ, List.take_append, hOl,
    List.take_of_length_le (l := blocksOut T c') (by rw [hOl]; omega)]
  have hs'l : (blk.take (min n (out.length - c' * n))).length = min n (out.length - c' * n) := by
    simp only [List.length_take, hbl]; omega
  have h1 := take_setSlice! out (blk.take (min n (out.length - c' * n))) (c' * n)
    (by rw [hs'l]; omega)
  rw [hs'l] at h1
  have hsetl : (out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n)))).length =
      out.length := by
    simp [List.length_setSlice!]
  have htake : (out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n)))).take
      ((c' + 1) * n) = out.take (c' * n) ++ blk.take (min n (out.length - c' * n)) := by
    rw [← h1]
    by_cases hcase : n ≤ out.length - c' * n
    · rw [show c' * n + min n (out.length - c' * n) = (c' + 1) * n by
        rw [Nat.add_mul, one_mul]; omega]
    · have e1 : (out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n)))).take
          ((c' + 1) * n) = out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n))) :=
        List.take_of_length_le (by rw [hsetl, Nat.add_mul, one_mul]; omega)
      have e2 : (out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n)))).take
          (c' * n + min n (out.length - c' * n)) =
          out.setSlice! (c' * n) (blk.take (min n (out.length - c' * n))) :=
        List.take_of_length_le (by rw [hsetl]; omega)
      rw [e1, e2]
  rw [htake, bv_append, bv_take, hpre, List.take_of_length_le (by rw [hOl]; omega),
    bv_take, hblk]
  congr 1
  rw [← List.take_take, List.take_of_length_le (l := List.take _ _)
    (by simp only [List.length_take, hT]; omega)]

end

/-! ## HKDF-Expand's blocks -/

section
variable (prf : List Byte → List Byte → List Byte) (prk info : List Byte)

/-- HKDF-Expand's `T(i)`. -/
def hkdfT : Nat → List Byte
  | 0 => []
  | i + 1 => prf prk (hkdfT i ++ info ++ [BitVec.ofNat 8 (i + 1)])

theorem hkdf_fold (j : Nat) :
    (List.range j).foldl (fun (acc : List Byte × List Byte) i =>
      let t := prf prk (acc.1 ++ info ++ [BitVec.ofNat 8 (i + 1)])
      (t, acc.2 ++ t)) ([], []) = (hkdfT prf prk info j, blocksOut (hkdfT prf prk info) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih, blocksOut_succ]
    rfl

theorem hkdfExpand_eq (n L : Nat) :
    hkdfExpand prf n prk info L = (blocksOut (hkdfT prf prk info) ((L + n - 1) / n)).take L := by
  simp only [hkdfExpand, hkdf_fold]

end

/-! ## `Prk::expand_into` -/

/-- `info`'s parts, joined. -/
def infoBytes (info : Slice (Slice U8)) : List U8 := info.val.flatMap (·.val)

/-- `update_parts` gives the state each part from `i` on. -/
theorem update_parts_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (key : List Byte)
    (parts : Slice (Slice U8)) (d : Nat) :
    ∀ (s : high.hmac.Streaming) (p : List U8) (i : Usize),
      parts.length - i.val = d → StreamOf a key p s →
      hmacBlock a + p.length + ((parts.val.drop i.val).flatMap (·.val)).length ≤ maxInput →
      high.hkdf.update_parts s parts i ⦃ s' =>
        StreamOf a key (p ++ (parts.val.drop i.val).flatMap (·.val)) s' ⦄ := by
  induction d with
  | zero =>
    intro s p i hd hs _
    unfold high.hkdf.update_parts
    have hge : ¬ i < Slice.len parts := by
      simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le (by simp only [Slice.length] at hd; omega)]
    simpa using hs
  | succ d ih =>
    intro s p i hd hs hm
    have hlt : i.val < parts.length := by omega
    have hlt' : i < Slice.len parts := by
      simp only [UScalar.lt_equiv, Slice.len_val]; omega
    unfold high.hkdf.update_parts
    simp only [hlt', ↓reduceIte]
    step as ⟨x, hx⟩
    have hdrop : parts.val.drop i.val = x :: parts.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa only [Slice.length] using hlt), hx]
    rw [hdrop, List.flatMap_cons] at hm ⊢
    simp only [List.length_append] at hm
    apply WP.spec_bind (stream_update_spec a hr key p s hs x (by
      simp only [Slice.length]; omega))
    intro s' hs'
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (ih s' _ i2 (by omega) hs' (by
      rw [hi2, List.length_append]; omega))
    intro s'' h
    rwa [hi2, List.append_assoc] at h

section
variable (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte) (info : Slice (Slice U8))
  (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)

/-- `t` holds HKDF-Expand's block `i`. -/
def BlockIs (i : Nat) (t : high.digest.Digest) : Prop :=
  outLen t.id = tagLen a ∧
    digestBytes t = hkdfT (hmacOf a) prk (bv (infoBytes info)) i

include hr hinfo in
/-- `finish_block` gives block `i + 1` from a state that holds block `i`. -/
theorem finish_block_spec (ctx : high.hmac.Streaming) (p : List U8) (i : Nat) (c : U8)
    (hc : c.val = i + 1) (hctx : StreamOf a prk p ctx) (hpl : p.length ≤ tagLen a)
    (hp : bv p = hkdfT (hmacOf a) prk (bv (infoBytes info)) i) :
    high.hkdf.finish_block ctx info c ⦃ r => BlockIs a prk info (i + 1) r.1 ⦄ := by
  have hparts : (info.val.drop (0#usize).val).flatMap (·.val) = infoBytes info := by
    simp [infoBytes]
  have hs : (Array.to_slice (Array.make 1#usize [c])).val = [c] := rfl
  unfold high.hkdf.finish_block
  apply WP.spec_bind (update_parts_spec a hr prk info _ ctx p 0#usize rfl hctx (by
    rw [hparts]; omega))
  intro ctx1 hctx1
  rw [hparts] at hctx1
  simp only [lift, bind_ok]
  apply WP.spec_bind (stream_update_spec a hr prk _ ctx1 hctx1 _ (by
    simp only [Slice.length, hs, List.length_append, List.length_singleton]; omega))
  intro ctx2 hctx2
  rw [hs] at hctx2
  apply WP.spec_bind (stream_finish_spec a hr prk _ ctx2 hctx2 (by
    simp only [List.length_append, List.length_singleton]; omega))
  rintro t ⟨hl, hb⟩
  simp only [WP.spec_ok]
  refine ⟨hl, ?_⟩
  have hcb : bv [c] = [BitVec.ofNat 8 (i + 1)] := by
    show [c.bv] = _
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hc]
    exact (Nat.mod_eq_of_lt c.bv.isLt).symm
  rw [hb, hkdfT, ← hp, bv_append, bv_append, hcb]

include hr hinfo in
/-- `Prk::next_block` replaces block `i` with block `i + 1`. -/
theorem next_block_spec (k : high.hmac.Key) (hk : KeyOf a prk k) (t : high.digest.Digest)
    (i : Nat) (ht : BlockIs a prk info i t) (c : U8) (hc : c.val = i + 1) :
    high.hkdf.Prk.next_block k info t c ⦃ t' => BlockIs a prk info (i + 1) t' ⦄ := by
  obtain ⟨htl, htb⟩ := ht
  unfold high.hkdf.Prk.next_block
  apply WP.spec_bind (key_start_spec a hr prk k hk)
  intro ctx hctx
  step with digest_as_ref_spec t as ⟨s, hsl, hsb⟩
  have hsl' : s.length = tagLen a := by rw [hsl, htl]
  apply WP.spec_bind (stream_update_spec a hr prk [] ctx hctx s (by
    simp only [List.length_nil]; omega))
  intro ctx1 hctx1
  rw [List.nil_append] at hctx1
  apply WP.spec_bind (finish_block_spec a hr prk info hinfo ctx1 s.val i c hc hctx1
    (by simp only [Slice.length] at hsl'; omega) (by rw [hsb, htb]))
  rintro ⟨t', _⟩ h
  exact (WP.spec_ok _).mpr h

include hr hinfo in
/-- `Prk::write_blocks` fills `out` from `offset` on, given that it holds the
blocks before `counter` and `block` is that one. -/
theorem write_blocks_spec (k : high.hmac.Key) (hk : KeyOf a prk k) (m : Nat) :
    ∀ (i : Nat) (c : U8) (offset : Usize) (t : high.digest.Digest) (out : Slice U8),
      out.length - offset.val = m → c.val = i + 1 → offset.val = i * tagLen a →
      offset.val ≤ out.length → out.length ≤ 255 * tagLen a → BlockIs a prk info (i + 1) t →
      (bv out.val).take (i * tagLen a) =
        (blocksOut (hkdfT (hmacOf a) prk (bv (infoBytes info))) i).take out.length →
      high.hkdf.Prk.write_blocks k info out offset t c ⦃ r =>
        r.1.length = out.length ∧
          bv r.1.val = (blocksOut (hkdfT (hmacOf a) prk (bv (infoBytes info)))
            ((out.length + tagLen a - 1) / tagLen a)).take out.length ⦄ := by
  have hn := tagLen_pos a
  have hTlen : ∀ i, (hkdfT (hmacOf a) prk (bv (infoBytes info)) (i + 1)).length = tagLen a :=
    fun i => hmacOf_length a prk _ hr
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i c offset t out hm hc hoff hle hL ht hpre
  obtain ⟨htl, htb⟩ := id ht
  unfold high.hkdf.Prk.write_blocks
  step with digest_as_ref_spec t as ⟨tag, htagl, htagb⟩
  have htag : tag.val.length = tagLen a := by
    simpa only [Slice.length, htl] using htagl
  have hT1 : bv tag.val = hkdfT (hmacOf a) prk (bv (infoBytes info)) (i + 1) := by rw [htagb, htb]
  step as ⟨i2, hi2⟩
  simp only [lift, bind_ok]
  have hlen : (core.cmp.impls.OrdUsize.min (Slice.len tag) i2).val =
      min (tagLen a) (out.length - i * tagLen a) := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, hi2, Slice.len_val, hoff]
    simp only [Slice.length, htag]
  step as ⟨next, hnext⟩
  step as ⟨s, back, hsv, hsl, hback⟩
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2⟩
  · rw [hsl, hs1l]; omega
  have hs1 : s1.val = tag.val.take (min (tagLen a) (out.length - i * tagLen a)) := by
    rw [hs1v, List.slice, List.drop_zero, Nat.sub_zero, hlen]
  have houtl : (back s2).length = out.length := by rw [hback, Slice.setSlice!_length]
  have hpre' : i * tagLen a < out.length →
      (bv (back s2).val).take ((i + 1) * tagLen a) =
        (blocksOut (hkdfT (hmacOf a) prk (bv (infoBytes info))) (i + 1)).take out.length := by
    intro h
    rw [hback, Slice.setSlice!_val, hs2, hs1, hoff]
    exact prefix_step _ _ hTlen out.val tag.val i h htag hT1 hpre
  have hmul : (i + 1) * tagLen a = i * tagLen a + tagLen a := by ring
  split
  · rename_i hlt
    simp only [UScalar.lt_equiv, Slice.len_val, houtl] at hlt
    have hi : i + 2 ≤ 255 := by
      by_contra h
      have : 255 * tagLen a ≤ (i + 1) * tagLen a := Nat.mul_le_mul_right _ (by omega)
      omega
    step as ⟨c1, hc1⟩
    apply WP.spec_bind (next_block_spec a hr prk info hinfo k hk t (i + 1) ht c1 (by omega))
    intro t' ht'
    have := ih (out.length - next.val) (by omega) (i + 1) c1 next t' (back s2)
      (by rw [houtl]) (by omega) (by omega) (by rw [houtl]; omega) (by rw [houtl]; exact hL) ht'
      (by rw [houtl]; exact hpre' (by omega))
    rwa [houtl] at this
  · rename_i hge
    simp only [UScalar.lt_equiv, Slice.len_val, houtl] at hge
    simp only [WP.spec_ok]
    refine ⟨houtl, ?_⟩
    have hbl : (bv (back s2).val).length = out.length := by rw [bv_length]; exact houtl
    by_cases h0 : i * tagLen a < out.length
    · have := prefix_done _ _ hTlen hn (bv (back s2).val) (i + 1) (by rw [hbl]; omega)
        (by rw [hbl]; exact hpre' h0)
      rwa [hbl] at this
    · -- Nothing is left to write, as when `out` is empty.
      have hb : back s2 = out := by
        have h1 : s2.val = [] := by
          rw [hs2, hs1, show out.length - i * tagLen a = 0 by omega, Nat.min_zero, List.take_zero]
        apply Slice.eq_iff _ _ |>.mpr
        rw [hback, Slice.setSlice!_val, h1]
        simp [List.setSlice!]
      have := prefix_done _ _ hTlen hn (bv out.val) i (by rw [bv_length]; exact Nat.not_lt.mp h0)
        (by rw [bv_length]; exact hpre)
      rw [hb]
      rwa [bv_length] at this

end

/-- `Prk::expand_into` fills `out` with HKDF-Expand's output. -/
theorem expand_into_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) (out : Slice U8)
    (hL : out.length ≤ 255 * tagLen a) :
    high.hkdf.Prk.expand_into k info out ⦃ r => r.length = out.length ∧
      bv r.val = hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) out.length ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := id hr
  unfold high.hkdf.Prk.expand_into
  rw [he, bind_ok]
  apply WP.spec_bind (key_start_spec a hr prk k hk)
  intro ctx hctx
  apply WP.spec_bind (finish_block_spec a hr prk info hinfo ctx [] 0 1#u8 rfl hctx (by simp) rfl)
  rintro ⟨t, _⟩ ht
  apply WP.spec_bind (write_blocks_spec a hr prk info hinfo k hk _ 0 1#u8 0#usize t out rfl rfl
    (by simp) (by simp) hL ht (by simp [blocksOut]))
  rintro ⟨r, _⟩ ⟨h1, h2⟩
  exact (WP.spec_ok _).mpr ⟨h1, by rw [h2, hkdfExpand_eq]⟩

/-- `Prk::fill` fills `out` with HKDF-Expand's output when it is at most 255
blocks, and refuses it otherwise, leaving it as it was. -/
theorem prk_fill_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) (out : Slice U8) :
    high.hkdf.Prk.fill k info out ⦃ r =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) out.length
      else r = (.Err .WrongLength, out) ⦄ := by
  obtain ⟨m, hm, hmv⟩ := tagLen_eq a
  have hm64 : tagLen a ≤ 64 := by cases a <;> decide
  unfold high.hkdf.Prk.fill
  simp only [key_algorithm_eq hk, hm, bind_ok]
  step as ⟨i2, hi2⟩
  split
  · rename_i hgt
    simp only [GT.gt, UScalar.lt_equiv, Slice.len_val] at hgt
    simp only [WP.spec_ok]
    rw [ite_eq_right (by omega)]
    trivial
  · rename_i hle
    simp only [GT.gt, UScalar.lt_equiv, Slice.len_val, not_lt] at hle
    have hL : out.length ≤ 255 * tagLen a := by omega
    apply WP.spec_bind (expand_into_spec a hr prk k hk info hinfo out hL)
    rintro r ⟨h1, h2⟩
    simp only [WP.spec_ok]
    rw [ite_eq_left hL]
    exact ⟨trivial, h1, h2⟩

/-- `Salt::new` keys HMAC with the salt. -/
theorem salt_new_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (salt : Slice U8)
    (hs : salt.length ≤ maxInput) :
    high.hkdf.Salt.new a salt ⦃ k => KeyOf a (bv salt.val) k ⦄ := by
  unfold high.hkdf.Salt.new
  apply WP.spec_bind (key_new_spec a hr salt hs)
  intro k hk
  simpa using hk

/-- `Prk::new` keys HMAC with the bytes, which are the PRK. -/
theorem prk_new_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (bytes : Slice U8)
    (hb : bytes.length ≤ maxInput) :
    high.hkdf.Prk.new a bytes ⦃ k => KeyOf a (bv bytes.val) k ⦄ := by
  unfold high.hkdf.Prk.new
  apply WP.spec_bind (key_new_spec a hr bytes hb)
  intro k hk
  simpa using hk

/-- `Salt::extract` is HKDF-Extract: the PRK is HMAC of the secret under the salt. -/
theorem salt_extract_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (salt : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a salt k) (secret : Slice U8)
    (hm : hmacBlock a + secret.length ≤ maxInput) :
    high.hkdf.Salt.extract k secret ⦃ prk =>
      KeyOf a (hkdfExtract (hmacOf a) salt (bv secret.val)) prk ⦄ := by
  have hsign := sign_spec a hr salt k hk secret hm
  have hnew := key_new_spec a hr
  obtain ⟨⟨e, he⟩, -⟩ := hr
  unfold high.hkdf.Salt.extract
  rw [he, bind_ok]
  apply WP.spec_bind hsign
  rintro d ⟨hdl, hdb⟩
  rw [key_algorithm_eq hk, bind_ok]
  unfold high.hmac.Tag.Insts.CoreConvertAsRefSliceU8.as_ref
  step with digest_as_ref_spec d as ⟨s, hsl, hsb⟩
  apply WP.spec_bind (hnew s (by
    have h64 : tagLen a ≤ 64 := by cases a <;> decide
    rw [hsl, hdl]; unfold maxInput; scalar_tac))
  intro prk hprk
  simp only [WP.spec_ok]
  rw [hsb, hdb] at hprk
  exact hprk

/-- HKDF in rind's calls: `Salt::new(a, salt).extract(ikm).fill(info, out)`
fills `out` with RFC 5869's HKDF-Expand of HKDF-Extract's PRK, for an `out` of
at most 255 blocks. -/
theorem hkdf_fill (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (salt ikm : Slice U8) (info : Slice (Slice U8)) (out : Slice U8)
    (hs : salt.length ≤ maxInput) (hm : hmacBlock a + ikm.length ≤ maxInput)
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)
    (hL : out.length ≤ 255 * tagLen a) :
    ((do
      let s ← high.hkdf.Salt.new a salt
      let prk ← high.hkdf.Salt.extract s ikm
      high.hkdf.Prk.fill prk info out) :
      Result ((core.result.Result Unit error.Error) × Slice U8)) ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.val = hkdfExpand (hmacOf a) (tagLen a)
        (hkdfExtract (hmacOf a) (bv salt.val) (bv ikm.val)) (bv (infoBytes info)) out.length ⦄ := by
  apply WP.spec_bind (salt_new_spec a hr salt hs)
  intro s hsk
  apply WP.spec_bind (salt_extract_spec a hr _ s hsk ikm hm)
  intro prk hprk
  apply WP.spec_mono (prk_fill_spec a hr _ prk hprk info hinfo out)
  intro r hr'
  rw [ite_eq_left hL] at hr'
  exact ⟨hr'.1, hr'.2.2⟩

/-- HKDF-Expand alone, from a PRK the caller holds: `Prk::new(a, prk).fill(info, out)`
fills `out` with RFC 5869's HKDF-Expand of `prk`, for an `out` of at most 255
blocks. -/
theorem prk_new_fill (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : Slice U8) (info : Slice (Slice U8)) (out : Slice U8) (hp : prk.length ≤ maxInput)
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)
    (hL : out.length ≤ 255 * tagLen a) :
    ((do
      let k ← high.hkdf.Prk.new a prk
      high.hkdf.Prk.fill k info out) :
      Result ((core.result.Result Unit error.Error) × Slice U8)) ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.val = hkdfExpand (hmacOf a) (tagLen a)
        (bv prk.val) (bv (infoBytes info)) out.length ⦄ := by
  apply WP.spec_bind (prk_new_spec a hr prk hp)
  intro k hk
  apply WP.spec_mono (prk_fill_spec a hr _ k hk info hinfo out)
  intro r hr'
  rw [ite_eq_left hL] at hr'
  exact ⟨hr'.1, hr'.2.2⟩

/-! ## Typed expansion

The sealed algorithm chooses a length that fits the stack buffer and the
255-block limit. Its constructor receives exactly those HKDF-Expand bytes. -/

/-- Expansion supplies the constructor with its exact number of derived bytes. -/
theorem prk_expand_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)
    {L O : Type} (inst : high.hkdf.KeyType L O) (alg : L) (m : Usize) (n : Nat)
    (hlen : inst.key_len alg () = ok m) (hm : m.val = n) (hn : n ≤ 64)
    {P : O → Prop}
    (makeKey : ∀ bytes : Slice U8, bytes.length = n →
      bv bytes.val = hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) n →
      inst.from_bytes alg () bytes ⦃ key => P key ⦄) :
    high.hkdf.Prk.expand inst k info alg ⦃ key => P key ⦄ := by
  have hpos := tagLen_pos a
  unfold high.hkdf.Prk.expand
  simp only [hlen, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 64#usize 0#u8)
    { «end» := m } (by scalar_tac))
  rintro ⟨bytes, back⟩ ⟨-, hb, -⟩
  have hblen : bytes.length = n := by rw [hb]; exact hm
  apply WP.spec_bind (expand_into_spec a hr prk k hk info hinfo bytes (by rw [hblen]; omega))
  rintro bytes' ⟨hl, hbv⟩
  rw [hblen] at hl hbv
  exact makeKey bytes' hl hbv

/-- `high::hmac::Key` from `Prk::expand` keys HMAC under `a` with the
`tag_len` bytes of HKDF-Expand. -/
theorem expand_hmac_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) :
    high.hkdf.Prk.expand RindHighHkdfKeyTypeKey k info a ⦃ key =>
      KeyOf a (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (tagLen a)) key ⦄ := by
  obtain ⟨m, hm, hmv⟩ := tagLen_eq a
  have h64 : tagLen a ≤ 64 := by cases a <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo RindHighHkdfKeyTypeKey a m (tagLen a) hm hmv h64
  intro bytes1 hl1 hbv
  simp only [RindHighHkdfKeyTypeKey.from_bytes]
  apply WP.spec_mono (key_new_spec a hr bytes1 (by rw [hl1]; unfold maxInput; scalar_tac))
  intro key hkey
  rwa [hbv] at hkey

/-- The header-protection key that `HeaderProtectionKey::new` gives ChaCha20 for
32 bytes holds them, as `chacha20_new` states: the translation's wrapper refuses
nothing that `new` accepts, and panics where `new` refuses. -/
theorem header_new_spec (key : Slice U8) (hk : key.length = 32) :
    aead.quic.HeaderProtectionKey.new rind.x86_64.symmetric.aead.quic.CHACHA20 key ⦃ r =>
      ∃ c : mid.chacha20.ChaCha20, r = .Ok (.ChaCha20 c) ∧ c.key.val = key.val ⦄ := by
  unfold aead.quic.HeaderProtectionKey.new
  apply WP.spec_bind (rind.x86_64.chacha20_new key)
  intro r hr
  rw [ite_eq_left hk] at hr
  obtain ⟨c, rfl, hc⟩ := hr
  exact (WP.spec_ok _).mpr ⟨c, rfl, hc⟩

/-- `aead::quic::HeaderProtectionKey` from `Prk::expand` keys ChaCha20 with
the 32 bytes of HKDF-Expand. -/
theorem expand_chacha_header_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) :
    high.hkdf.Prk.expand RindHighHkdfKeyTypeHeaderProtectionKey k info rind.x86_64.symmetric.aead.quic.CHACHA20 ⦃ key =>
      ∃ c : mid.chacha20.ChaCha20, key = .ChaCha20 c ∧
        bv c.key.val = hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) 32 ⦄ := by
  have hkl : (rind.x86_64.symmetric.aead.quic.Algorithm.key_len rind.x86_64.symmetric.aead.quic.CHACHA20).val = 32 := rfl
  apply prk_expand_spec a hr prk k hk info hinfo RindHighHkdfKeyTypeHeaderProtectionKey rind.x86_64.symmetric.aead.quic.CHACHA20
    (rind.x86_64.symmetric.aead.quic.Algorithm.key_len rind.x86_64.symmetric.aead.quic.CHACHA20) 32 rfl hkl (by decide)
  intro bytes1 hl1 hbv
  simp only [RindHighHkdfKeyTypeHeaderProtectionKey.from_bytes]
  apply WP.spec_bind (header_new_spec bytes1 (by rw [hl1]))
  rintro r ⟨c, rfl, hc⟩
  unfold core.result.Result.expect
  exact (WP.spec_ok _).mpr ⟨c, rfl, by rw [hc]; exact hbv⟩

/-- `high::hkdf::Prk` from `Prk::expand` keys the PRK, which is HMAC's key,
under `a` with the `tag_len` bytes of HKDF-Expand. -/
theorem expand_prk_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) :
    high.hkdf.Prk.expand RindHighHkdfKeyTypePrk k info a ⦃ key =>
      KeyOf a (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (tagLen a)) key ⦄ := by
  obtain ⟨m, hm, hmv⟩ := tagLen_eq a
  have h64 : tagLen a ≤ 64 := by cases a <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo RindHighHkdfKeyTypePrk a m (tagLen a) hm hmv h64
  intro bytes1 hl1 hbv
  simp only [RindHighHkdfKeyTypePrk.from_bytes]
  apply WP.spec_mono (prk_new_spec a hr bytes1 (by rw [hl1]; unfold maxInput; scalar_tac))
  intro key hkey
  rwa [hbv] at hkey

end rind.x86_64.kdf
