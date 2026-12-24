module
public import Rind.Aarch64.AesCipher
public import Rind.Aarch64.AesFfi
public import Rind.Aarch64.CtrBlocks
public import Rind.Aarch64.VpaesFfi
public import Rind.Aarch64.Sha3
public import Rind.AesModes
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-CTR and AES-CBC on both AArch64 paths

`low::aarch64::aes_ctr::apply` and `low::aarch64::aes_cbc`'s `encrypt` and
`decrypt` compute `Rind.AesModes`'s SP 800-38A modes on bytes, under a key
`Rind.Aarch64.AesKey` proves holds FIPS 197's round keys. CTR runs eight
blocks at a time through `generic::ctr::by8`, each a counter block built from
the nonce and the big-endian 32-bit counter; CBC encryption chains one block
at a time, and CBC decryption
runs eight independent blocks at a time, then the rest one at a time. Each regroups the cipher's rounds on the crypto extension as `AESE`, `AESMC`, `AESD`, and
`AESIMC` run them, which `evalCipher_fold` and `eqInvCipher_fold` show are
Vale's `eval_cipher` and FIPS 197's `EqInvCipher`. Without it,
`VpaesFfi` supplies the block results for the CBC chain and the shared
`generic::ctr::blocks` loop, including its partial tail.
-/

namespace rind.aarch64
open rind.aarch64.aes

/-! ## Loops over a range -/

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

/-- A loop over the range `it` to `e`, its state `s` meeting `P` of the index
each step. -/
theorem range_loop {σ β : Type}
    (F : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (P : Nat → σ → Prop) (Q : β → Prop)
    (hstep : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val < e.val →
      P it.start.val s →
      F (it, s) ⦃ r => ∃ it' s', r = .cont (it', s') ∧ it'.start.val = it.start.val + 1 ∧ it'.end = e ∧
        P (it.start.val + 1) s' ⦄)
    (hdone : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val = e.val →
      P it.start.val s → F (it, s) ⦃ r => ∃ y, r = .done y ∧ Q y ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end = e) (hs : it.start.val ≤ e.val)
    (hP : P it.start.val s) :
    loop F (it, s) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ e.val ∧ P x.1.start.val x.2)
  · rintro ⟨it0, s0⟩ ⟨he0, hs0, hP0⟩
    simp only at he0 hs0 hP0
    by_cases hlt : it0.start.val < e.val
    · apply WP.spec_mono (hstep it0 s0 he0 hlt hP0)
      rintro r ⟨it', s', rfl, h1, h2, h3⟩
      simp only
      refine ⟨⟨h2, by omega, by rw [h1]; exact h3⟩, by omega⟩
    · apply WP.spec_mono (hdone it0 s0 he0 (by omega) hP0)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨he, hs, hP⟩

theorem usize_sub_ok (N c : Usize) (hc : c.val ≤ N.val) :
    ∃ i : Usize, N - c = ok i ∧ i.val = N.val - c.val := by
  refine ⟨⟨BitVec.ofNat _ (N.val - c.val)⟩, ?_, ?_⟩
  · show UScalar.sub _ _ = _
    rw [UScalar.sub, ite_eq_right (by omega)]
  · have h1 : N.val - c.val < 2 ^ UScalarTy.Usize.numBits := by have := N.hBounds; omega
    show (BitVec.ofNat _ (N.val - c.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]


/-! ## Blocks as bytes -/

theorem leBytesToQuad32_zipWith (a b : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16) :
    leBytesToQuad32 (List.zipWith (· ^^^ ·) a b) = leBytesToQuad32 a ^^^ leBytesToQuad32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_xor, getLsbD_leBytesToQuad32 _ hk, getLsbD_leBytesToQuad32 _ hk,
    getLsbD_leBytesToQuad32 _ hk, List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show k / 8 < a.length by omega),
    List.getElem?_eq_getElem (show k / 8 < b.length by omega),
    getElem!_pos a _ (by omega), getElem!_pos b _ (by omega)]
  simp

theorem leBytesToQuad32_leQuad32ToBytes' (q : Quad32) : leBytesToQuad32 (leQuad32ToBytes q) = q := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_leBytesToQuad32 _ hi, leQuad32ToBytes_getElem! _ hi]

theorem length_leQuad32ToBytes (q : Quad32) : (leQuad32ToBytes q).length = 16 := by
  simp [leQuad32ToBytes]

theorem bvs_length_16 (a : Std.Array U8 16#usize) : (bvs a.val).length = 16 := by simp

/-- A block's bytes, which `cbcEncrypt` and `cbcDecrypt` read. -/
abbrev blockBytes (a : Std.Array U8 16#usize) : List (BitVec 8) := bvs a.val

theorem aesBlock_eq (alg : Algorithm) (key : List (BitVec 8)) (p c : List (BitVec 8)) (hp : p.length = 16)
    (hc : c.length = 16) :
    aesBlock alg key (List.zipWith (· ^^^ ·) p c) =
      leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 p ^^^ leBytesToQuad32 c)) := by
  rw [aesBlock, leBytesToQuad32_zipWith _ _ hp hc]

theorem cbcEncrypt_nil (alg : Algorithm) (key iv : List (BitVec 8)) : cbcEncrypt alg key iv [] = [] := by
  rw [cbcEncrypt]; simp

theorem cbcEncrypt_cons (alg : Algorithm) (key iv p rest : List (BitVec 8)) (hp : p.length = 16) :
    cbcEncrypt alg key iv (p ++ rest) =
      aesBlock alg key (List.zipWith (· ^^^ ·) p iv) ++
        cbcEncrypt alg key (aesBlock alg key (List.zipWith (· ^^^ ·) p iv)) rest := by
  rw [cbcEncrypt]
  simp [hp]

theorem cbcDecrypt_nil (alg : Algorithm) (key iv : List (BitVec 8)) : cbcDecrypt alg key iv [] = [] := by
  rw [cbcDecrypt]; simp

theorem cbcDecrypt_cons (alg : Algorithm) (key iv c rest : List (BitVec 8)) (hc : c.length = 16) :
    cbcDecrypt alg key iv (c ++ rest) =
      List.zipWith (· ^^^ ·) (aesBlockDecrypt alg key c) iv ++ cbcDecrypt alg key c rest := by
  rw [cbcDecrypt]
  simp [hc]

private theorem cbc_flat (l : List (Std.Array U8 16#usize)) :
    l.flatMap (fun b => bvs b.val) = (l.flatMap (fun b => b.val)).map (·.bv) := by
  simp [bvs, List.map_flatMap]

namespace vpaes
open low.aarch64.vpaes_armv8

theorem KeyIs.ctr32Is {alg kw k} (h : KeyIs alg kw k) :
    Ctr32Is VpaesKey.Insts.RindLowGenericCtrCtr32 alg kw k := fun iv bs hn =>
  h.ctr32 iv bs hn

private theorem bvs_iv (iv : Block) : bvs iv.val = leQuad32ToBytes (loadBytes iv.val) :=
  (rind.modes.leQuad32ToBytes_leBytesToQuad32 _ (by simp)).symm

theorem cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) {k : VpaesKey}
    (h : KeyIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block) (bs : Slice Block)
    (hn : 16 * bs.length ≤ Usize.max / 2) :
    VpaesKey.cbc_encrypt k iv bs ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcEncrypt alg key (bvs iv.val) (bs.val.flatMap fun b => bvs b.val) ⦄ := by
  apply WP.spec_mono (h.cbc_encrypt iv bs hn)
  rintro r ⟨hl, hr⟩
  rw [cbc_flat, cbc_flat, bvs_iv]
  exact rind.modes.cbc_encrypt_chain alg key _ (fun _ => rfl) _ _ _ hl hr

theorem cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) {k : VpaesDecKey}
    (h : DecKeyIs alg (seqNat8ToSeqNat32LE key) k) (iv : Block) (bs : Slice Block)
    (hn : 16 * bs.length ≤ Usize.max / 2) :
    VpaesDecKey.cbc_decrypt k iv bs ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (bs.val.flatMap fun b => bvs b.val) ⦄ := by
  apply WP.spec_mono (h.cbc_decrypt iv bs hn)
  rintro r ⟨hl, hr⟩
  rw [cbc_flat, cbc_flat, bvs_iv]
  exact rind.modes.cbc_decrypt_chain alg key _ (fun _ => rfl) _ _ _ hl hr

end vpaes

open aesFfi (keyList cbcRun)

/-- What the CBC encryption routine stores chains as SP 800-38A's mode does. -/
private theorem cbc_encrypt_bytes {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (key : List (BitVec 8)) (rk : Keys N) (hrk : keyList rk = keyToRoundKeys alg (seqNat8ToSeqNat32LE key))
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    {rust : Result (Slice (Std.Array U8 16#usize))} (run : rust ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = (cbcRun (nr alg) iv rk blocks).output false i ⦄) :
    rust ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  have e (x : BitVec 128) : aesBlock.result false (nr alg) x (keyList rk) =
      aesEncrypt alg (seqNat8ToSeqNat32LE key) x := by rw [cipher_eq alg hN, hrk, aesEncrypt]
  apply WP.spec_mono run
  rintro r ⟨len, hr⟩
  have hiv : bvs iv.val = leQuad32ToBytes (loadBytes iv.val) :=
    (rind.modes.leQuad32ToBytes_leBytesToQuad32 _ (by simp)).symm
  simp only [cbc_flat, hiv]
  refine rind.modes.cbc_encrypt_chain alg key _ e blocks.val r.val (loadBytes iv.val) len fun i hi => ?_
  rw [hr i hi]
  cases i with
  | zero => rfl
  | succ i =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hr i (Nat.lt_of_succ_lt hi)]
    rfl

private theorem cbc_decrypt_bytes {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (key : List (BitVec 8)) {rk : Keys N}
    (hrk : (keyList rk).reverse = eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)))
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    {rust : Result (Slice (Std.Array U8 16#usize))} (run : rust ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = (cbcRun (nr alg) iv rk blocks).output true i ⦄) :
    rust ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  have e (x : BitVec 128) : aesBlock.result true (nr alg) x (keyList rk) =
      aesDecrypt alg (seqNat8ToSeqNat32LE key) x := by rw [inverse_eq alg hN, hrk, aesDecrypt]
  apply WP.spec_mono run
  rintro r ⟨len, hr⟩
  have hiv : bvs iv.val = leQuad32ToBytes (loadBytes iv.val) :=
    (rind.modes.leQuad32ToBytes_leBytesToQuad32 _ (by simp)).symm
  simp only [cbc_flat, hiv]
  refine rind.modes.cbc_decrypt_chain alg key _ e blocks.val r.val (loadBytes iv.val) len fun i hi => ?_
  rw [hr i hi]
  cases i <;> rfl

private theorem object_fits {n : Nat} (h : n ≤ Usize.max / 2) : n < 2 ^ 63 := by
  rcases Usize.bounds_eq with e | e <;> rw [e] at h <;> simp [U32.max_eq, U64.max_eq] at h <;> omega

/-- `low::aarch64::aes_cbc::encrypt` is SP 800-38A's CBC encryption of the
blocks, chained from `iv`. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : AesIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    low.aarch64.aes_cbc.encrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  have fit := object_fits hn
  rcases hk.2 with h | ⟨vk, rfl, hvk⟩
  · obtain ⟨hwk, rfl, hwk_is⟩ := h
    cases hwk with
    | Aes128 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey128.impl.round_keys, bind_ok]
      exact cbc_encrypt_bytes .AES_128 rfl key k.round_keys (by simp [keyList, hrk, Function.comp_def]) iv blocks <|
        aesFfi.cbc_spec false rfl (by simp [nr]) (aapcs64_call.aes (.aes128CbcEncrypt iv k.round_keys blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
    | Aes192 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey192.impl.round_keys, bind_ok]
      exact cbc_encrypt_bytes .AES_192 rfl key k.round_keys (by simp [keyList, hrk, Function.comp_def]) iv blocks <|
        aesFfi.cbc_spec false rfl (by simp [nr]) (aapcs64_call.aes (.aes192CbcEncrypt iv k.round_keys blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
    | Aes256 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey256.impl.round_keys, bind_ok]
      exact cbc_encrypt_bytes .AES_256 rfl key k.round_keys (by simp [keyList, hrk, Function.comp_def]) iv blocks <|
        aesFfi.cbc_spec false rfl (by simp [nr]) (aapcs64_call.aes (.aes256CbcEncrypt iv k.round_keys blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
  · exact vpaes.cbc_encrypt_spec alg key hvk iv blocks hn

/-- `low::aarch64::aes_cbc::decrypt` is SP 800-38A's CBC decryption of the
blocks, chained from `iv`. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    low.aarch64.aes_cbc.decrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  have fit := object_fits hn
  rcases hk.2 with h | ⟨vk, rfl, hvk⟩
  · obtain ⟨hwk, rfl, hwk_is⟩ := h
    cases hwk with
    | Aes128 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact cbc_decrypt_bytes .AES_128 rfl key (load_dec_keys hrk) iv blocks <|
        aesFfi.cbc_spec true rfl (by simp [nr]) (aapcs64_call.aes (.aes128CbcDecrypt iv k blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
    | Aes192 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact cbc_decrypt_bytes .AES_192 rfl key (load_dec_keys hrk) iv blocks <|
        aesFfi.cbc_spec true rfl (by simp [nr]) (aapcs64_call.aes (.aes192CbcDecrypt iv k blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
    | Aes256 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact cbc_decrypt_bytes .AES_256 rfl key (load_dec_keys hrk) iv blocks <|
        aesFfi.cbc_spec true rfl (by simp [nr]) (aapcs64_call.aes (.aes256CbcDecrypt iv k blocks fit)) fit
          (by shape) (by shape) (by shape) (by shape) (by shape)
  · exact vpaes.cbc_decrypt_spec alg key hvk iv blocks hn

/-! The generic chunk lemmas are shared by the long GCM proof. -/
theorem flatMap_chunks {T : Type} [Inhabited T] {M : Usize} :
    ∀ (cs : List (Std.Array T M)) (s : List T),
      (∀ i < cs.length, (cs[i]!).val = (s.drop (i * M.val)).take M.val) →
      cs.flatMap (·.val) = s.take (cs.length * M.val)
  | [], s, _ => by simp
  | c :: cs, s, h => by
    have h0 : c.val = s.take M.val := by simpa using h 0 (by simp)
    have ih := flatMap_chunks cs (s.drop M.val) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [List.drop_drop, Nat.add_mul, Nat.add_comm] using this)
    rw [List.flatMap_cons, h0, ih, List.length_cons,
      show (cs.length + 1) * M.val = M.val + cs.length * M.val by rw [Nat.succ_mul, Nat.add_comm],
      List.take_add]

theorem length_flatMap_val {T : Type} {M : Usize} (cs : List (Std.Array T M)) :
    (cs.flatMap (·.val)).length = cs.length * M.val := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, c.property, Nat.add_mul, Nat.one_mul, Nat.add_comm]


/-! ## CTR -/

/-- `data` XORed with the keystream whose block `j` is `ks j`, from block `m`. -/
def ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) : List (BitVec 8) :=
  (List.range data.length).map fun i => data[i]! ^^^ (ks (m + i / 16))[i % 16]!

theorem length_ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) :
    (ctrXor ks m data).length = data.length := by
  simp [ctrXor]

theorem getElem!_ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) (i : Nat)
    (hi : i < data.length) :
    (ctrXor ks m data)[i]! = data[i]! ^^^ (ks (m + i / 16))[i % 16]! := by
  rw [ctrXor, getElem!_pos _ _ (by simpa using hi)]
  simp

theorem aesCtr_eq (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 data : List (BitVec 8)) :
    aesCtr alg key m t0 data = ctrXor (fun j => aesBlock alg key (be128 (ctrBlock m (ofBe t0) j))) 0 data := by
  simp [aesCtr, ctrXor]

theorem bvs_getElem! (l : List U8) (i : Nat) (hi : i < l.length) : (bvs l)[i]! = (l[i]!).bv := by
  rw [getElem!_pos (bvs l) i (by simpa using hi), getElem!_pos l i hi, List.getElem_map]

theorem getElem!_append_left' {α : Type _} [Inhabited α] (a b : List α) (i : Nat) (h : i < a.length) :
    (a ++ b)[i]! = a[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right' {α : Type _} [Inhabited α] (a b : List α) (i : Nat) (h : a.length ≤ i) :
    (a ++ b)[i]! = b[i - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- Byte `i` of chunks of `N` is byte `i % N` of chunk `i / N`. -/
theorem getElem!_flatMap_val {T : Type} [Inhabited T] {N : Usize} (hN : 0 < N.val) :
    ∀ (cs : List (Std.Array T N)) (i : Nat), i < cs.length * N.val →
      (cs.flatMap (·.val))[i]! = (cs[i / N.val]!).val[i % N.val]!
  | [], i, h => by simp at h
  | c :: cs, i, h => by
    rw [List.flatMap_cons]
    by_cases hi : i < N.val
    · rw [getElem!_append_left' _ _ _ (by rw [c.property]; exact hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · rw [getElem!_append_right' _ _ _ (by rw [c.property]; omega), c.property,
        Nat.div_eq_sub_div hN (by omega), Nat.mod_eq_sub_mod (by omega)]
      rw [getElem!_flatMap_val hN cs (i - N.val) (by simp [Nat.succ_mul] at h; omega)]
      simp

/-! ### Counter blocks -/

theorem ofBe_foldl (l : List (BitVec 8)) (a : Nat) :
    l.foldl (fun a b => 256 * a + b.toNat) a = a * 256 ^ l.length + ofBe l := by
  induction l generalizing a with
  | nil => simp [ofBe]
  | cons b l ih =>
    simp only [List.foldl_cons, ofBe, List.length_cons]
    rw [ih, ih (256 * 0 + b.toNat)]
    ring

theorem ofBe_append (a b : List (BitVec 8)) : ofBe (a ++ b) = ofBe a * 256 ^ b.length + ofBe b := by
  rw [ofBe, List.foldl_append, ofBe_foldl]
  rfl

theorem ofBe_single (b : BitVec 8) : ofBe [b] = b.toNat := by
  simp [ofBe]

theorem ofBe_lt (l : List (BitVec 8)) : ofBe l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [ofBe]
  | append_singleton l b ih =>
    rw [ofBe_append, ofBe_single, List.length_append, List.length_singleton, pow_add, pow_one]
    have hb : b.toNat < 256 := b.isLt
    have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at this
    omega

/-- Byte `i` of a big-endian integer, with `n` bytes after it. -/
theorem ofBe_digit (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) (n : Nat) (hn : l.length = i + 1 + n) :
    ofBe l / 256 ^ n % 256 = (l[i]).toNat := by
  have hl : l.take i ++ ([l[i]] ++ l.drop (i + 1)) = l := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hB : (l.drop (i + 1)).length = n := by simp; omega
  have hx : (l[i]).toNat < 256 := (l[i]).isLt
  have hlt := ofBe_lt (l.drop (i + 1))
  rw [hB] at hlt
  have he : ofBe l = ofBe (l.drop (i + 1)) + (ofBe (l.take i) * 256 + (l[i]).toNat) * 256 ^ n := by
    conv_lhs => rw [← hl]
    rw [ofBe_append, ofBe_append, ofBe_single]
    simp only [List.length_append, List.length_singleton, hB]
    ring
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
  omega

theorem be128_ofBe (l : List (BitVec 8)) (hl : l.length = 16) : be128 (ofBe l) = l := by
  apply List.ext_getElem (by simp [be128, hl])
  intro i h1 h2
  simp only [be128, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← ofBe_digit l i h2 (15 - i) (by omega)]

theorem length_be32 (c : Nat) : (be32 c).length = 4 := by
  simp [be32, be128]

theorem ofBe_be32 (c : Nat) (hc : c < 2 ^ 32) : ofBe (be32 c) = c := by
  have : be32 c = [BitVec.ofNat 8 (c / 256 ^ 3), BitVec.ofNat 8 (c / 256 ^ 2), BitVec.ofNat 8 (c / 256 ^ 1),
      BitVec.ofNat 8 (c / 256 ^ 0)] := by
    simp [be32, be128, List.range_succ]
  rw [this]
  simp [ofBe]
  omega

/-- CTR's counter block `j`, counting in the last four bytes, has the nonce
and the counter plus `j`, modulo `2^32`. -/
theorem ctr_block_eq (n : List (BitVec 8)) (hn : n.length = 12) (c j : Nat) (hc : c < 2 ^ 32) :
    be128 (ctrBlock 32 (ofBe (n ++ be32 c)) j) = n ++ be32 ((c + j) % 2 ^ 32) := by
  rw [← be128_ofBe (n ++ be32 ((c + j) % 2 ^ 32)) (by simp [hn, length_be32])]
  congr 1
  rw [ctrBlock, ofBe_append, ofBe_append, ofBe_be32 _ hc, ofBe_be32 _ (Nat.mod_lt _ (by positivity))]
  simp only [length_be32]
  generalize ofBe n = A
  norm_num
  omega

/-! ### The counter blocks on the vector unit -/

theorem swap_wbyte (x : BitVec 32) (b : Nat) (hb : b < 4) :
    wbyte (x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8) b =
      x.extractLsb' (8 * (3 - b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals
    simp only [wbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
    try (split_ifs <;> first | omega | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega))

theorem extract_eq_ofNat (x : BitVec 32) (k : Nat) :
    x.extractLsb' (8 * k) 8 = BitVec.ofNat 8 (x.toNat / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem be32_getElem! (v b : Nat) (hb : b < 4) : (be32 v)[b]! = BitVec.ofNat 8 (v / 256 ^ (3 - b)) := by
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals simp [be32, be128, List.range_succ]

/-- Counter block `c` of `aesBlock.ctr8_correct`, from the loaded nonce, is
CTR's: the nonce, then `c` big-endian. -/
theorem ctrIn_eq (nonce : Std.Array U8 12#usize) (c : BitVec 32) :
    aesBlock.ctrIn ((loadBytes nonce.val).setWidth 96) c =
      leBytesToQuad32 (bvs nonce.val ++ be32 c.toNat) := by
  have hn : (bvs nonce.val).length = 12 := by simp
  apply eq_of_byte_eq
  intro k hk
  rw [byte_leBytesToQuad32 _ hk]
  by_cases h : k < 12
  · rw [getElem!_append_left' _ _ _ (by omega), ← byte_leBytesToQuad32 (bvs nonce.val) hk]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byte, aesBlock.ctrIn, loadBytes, bvs, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, show 8 * k + j < 96 by omega, ↓reduceIte]
  · rw [getElem!_append_right' _ _ _ (by omega), hn, be32_getElem! _ _ (by omega), ← extract_eq_ofNat,
      show 3 - (k - 12) = 3 - (k - 12) from rfl, ← swap_wbyte _ _ (by omega), ← VG.AArch64.rev32]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byte, wbyte, aesBlock.ctrIn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj,
      decide_true, Bool.true_and, show ¬ 8 * k + j < 96 by omega, ↓reduceIte,
      show 8 * k + j - 96 = 8 * (k - 12) + j by omega]

/-- The bytes of a stored vector. -/
private theorem storeBytes_getElem! (v : BitVec 128) {k : Nat} (hk : k < 16) :
    ((storeBytes v).val[k]!).bv = (leQuad32ToBytes v)[k]! := by
  rw [storeBytes, Std.Array.from_val, getElem!_pos _ k (by simp [leQuad32ToBytes, hk]), List.getElem_map,
    ← getElem!_pos]

open aesFfi (block) in
/-- Byte `i` of a chunk is byte `i % 16` of block `i / 16`. -/
private theorem byte_block {bs : List (BitVec 8)} {i : Nat} : byte (block bs (i / 16)) (i % 16) = bs[i]! := by
  have hi := Nat.mod_lt i (show 16 > 0 by decide)
  rw [block, byte_leBytesToQuad32 _ hi, getElem!_take_drop _ _ _ _ hi, Nat.div_add_mod]

open aesFfi (block) in
/-- What the CTR routine stores, by chunk, under FIPS 197's round keys. -/
private theorem ctr_chunks {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    {rk : Keys N} (hrk : rk.val = (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)).map bytesOf)
    {nonce : Std.Array U8 12#usize} {counter : U32} {chunks : Slice (Std.Array U8 128#usize)}
    {rust : Result (Slice (Std.Array U8 128#usize))} (run : rust ⦃ r => r.length = chunks.length ∧
      ∀ i < 8 * chunks.length, block (abi.bytes r) i = block (abi.bytes chunks) i ^^^
        aesBlock.keystream (nr alg) ((loadBytes nonce.val).setWidth 96) counter.bv (keyList rk) i ⦄) :
    rust ⦃ out => out.length = chunks.length ∧ ∀ q < chunks.length,
      bvs (out.val[q]!).val = ctrXor (fun j => aesBlock alg key (bvs nonce.val ++ be32 ((counter.val + j) % 2 ^ 32)))
        (8 * q) (bvs (chunks.val[q]!).val) ⦄ := by
  have e (x : BitVec 128) : aesBlock.result false (nr alg) x (keyList rk) =
      aesEncrypt alg (seqNat8ToSeqNat32LE key) x := by
    rw [cipher_eq alg hN, aesEncrypt, keyList, hrk]
    simp [Function.comp_def]
  apply WP.spec_mono run
  rintro out ⟨len, hr⟩
  refine ⟨len, fun q hq => ?_⟩
  have size (xs : Slice (Std.Array U8 128#usize)) : (bvs (xs.val[q]!).val).length = 128 := by simp
  apply ext_getElem! (by rw [size, length_ctrXor, size])
  intro i hi
  rw [size] at hi
  have same := hr (8 * q + i / 16) (by omega)
  rw [show abi.bytes out = out.val.flatMap abi.bytes from rfl, show abi.bytes chunks = chunks.val.flatMap abi.bytes from rfl,
    aesFfi.block_chunk out.val (hq.trans_eq len.symm) (by omega), aesFfi.block_chunk chunks.val hq (by omega)] at same
  rw [getElem!_ctrXor _ _ _ _ (by rw [size]; exact hi), ← byte_block, same, byte_xor, byte_block,
    aesBlock.keystream, e, ctrIn_eq, aesBlock, leQuad32ToBytes_getElem! _ (Nat.mod_lt _ (by norm_num))]
  congr 6
  have := counter.bv.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  show (counter.bv.toNat + (8 * q + i / 16) % 2 ^ 32) % 2 ^ 32 = (counter.bv.toNat + (8 * q + i / 16)) % 2 ^ 32
  omega

/-- The assembly CTR kernels XOR CTR's keystream into each chunk, from the
counter eight blocks on a chunk. The wrapper returns no chunks unchanged. -/
theorem ctr8_spec (alg : Algorithm) (key : List (BitVec 8)) (hk : low.aarch64.aes.HwKey)
    (h : HwKeyIs alg (seqNat8ToSeqNat32LE key) hk) (nonce : Std.Array U8 12#usize) (counter : U32)
    (chunks : Slice (Std.Array U8 128#usize)) (fit : 128 * chunks.length < 2 ^ 63) :
    low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8 hk nonce counter chunks ⦃ out =>
      out.length = chunks.length ∧ ∀ q < chunks.length,
        bvs (out.val[q]!).val = ctrXor (fun j => aesBlock alg key (bvs nonce.val ++ be32 ((counter.val + j) % 2 ^ 32)))
          (8 * q) (bvs (chunks.val[q]!).val) ⦄ := by
  unfold low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · next none =>
    have none : chunks.length = 0 := of_decide_eq_true none
    exact (WP.spec_ok _).mpr ⟨rfl, fun q hq => by omega⟩
  next some =>
  have some : 0 < chunks.length := Nat.pos_of_ne_zero fun none => some (decide_eq_true none)
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.aarch64.aes.AesKey128.impl.round_keys, bind_ok]
    exact ctr_chunks .AES_128 rfl key hrk <| aesFfi.ctr8_spec rfl (by simp [nr])
      (aapcs64_call.aes (.aes128Ctr8 nonce k.round_keys chunks counter fit)) some fit
      (by shape) (by shape) (by shape) (by shape) (by shape) (by shape)
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.aarch64.aes.AesKey192.impl.round_keys, bind_ok]
    exact ctr_chunks .AES_192 rfl key hrk <| aesFfi.ctr8_spec rfl (by simp [nr])
      (aapcs64_call.aes (.aes192Ctr8 nonce k.round_keys chunks counter fit)) some fit
      (by shape) (by shape) (by shape) (by shape) (by shape) (by shape)
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp only [low.aarch64.aes.AesKey256.impl.round_keys, bind_ok]
    exact ctr_chunks .AES_256 rfl key hrk <| aesFfi.ctr8_spec rfl (by simp [nr])
      (aapcs64_call.aes (.aes256Ctr8 nonce k.round_keys chunks counter fit)) some fit
      (by shape) (by shape) (by shape) (by shape) (by shape) (by shape)

/-- A counter block built in a vector holding the nonce: the nonce, then the
counter's bytes big-endian, which `swap_bytes` makes of its little-endian lane. -/
theorem ctr_vec (nonce : Std.Array U8 12#usize) (base : List U8) (hb : base.length = 16)
    (hbase : ∀ i < 12, base[i]! = nonce.val[i]!) (x : BitVec 32) :
    (ofLanes32 fun i => if i = 3 then
        x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
      else lane32 (loadBytes base) i) = leBytesToQuad32 (bvs nonce.val ++ be32 x.toNat) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofLanes32 _ hi, byte_leBytesToQuad32 _ hi]
  have hn : (bvs nonce.val).length = 12 := by simp
  by_cases h : i < 12
  · rw [ite_f (show i / 4 ≠ 3 by omega), wbyte_lane32 _ _ (by omega), show 4 * (i / 4) + i % 4 = i by omega,
      loadBytes, byte_leBytesToQuad32 _ hi, getElem!_append_left' _ _ _ (by omega),
      bvs_getElem! base i (by omega), bvs_getElem! nonce.val i (by simp; omega), hbase i h]
  · rw [ite_t (show i / 4 = 3 by omega), getElem!_append_right' _ _ _ (by omega), hn,
      swap_wbyte _ _ (by omega), extract_eq_ofNat, be32_getElem! _ _ (by omega),
      show 3 - i % 4 = 3 - (i - 12) by omega]

theorem getElem!_take_drop {α : Type _} [Inhabited α] (l : List α) (a n k : Nat) (hk : k < n) :
    ((l.drop a).take n)[k]! = l[a + k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, hk]

/-- `by8` runs `ctr8` on the 128-byte chunks, then on the rest padded with
zeros, counting the counter up by eight blocks a chunk: CTR over the whole
input, whichever keystream `ctr8` XORs. A Rust object spans at most
`isize::MAX` bytes. -/
theorem by8_spec {T : Type} (inst : low.generic.ctr.Ctr8 T) (key : T) (nonce : Std.Array U8 12#usize)
    (counter : U32) (inout : Slice U8) (hobj : inout.length < 2 ^ 63) (ks : Nat → List (BitVec 8))
    (hctr : ∀ (m : Nat) (ctr : U32) (cs : Slice (Std.Array U8 128#usize)), 128 * cs.length < 2 ^ 63 →
      ctr.val = (counter.val + 8 * m) % 2 ^ 32 →
      inst.ctr8 key nonce ctr cs ⦃ out => out.length = cs.length ∧
        ∀ q < cs.length, bvs (out.val[q]!).val = ctrXor ks (8 * (m + q)) (bvs (cs.val[q]!).val) ⦄) :
    low.generic.ctr.by8 inst key nonce counter inout ⦃ r => bvs r.val = ctrXor ks 0 (bvs inout.val) ⦄ := by
  unfold low.generic.ctr.by8
  step with as_chunks_mut_spec 128#usize inout (by simp) as ⟨chunks, tail, back, hcl, hci, htl, hback⟩
  have hcl' : chunks.val.length = inout.val.length / 128 := by simpa using hcl
  have htl' : tail.val = inout.val.drop (inout.val.length / 128 * 128) := by simpa using htl
  have hci' : ∀ q < chunks.val.length, (chunks.val[q]!).val = (inout.val.drop (q * 128)).take 128 := by
    intro q hq
    simpa using hci q hq
  have htlen : tail.val.length = inout.val.length - chunks.val.length * 128 := by
    rw [htl', List.length_drop, hcl']
  have hdm := Nat.div_mul_le_self inout.val.length 128
  have hmd : inout.val.length - inout.val.length / 128 * 128 < 128 := by omega
  have hc0 : counter.val = (counter.val + 8 * 0) % 2 ^ 32 := by
    have := counter.bv.isLt
    exact (Nat.mod_eq_of_lt this).symm
  step with hctr 0 counter chunks (by change _ < 2 ^ 63 at hobj; change 128 * chunks.val.length < _; omega) hc0 as ⟨chunks1, hlen1, hdone1⟩
  have hlen1 : chunks1.val.length = chunks.val.length := hlen1
  -- The whole result, from the chunks and the rest.
  have hfin : ∀ tail1 : Slice U8, tail1.val.length = tail.val.length →
      (∀ t < tail.val.length, (tail1.val[t]!).bv =
        (tail.val[t]!).bv ^^^ (ks (8 * chunks.val.length + t / 16))[t % 16]!) →
      bvs (back (chunks1, tail1)).val = ctrXor ks 0 (bvs inout.val) := by
    intro tail1 htl1 hW
    rw [hback _ _ (by
      rw [List.length_append, length_flatMap_val, hlen1, htl1, htlen]
      have := Slice.length_ineq inout
      simp only [show (128#usize).val = 128 by simp]
      omega)]
    apply ext_getElem! (by
      simp only [length_ctrXor, bvs, List.length_map, List.length_append, length_flatMap_val, hlen1, htl1, htlen,
        show (128#usize).val = 128 by simp]
      omega)
    intro i hi
    have hi' : i < inout.val.length := by
      simp only [bvs, List.length_map, List.length_append, length_flatMap_val, hlen1, htl1, htlen,
        show (128#usize).val = 128 by simp] at hi
      omega
    rw [getElem!_ctrXor _ _ _ _ (by simpa using hi'), bvs_getElem! _ _ hi', Nat.zero_add,
      bvs_getElem! _ _ (by simpa using hi)]
    by_cases hq : i < chunks.val.length * 128
    · rw [getElem!_append_left' _ _ _ (by rw [length_flatMap_val, hlen1]; simpa using hq),
        getElem!_flatMap_val (by simp) _ _ (by rw [hlen1]; simpa using hq)]
      simp only [show (128#usize).val = 128 by simp]
      have hq1 : i / 128 < chunks.val.length := by omega
      rw [← bvs_getElem! (chunks1.val[i / 128]!).val (i % 128) (by
          rw [(chunks1.val[i / 128]!).property]; simp; omega),
        hdone1 _ hq1, getElem!_ctrXor _ _ _ _ (by
          rw [bvs, List.length_map, (chunks.val[i / 128]!).property]; simp; omega),
        bvs_getElem! _ _ (by rw [(chunks.val[i / 128]!).property]; simp; omega), hci' _ hq1,
        getElem!_take_drop _ _ _ _ (by omega), show i / 128 * 128 + i % 128 = i by omega,
        show 8 * (0 + i / 128) + i % 128 / 16 = i / 16 by omega, show i % 128 % 16 = i % 16 by omega]
    · rw [getElem!_append_right' _ _ _ (by rw [length_flatMap_val, hlen1]; simp; omega), length_flatMap_val,
        hlen1]
      simp only [show (128#usize).val = 128 by simp]
      have ht : i - chunks.val.length * 128 < tail.val.length := by omega
      rw [hW _ ht, htl', rind.spec.getElem!_drop', ← hcl', show chunks.val.length * 128 + (i - chunks.val.length * 128) = i by omega,
        show 8 * chunks.val.length + (i - chunks.val.length * 128) / 16 = i / 16 by omega,
        show (i - chunks.val.length * 128) % 16 = i % 16 by omega]
  step as ⟨b, hb⟩
  split
  · rename_i hz
    simp only [WP.spec_ok]
    have hz : tail.val.length = 0 := by simpa [hb] using hz
    exact hfin tail rfl (fun t ht => by omega)
  · rename_i hz
    have hz : tail.val.length ≠ 0 := by simpa [hb] using hz
    have hle : (Slice.len tail).val ≤ 128 := by simp; omega
    simp only [lift, bind_ok]
    step as ⟨a1, bk0, ha1, hbk0⟩
    obtain rfl : a1 = Array.repeat 128#usize 0#u8 := ha1
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 128#usize 0#u8) { «end» := Slice.len tail }
      (by rw [UScalar.le_equiv]; simpa using hle) as ⟨s, bk, hs, hsl, hbk⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s tail (by rw [hsl]; simp) as ⟨s1, hs1⟩
    subst hs1
    simp only [Array.to_slice_mut]
    have hbuf : (bk0 (bk s1)).val = [bk s1] := by rw [hbk0]; rfl
    have hc1 : (core.num.U32.wrapping_add counter
        (core.num.U32.wrapping_mul (UScalar.cast UScalarTy.U32 chunks1.len) 8#u32)).val =
        (counter.val + 8 * chunks.val.length) % 2 ^ 32 := by
      rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq, Slice.len_val,
        show chunks1.length = chunks.val.length from hlen1]
      simp only [UScalar.size, UScalarTy.numBits, show (8#u32).val = 8 from rfl]
      omega
    step with hctr chunks.val.length _ (bk0 (bk s1)).to_slice (by simp) hc1 as ⟨s3, hl3, hs3⟩
    have hsl1 : (bk0 (bk s1)).to_slice.val = [bk s1] := by rw [Array.to_slice, Slice.from_val, hbuf]
    have hl3' : s3.val.length = 1 := by
      have : s3.val.length = (bk0 (bk s1)).to_slice.val.length := hl3
      rw [this, hsl1]; rfl
    have hfs : ((bk0 (bk s1)).from_slice s3).val = s3.val := Array.from_slice_val _ _ (by rw [hl3']; rfl)
    step with Array.index_usize_spec ((bk0 (bk s1)).from_slice s3) 0#usize (by simp [Std.Array.length, hfs, hl3'])
      as ⟨a3, ha3⟩
    have ha3' : a3 = s3.val[0]! := by rw [ha3, ← getElem!_pos]; simp only [hfs]
    have ha3l : a3.val.length = 128 := a3.property
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := s1.len } a3.to_slice
      (by simp [Array.to_slice, Slice.from_val, ha3l]; omega) as ⟨s4, hs4, hs4l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 s4 (by rw [hs4l]; simp)
      as ⟨tail1, htail1⟩
    rw [htail1]
    have hs4l' : s4.val.length = s1.val.length := by rw [show s4.val.length = s4.length from rfl, hs4l]; simp
    refine hfin s4 hs4l' (fun t ht => ?_)
    have hb3 : (bvs (s3.val[0]!).val)[t]! = (ctrXor ks (8 * (chunks.val.length + 0))
        (bvs ((bk0 (bk s1)).to_slice.val[0]!).val))[t]! := by
      rw [hs3 0 (by simp [Slice.length, hsl1])]
    have hpad : (bk s1).val.length = 128 := (bk s1).property
    rw [bvs_getElem! _ _ (by rw [← ha3', ha3l]; omega),
      getElem!_ctrXor _ _ _ _ (by simp [bvs, hsl1, hpad]; omega), hsl1, List.getElem!_cons_zero,
      bvs_getElem! _ _ (by rw [hpad]; omega), hbk, Nat.add_zero] at hb3
    rw [hs4, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by simp; omega⟩,
      Nat.zero_add, Array.to_slice, Slice.from_val, ha3', hb3,
      List.getElem!_setSlice!_middle _ _ _ _ (by simp [Std.Array.repeat_val]; omega), Nat.sub_zero]

/-- `low::aarch64::aes_ctr::apply` on a crypto-extension key is SP 800-38A's
CTR mode with the nonce and counter as the first counter block, counting in
its last four bytes. -/
theorem aes_ctr_apply_hw_spec (alg : Algorithm) (key : List (BitVec 8)) (hwk : low.aarch64.aes.HwKey)
    (hwk_is : HwKeyIs alg (seqNat8ToSeqNat32LE key) hwk) (nonce : Std.Array U8 12#usize) (counter : U32)
    (inout : Slice U8) (hobj : inout.length < 2 ^ 63) :
    low.aarch64.aes_ctr.apply (.Hw hwk) nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  have hc : counter.val < 2 ^ 32 := by scalar_tac
  have hn : (bvs nonce.val).length = 12 := by simp
  simp only [low.aarch64.aes_ctr.apply]
  apply WP.spec_mono (by8_spec _ hwk nonce counter inout hobj
    (fun j => aesBlock alg key (be128 (ctrBlock 32 (ofBe (bvs nonce.val ++ be32 counter.val)) j))) ?_)
  · intro r hr
    rw [hr, aesCtr_eq]
  · intro m ctr cs fit hctr
    apply WP.spec_mono (ctr8_spec alg key hwk hwk_is nonce ctr cs fit)
    rintro out ⟨hl, hout⟩
    refine ⟨hl, fun q hq => ?_⟩
    have hj : ∀ j, (ctr.val + (8 * q + j)) % 2 ^ 32 = (counter.val + (8 * (m + q) + j)) % 2 ^ 32 := by
      intro j
      rw [hctr]
      omega
    rw [hout q hq]
    simp only [ctrXor, ctr_block_eq _ hn _ _ hc, hj]

/-- CTR with either kind of expanded key. -/
theorem aes_ctr_apply_dispatch (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : EncKeyIs alg (seqNat8ToSeqNat32LE key) k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 63) :
    low.aarch64.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | ⟨vk, rfl, hvk⟩
  · exact aes_ctr_apply_hw_spec alg key hwk hwk_is nonce counter inout hobj
  · have hnl : (bvs nonce.val).length = 12 := by simp
    apply WP.spec_mono (ctr_blocks_spec _ alg key _ hvk.ctr32Is nonce counter inout hobj)
    rintro r ⟨hl, hj⟩
    have hrl : r.val.length = inout.val.length := hl
    apply List.ext_getElem (by simp [aesCtr, bvs, hrl])
    intro j h1 h2
    have hj' : j < inout.length := by simpa [bvs, hrl] using h1
    simp only [aesCtr, List.getElem_map, List.getElem_range]
    rw [rind.modes.be128_ctrBlock _ hnl, aesBlock, rind.modes.getElem!_bvs _ hj', ← hj j hj',
      getElem!_pos r.val j (by rw [hrl]; exact hj')]

theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : AesIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 63) :
    low.aarch64.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ :=
  aes_ctr_apply_dispatch alg key k hk.2 nonce counter inout hobj

end rind.aarch64
