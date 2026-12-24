module
public import Rind.Hacl.RsaPss
public import Rind.RsaCrt
public import Rind.RsaSignLemmas
@[expose] public section

/-!
# RSASSA-PSS is HACL*'s

`Rind.Rsa`'s OS2IP, I2OSP, MGF1, EMSA-PSS, and RSASSA-PSS signing and
verification equal HACL*'s `Spec.RSAPSS`, as `Rind.Hacl.RsaPss` transliterates
it, over any hash whose outputs have the algorithm's length.

HACL* signs with the private exponent `d` and returns no signature unless
`(m^d mod n)^e mod n` is `m`; `Rind.Rsa` signs by the CRT. Signing is equal
for a key whose components meet RFC 8017's `CrtRelations` with prime `p` and
`q`, by `Rind.RsaCrt`. Both leave the hash's input bounds to the caller, which HACL*'s
`rsapss_sign` and `rsapss_verify` check, so the theorems state them, with
`msgLen` the message's length as F*'s refinement makes it.
-/

namespace rind.spec.rsa

open rind.hacl (HashAlg)

/-! ## Sequences -/

theorem hacl_updateSub {α : Type} (s x : List α) (start n : Nat) :
    hacl.updateSub s start n x = s.take start ++ x ++ s.drop (start + n) := by
  simp only [hacl.updateSub, hacl.slice, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (l := s.drop (start + n)) (by simp)]

theorem hacl_createi {α : Type} (len : Nat) (f : Nat → α) :
    hacl.createi len f = (List.range len).map f := by
  unfold hacl.createi
  induction len with
  | zero => rfl
  | succ len ih => simp [hacl.repeatGen, ih, List.range_succ]

theorem hacl_xorBytes (b1 b2 : List Byte) (h : b1.length = b2.length) :
    hacl.xorBytes b1 b2 = List.zipWith (· ^^^ ·) b1 b2 := by
  unfold hacl.xorBytes hacl.map2
  rw [hacl_createi]
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [hacl.index, List.getD_eq_getElem?_getD]
    simp at h1
    simp [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (h ▸ h1)]

/-! ## Integer conversions -/

/-- OS2IP is `os2ip`. -/
theorem hacl_os2ip (b : List Byte) : hacl.os2ip b = os2ip b := by
  unfold hacl.os2ip os2ip
  induction b using List.reverseRecOn with
  | nil => simp [hacl.natFromIntseqBe]
  | append_singleton l x ih =>
    rw [hacl.natFromIntseqBe]
    simp [hacl.index, hacl.slice, ih, List.foldl_append]
    ring

theorem hacl_natToIntseqBe (len n : Nat) :
    hacl.natToIntseqBe len n =
      (List.range len).reverse.map fun i => BitVec.ofNat 8 (n / 256 ^ i) := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    rw [hacl.natToIntseqBe, ih, List.range_succ_eq_map]
    simp only [List.reverse_cons, List.map_append, List.map_reverse, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro i _
      simp [Function.comp, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    · simp only [hacl.create, hacl.u8, List.replicate_one]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp

theorem hacl_natToIntseqBe_length (len n : Nat) : (hacl.natToIntseqBe len n).length = len := by
  simp [hacl_natToIntseqBe]

/-- I2OSP is `i2osp` where HACL* defines it, below `2^(8 xLen)`, and an error
elsewhere. -/
theorem hacl_i2osp (x xLen : Nat) :
    i2osp x xLen = if x < 2 ^ (8 * xLen) then some (hacl.i2osp xLen x) else none := by
  simp [i2osp, hacl.i2osp, hacl_natToIntseqBe, pow_mul]

/-- MGF1's four-octet counter. -/
theorem hacl_counter (i : Nat) : hacl.natToIntseqBe 4 i = (BitVec.ofNat 32 i).toBEBytes := by
  simp [hacl_natToIntseqBe, BitVec.toBEBytes, BitVec.toLEBytes, List.range_succ]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega

/-! ## MGF1 -/

/-- `mgf_hash`'s seed and counter, and its blocks, after `k` blocks. -/
theorem hacl_generateBlocks_mgf (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (mgfseed t : List Byte) (ht : t.length = 4) (k : Nat) :
    ∃ t', t'.length = 4 ∧
      hacl.generateBlocks k (hacl.mgfHashF hash a mgfseed.length) (mgfseed ++ t) =
        (mgfseed ++ t',
          (List.range k).flatMap fun c => hash a (mgfseed ++ (BitVec.ofNat 32 c).toBEBytes)) := by
  induction k with
  | zero => exact ⟨t, ht, rfl⟩
  | succ k ih =>
    obtain ⟨t', ht', h⟩ := ih
    unfold hacl.generateBlocks at h ⊢
    refine ⟨(BitVec.ofNat 32 k).toBEBytes, by simp [BitVec.toBEBytes], ?_⟩
    rw [hacl.repeatGen, h]
    simp [hacl.generateBlocksInner, hacl.mgfHashF, hacl_updateSub, hacl_counter, List.range_succ,
      ht']

/-- MGF1 is `mgf_hash`. -/
theorem hacl_mgfHash (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (hL : 0 < hacl.hashLength a) (mgfseed : List Byte) (len maskLen : Nat)
    (hlen : mgfseed.length = len) :
    hacl.mgfHash hash a len mgfseed maskLen =
      mgf1 (hash a) (hacl.hashLength a) mgfseed maskLen := by
  subst hlen
  unfold hacl.mgfHash
  have h0 : hacl.updateSub (hacl.create (mgfseed.length + 4) (hacl.u8 0)) 0 mgfseed.length mgfseed =
      mgfseed ++ List.replicate 4 (hacl.u8 0) := by
    simp [hacl_updateSub, hacl.create, List.drop_replicate]
  obtain ⟨t', -, h⟩ := hacl_generateBlocks_mgf hash a mgfseed (List.replicate 4 (hacl.u8 0)) (by simp)
    (hacl.blocks maskLen (hacl.hashLength a))
  simp only [h0, h, hacl.sub, hacl.slice, List.drop_zero, Nat.zero_add, Nat.sub_zero, mgf1,
    exec.bytesBE_eq]
  rcases Nat.eq_zero_or_pos maskLen with rfl | hm
  · simp
  · congr 3
    rw [hacl.blocks, show maskLen + hacl.hashLength a - 1 = maskLen - 1 + hacl.hashLength a by omega,
      Nat.add_div_right _ hL]

/-! ## EMSA-PSS -/

/-- `pss_encode`'s and `pss_verify_`'s `m1`. -/
theorem hacl_m1 (mHash salt : List Byte) (hLen sLen : Nat) (hm : mHash.length = hLen)
    (hs : salt.length = sLen) :
    hacl.updateSub (hacl.updateSub (hacl.create (8 + hLen + sLen) (hacl.u8 0)) 8 hLen mHash)
      (8 + hLen) sLen salt = List.replicate 8 0x00 ++ mHash ++ salt := by
  subst hm hs
  rw [hacl.create, List.replicate_add, List.replicate_add]
  simp [hacl_updateSub, hacl.u8]
  omega

/-- `pss_encode`'s `db`. -/
theorem hacl_db (salt : List Byte) (dbLen : Nat) (h : salt.length + 1 ≤ dbLen) :
    hacl.updateSub (hacl.upd (hacl.create dbLen (hacl.u8 0)) (dbLen - salt.length - 1) (hacl.u8 1))
      (dbLen - salt.length - 1 + 1) salt.length salt =
      List.replicate (dbLen - salt.length - 1) 0x00 ++ [0x01] ++ salt := by
  obtain ⟨ps, rfl⟩ : ∃ ps, dbLen = ps + 1 + salt.length := ⟨dbLen - salt.length - 1, by omega⟩
  simp [hacl_updateSub, hacl.create, hacl.upd, List.replicate_add, hacl.u8, List.take_append,
    List.drop_append]
  omega

/-- `pss_encode`'s `em`. -/
theorem hacl_em (maskedDB m1Hash : List Byte) (emLen dbLen hLen : Nat)
    (hdb : maskedDB.length = dbLen) (hh : m1Hash.length = hLen) (he : emLen = dbLen + hLen + 1) :
    hacl.upd (hacl.updateSub (hacl.updateSub (hacl.create emLen (hacl.u8 0)) 0 dbLen maskedDB) dbLen
      hLen m1Hash) (emLen - 1) (hacl.u8 0xbc) = maskedDB ++ m1Hash ++ [0xbc] := by
  subst hdb hh he
  rw [hacl.create, List.replicate_add, List.replicate_add]
  simp [hacl_updateSub, hacl.upd, hacl.u8]

/-- `0xff >>> (8 - k)` is the low `k` bits. -/
theorem hacl_low_mask :
    ∀ k < 8, 0 < k → hacl.u8 0xff >>> (8 - k) = BitVec.ofNat 8 (2 ^ k - 1) := by
  decide

/-- `db_zero` clears the bits above `emBits`, as step 11 of EMSA-PSS-ENCODE
does. -/
theorem hacl_dbZero (db : List Byte) (emBits : Nat) (hem : 0 < emBits) :
    hacl.dbZero db emBits = db.modifyHead fun b =>
      b &&& BitVec.ofNat 8 (2 ^ (8 - (8 * hacl.blocks emBits 8 - emBits)) - 1) := by
  cases db with
  | nil => simp [hacl.dbZero, hacl.upd]
  | cons x xs =>
    simp only [hacl.dbZero]
    split_ifs with h
    · rw [show 8 - (8 * hacl.blocks emBits 8 - emBits) = emBits % 8 by unfold hacl.blocks; omega,
        hacl_low_mask _ (by omega) h]
      simp [hacl.upd, hacl.index]
    · rw [show 8 - (8 * hacl.blocks emBits 8 - emBits) = 8 by unfold hacl.blocks; omega,
        show BitVec.ofNat 8 (2 ^ 8 - 1) = BitVec.allOnes 8 by decide]
      simp only [List.modifyHead_cons, BitVec.and_allOnes]

/-- EMSA-PSS-ENCODE is `pss_encode` wherever HACL* defines it: the encoded
message fits. -/
theorem hacl_pssEncode (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (hL : 0 < hacl.hashLength a) (hH : ∀ x, (hash a x).length = hacl.hashLength a) (sLen : Nat)
    (salt : List Byte) (hsalt : salt.length = sLen) (msgLen : Nat) (msg : List Byte) (emBits : Nat)
    (hem : 0 < emBits) (hfit : hacl.hashLength a + sLen + 2 ≤ hacl.blocks emBits 8) :
    emsaPssEncode (hash a) (hacl.hashLength a) msg salt emBits =
      some (hacl.pssEncode hash a sLen salt msgLen msg emBits) := by
  subst hsalt
  have hEm : (emBits + 7) / 8 = hacl.blocks emBits 8 := by unfold hacl.blocks; omega
  simp only [emsaPssEncode, hacl.pssEncode, hEm]
  rw [hacl_m1 _ _ _ _ (hH msg) rfl, hacl_db _ _ (by omega), hacl_mgfHash _ _ hL _ _ _ (hH _),
    show hacl.blocks emBits 8 - hacl.hashLength a - 1 - salt.length - 1 =
      hacl.blocks emBits 8 - salt.length - hacl.hashLength a - 2 by omega]
  have hmask := mgf1_length (hash a) _ hL hH (hash a (List.replicate 8 0 ++ hash a msg ++ salt))
    (hacl.blocks emBits 8 - hacl.hashLength a - 1)
  have hdb : (List.replicate (hacl.blocks emBits 8 - salt.length - hacl.hashLength a - 2) (0 : Byte)
      ++ [1] ++ salt).length = hacl.blocks emBits 8 - hacl.hashLength a - 1 := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  rw [hacl_xorBytes _ _ (hdb.trans hmask.symm), hacl_dbZero _ _ hem,
    hacl_em _ _ _ (hacl.blocks emBits 8 - hacl.hashLength a - 1) _
      (by rw [List.length_modifyHead, List.length_zipWith, hdb, hmask, Nat.min_self]) (hH _)
      (by omega)]
  split
  · omega
  · rfl

/-- `pss_verify_`'s `pad2`. -/
theorem hacl_pad2 (n : Nat) :
    hacl.upd (hacl.create (n + 1) (hacl.u8 0)) n (hacl.u8 1) = List.replicate n 0x00 ++ [0x01] := by
  simp [hacl.upd, hacl.create, List.replicate_succ', hacl.u8]

/-- A padding string, as `pss_verify_` and step 10 of EMSA-PSS-VERIFY check it. -/
theorem take_succ_eq_pad (l : List Byte) (n : Nat) (hn : n < l.length) :
    l.take (n + 1) = List.replicate n 0x00 ++ [0x01] ↔
      (∀ b ∈ l.take n, b = 0x00) ∧ l[n]? = some 0x01 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h
      (by simp; omega : (l.take n).length = (List.replicate n (0 : Byte)).length)
    rw [List.eq_replicate_iff] at h1
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨h1.2, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    simp only [Option.some.injEq] at h2
    have : l.take n = List.replicate n 0 := List.eq_replicate_iff.mpr ⟨by simp; omega, h1⟩
    rw [h2, this]

/-- `pss_verify`'s check of `em_0`, the bits above `emBits`. -/
theorem hacl_em0 (x : Byte) (emBits : Nat) (hem : 0 < emBits) :
    ((if emBits % 8 > 0 then x &&& hacl.u8 255 <<< (emBits % 8) else hacl.u8 0) == 0) =
      decide (x.toNat < 2 ^ (8 - (8 * hacl.blocks emBits 8 - emBits))) := by
  have hm : ∀ k < 8, 0 < k → ∀ n < 256,
      ((BitVec.ofNat 8 n &&& hacl.u8 255 <<< k) == 0) = decide (n < 2 ^ k) := by
    decide
  split_ifs with h
  · rw [show 8 - (8 * hacl.blocks emBits 8 - emBits) = emBits % 8 by unfold hacl.blocks; omega,
      ← hm _ (by omega) h _ x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [show 8 - (8 * hacl.blocks emBits 8 - emBits) = 8 by unfold hacl.blocks; omega]
    simp [hacl.u8, x.isLt]

/-- An encoded message's parts: `maskedDB`, of at least one octet, `H`, and
its last octet. -/
theorem split_em (em : List Byte) (dbLen hLen : Nat) (hd : 0 < dbLen)
    (h : em.length = dbLen + hLen + 1) :
    ∃ x xs h' z, em = x :: xs ++ h' ++ [z] ∧ xs.length + 1 = dbLen ∧ h'.length = hLen := by
  obtain ⟨l, z, rfl⟩ : ∃ l z, em = l ++ [z] := by
    rcases List.eq_nil_or_concat em with rfl | ⟨l, z, rfl⟩
    · simp at h
    · exact ⟨l, z, List.concat_eq_append ..⟩
  obtain ⟨x, xs, hl⟩ : ∃ x xs, l = x :: xs := by
    cases l with
    | nil => simp at h; omega
    | cons x xs => exact ⟨x, xs, rfl⟩
  subst hl
  simp at h
  refine ⟨x, xs.take (dbLen - 1), xs.drop (dbLen - 1), z, ?_, ?_, ?_⟩
  · simp
  · simp; omega
  · simp; omega

/-- EMSA-PSS-VERIFY is `pss_verify` for an encoded message of `emLen`
octets. -/
theorem hacl_pssVerify (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (hL : 0 < hacl.hashLength a) (hH : ∀ x, (hash a x).length = hacl.hashLength a)
    (sLen msgLen : Nat) (msg em : List Byte) (emBits : Nat) (hem : 0 < emBits)
    (hlen : em.length = hacl.blocks emBits 8) :
    hacl.pssVerify hash a sLen msgLen msg emBits em = true ↔
      emsaPssVerify (hash a) (hacl.hashLength a) msg em emBits sLen := by
  simp only [hacl.pssVerify, emsaPssVerify, hlen]
  by_cases hfit : hacl.blocks emBits 8 < sLen + hacl.hashLength a + 2
  · simp only [hfit, ite_true, Bool.false_eq_true, false_iff]
    omega
  obtain ⟨x, xs, h', z, rfl, hxs, hh'⟩ :=
    split_em em (hacl.blocks emBits 8 - hacl.hashLength a - 1) (hacl.hashLength a) (by omega)
      (by omega)
  have hd : hacl.blocks emBits 8 - hacl.hashLength a - 1 = (x :: xs).length := by simp; omega
  have hT : (x :: xs ++ h' ++ [z]).take (hacl.blocks emBits 8 - hacl.hashLength a - 1) =
      x :: xs := by
    rw [hd]; simp
  have hD : ((x :: xs ++ h' ++ [z]).drop (hacl.blocks emBits 8 - hacl.hashLength a - 1)).take
      (hacl.hashLength a) = h' := by
    rw [hd]; simp [← hh']
  have hI0 : hacl.index (x :: xs ++ h' ++ [z]) 0 = x := rfl
  have hassoc : x :: xs ++ h' ++ [z] = (x :: xs ++ h') ++ [z] := by simp
  have hIl : hacl.index (x :: xs ++ h' ++ [z]) (hacl.blocks emBits 8 - 1) = z := by
    rw [hassoc, show hacl.blocks emBits 8 - 1 = (x :: xs ++ h').length by simp; omega]
    simp [hacl.index]
  have hmask := mgf1_length (hash a) _ hL hH h' (hacl.blocks emBits 8 - hacl.hashLength a - 1)
  simp only [hfit, ↓reduceIte, hI0, hIl, hacl_em0 x emBits hem, hT, hD, hacl.pssVerify_, hacl.sub,
    hacl.slice, List.drop_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_left]
  rw [hacl_mgfHash _ _ hL _ _ _ hh', hacl_xorBytes _ _ (by rw [hmask, hd]),
    List.zipWith_comm_of_comm fun x y => BitVec.xor_comm x y,
    hacl_dbZero _ _ hem]
  generalize hDB : List.modifyHead _ (List.zipWith _ (x :: xs) _) = DB
  have hDBl : DB.length = hacl.blocks emBits 8 - hacl.hashLength a - 1 := by
    rw [← hDB, List.length_modifyHead, List.length_zipWith, hmask, hd, Nat.min_self]
  rw [show hacl.blocks emBits 8 - sLen - hacl.hashLength a - 1 =
      (hacl.blocks emBits 8 - hacl.hashLength a - sLen - 2) + 1 by omega, Nat.add_sub_cancel,
    hacl_pad2, show hacl.blocks emBits 8 - hacl.hashLength a - 1 - sLen =
      (hacl.blocks emBits 8 - hacl.hashLength a - sLen - 2) + 1 by omega,
    hacl_m1 _ _ _ _ (hH msg) (by simp; omega),
    List.take_of_length_le
      (l := List.drop (hacl.blocks emBits 8 - hacl.hashLength a - sLen - 2 + 1) DB) (i := sLen)
      (by simp; omega), hassoc]
  simp only [hacl.lbytesEq,
    take_succ_eq_pad DB (hacl.blocks emBits 8 - hacl.hashLength a - sLen - 2) (by omega)]
  simp
  rw [show x :: (xs ++ (h' ++ [z])) = (x :: xs ++ h') ++ [z] by simp, List.getLast?_concat,
    Option.some.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by omega, h1, h2, h3, h4, h5⟩
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-! ## RSASSA-PSS -/

/-- `pow_mod`, by squaring, is `a^b mod m`. -/
theorem hacl_powMod (m a b : Nat) (hm : 1 < m) : hacl.powMod m a b = a ^ b % m := by
  unfold hacl.powMod
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [hacl.powMod_]
    split_ifs with h0 h2
    · subst h0; simp [Nat.mod_eq_of_lt hm]
    · rw [ih (b / 2) (by omega), hacl.mulMod, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih (b / 2) (by omega), hacl.mulMod, hacl.mulMod, ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2; omega

/-- HACL*'s supported hashes have outputs. -/
theorem hacl_hashLength_pos (a : HashAlg) (ha : hacl.hashIsSupported a = true) :
    0 < hacl.hashLength a := by
  cases a <;> simp_all [hacl.hashIsSupported, hacl.hashLength, hacl.isMd, hacl.wordLength,
    hacl.hashWordLength]

/-- A key's `modBits` is its modulus's size, at least 2. -/
theorem hacl_modBits (modBits : Nat) (pkey : hacl.RsapssPkey modBits) :
    2 ≤ modBits ∧ pkey.n.size = modBits := by
  obtain ⟨h1, h2⟩ := pkey.n_range
  have hmb : 2 ≤ modBits := by
    by_contra h
    interval_cases modBits <;> simp at h1 h2 <;> omega
  refine ⟨hmb, le_antisymm (Nat.size_le.mpr h2) ?_⟩
  have := Nat.lt_size.mpr h1.le
  omega

/-- `k`, the modulus's length in octets, is `blocks modBits 8`. -/
theorem hacl_octetLen (modBits : Nat) (pkey : hacl.RsapssPkey modBits) :
    octetLen pkey.n = hacl.blocks modBits 8 := by
  have := hacl_modBits modBits pkey
  unfold octetLen hacl.blocks; omega

/-- RSAVP1 is `rsapss_verify_`'s range check and `pow_mod`. -/
theorem hacl_rsavp1 (n e s : Nat) (hn : 1 < n) :
    rsavp1 n e s = if s < n then some (hacl.powMod n s e) else none := by
  rw [rsavp1, hacl_powMod _ _ _ hn]

/-- RSASSA-PSS-SIGN, by the CRT, is `rsapss_sign`, with `d`, for a key whose
prime factors meet RFC 8017's relations, where the hash's input bounds that
HACL* checks hold. -/
theorem hacl_rsapssSign (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (ha : hacl.hashIsSupported a = true) (hH : ∀ x, (hash a x).length = hacl.hashLength a)
    (modBits : Nat) (skey : hacl.RsapssSkey modBits) (p q dP dQ qInv : Nat)
    (hkey : CrtRelations skey.pkey.n p q skey.d dP dQ qInv skey.pkey.e)
    (hp : p.Prime) (hq : q.Prime)
    (sLen : Nat) (salt : List Byte) (hsalt : salt.length = sLen) (msg : List Byte) :
    hacl.rsapssSign hash a modBits skey sLen salt msg.length msg =
      if sLen + hacl.hashLength a + 8 ≤ hacl.maxSizeT ∧
          hacl.lessThanMaxInputLength (sLen + hacl.hashLength a + 8) a ∧
          hacl.lessThanMaxInputLength msg.length a then
        rsassaPssSign skey.pkey.n p q dP dQ qInv (hash a) (hacl.hashLength a) msg salt
      else none := by
  have hL := hacl_hashLength_pos a ha
  obtain ⟨hmb, hsize⟩ := hacl_modBits modBits skey.pkey
  have hn := skey.pkey.n_range
  unfold hacl.rsapssSign
  by_cases hb : sLen + hacl.hashLength a + 8 ≤ hacl.maxSizeT ∧
      hacl.lessThanMaxInputLength (sLen + hacl.hashLength a + 8) a ∧
      hacl.lessThanMaxInputLength msg.length a
  · simp only [hb, and_self, ↓reduceIte]
    by_cases hfit : sLen + hacl.hashLength a + 2 ≤ hacl.blocks (modBits - 1) 8
    · have hEnc := hacl_pssEncode hash a hL hH sLen salt hsalt msg.length msg (modBits - 1) (by omega)
        (by omega)
      obtain ⟨-, hlt⟩ := emsaPssEncode_lt (hash a) _ hL hH msg salt (modBits - 1) _ hEnc
      have hmn : os2ip (hacl.pssEncode hash a sLen salt msg.length msg (modBits - 1)) < skey.pkey.n := by
        omega
      have hn1 : 1 < skey.pkey.n := by have : 1 ≤ 2 ^ (modBits - 1) := Nat.one_le_two_pow; omega
      have hs : _ % skey.pkey.n < skey.pkey.n := Nat.mod_lt
        (os2ip (hacl.pssEncode hash a sLen salt msg.length msg (modBits - 1)) ^ skey.d) (by omega)
      have hk : skey.pkey.n < 2 ^ (8 * hacl.blocks modBits 8) :=
        lt_of_lt_of_le hn.2 (Nat.pow_le_pow_right (by norm_num) (by unfold hacl.blocks; omega))
      simp only [hfit, hsize, decide_true, Bool.and_true, ↓reduceIte, hacl.rsapssSign_, hacl_os2ip,
        hacl_powMod _ _ _ hn1, hkey.pow_pow_eq hp hq hmn, beq_self_eq_true, rsassaPssSign, hEnc, Option.bind_some,
        hkey.rsasp1Crt_eq hp hq, hacl_i2osp, hacl_octetLen, show _ < 2 ^ (8 * hacl.blocks modBits 8) from hs.trans hk]
    · have hshort : (modBits - 1 + 7) / 8 < hacl.hashLength a + salt.length + 2 := by
        unfold hacl.blocks at hfit; omega
      simp [hfit, hsize, rsassaPssSign, emsaPssEncode, hshort]
  · simp [hb]

/-- A key meeting RFC 8017's relations with prime factors is one of HACL*'s,
which takes `n` of `modBits` bits and positive exponents. -/
theorem CrtRelations.hacl_skey {N P Q D DP DQ QINV E : Nat}
    (h : CrtRelations N P Q D DP DQ QINV E) (hP : P.Prime) (hQ : Q.Prime) :
    ∃ skey : hacl.RsapssSkey N.size, skey.pkey.n = N ∧ skey.pkey.e = E ∧ skey.d = D := by
  have hodd := h.odd hP hQ
  have h1 : 1 < N := by
    rw [h.1]; exact lt_of_lt_of_le hP.one_lt (Nat.le_mul_of_pos_right _ hQ.pos)
  have hs : 1 < N.size := Nat.lt_size.mpr h1
  have hle : 2 ^ (N.size - 1) ≤ N := Nat.lt_size.mp (by omega)
  have hne : 2 ^ (N.size - 1) ≠ N := fun he => by
    rw [← he, Nat.two_pow_mod_two_eq_one] at hodd; omega
  exact ⟨⟨⟨N, E, by omega, ⟨lt_of_le_of_ne hle hne, Nat.lt_size_self N⟩, h.e_pos⟩, D, h.d_pos⟩,
    rfl, rfl, rfl⟩

/-- RSASSA-PSS-VERIFY is `rsapss_verify` where the hash's input bounds that
HACL* checks hold. -/
theorem hacl_rsapssVerify (hash : HashAlg → List Byte → List Byte) (a : HashAlg)
    (ha : hacl.hashIsSupported a = true) (hH : ∀ x, (hash a x).length = hacl.hashLength a)
    (modBits : Nat) (pkey : hacl.RsapssPkey modBits) (sLen k : Nat) (sgnt : List Byte)
    (hk : sgnt.length = k) (msg : List Byte) :
    hacl.rsapssVerify hash a modBits pkey sLen k sgnt msg.length msg = true ↔
      (sLen + hacl.hashLength a + 8 ≤ hacl.maxSizeT ∧
        hacl.lessThanMaxInputLength (sLen + hacl.hashLength a + 8) a ∧
        hacl.lessThanMaxInputLength msg.length a) ∧
      rsassaPssVerify pkey.n pkey.e (hash a) (hacl.hashLength a) msg sgnt sLen := by
  subst hk
  have hL := hacl_hashLength_pos a ha
  obtain ⟨hmb, hsize⟩ := hacl_modBits modBits pkey
  have hn := pkey.n_range
  have hem : (modBits - 1 + 7) / 8 = hacl.blocks (modBits - 1) 8 := by unfold hacl.blocks; omega
  have hn1 : 1 < pkey.n := by have : 1 ≤ 2 ^ (modBits - 1) := Nat.one_le_two_pow; omega
  simp only [hacl.rsapssVerify, hacl.rsapssVerify_, rsassaPssVerify, hacl_rsavp1 _ _ _ hn1, hsize,
    hacl_octetLen, hem, hacl_os2ip, hacl_powMod _ _ _ hn1, hacl_i2osp]
  have hpv : ∀ m, hacl.pssVerify hash a sLen msg.length msg (modBits - 1)
      (hacl.i2osp (hacl.blocks (modBits - 1) 8) m) = true ↔
      emsaPssVerify (hash a) (hacl.hashLength a) msg (hacl.i2osp (hacl.blocks (modBits - 1) 8) m)
        (modBits - 1) sLen := fun m =>
    hacl_pssVerify hash a hL hH sLen msg.length msg _ (modBits - 1) (by omega)
      (by simp [hacl.i2osp, hacl_natToIntseqBe_length])
  rw [mul_comm (hacl.blocks (modBits - 1) 8) 8]
  by_cases hs : os2ip sgnt < pkey.n <;>
    by_cases hm : os2ip sgnt ^ pkey.e % pkey.n < 2 ^ (8 * hacl.blocks (modBits - 1) 8) <;>
    simp [hs, hm, hpv]

end rind.spec.rsa
