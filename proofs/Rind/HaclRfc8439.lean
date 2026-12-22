-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.S2nChaCha20Poly1305
import Rind.AesKw
@[expose] public section

/-!
# HACL*'s ChaCha20, Poly1305 and AEAD

Transliterated from the revision used by `admin/import-hacl`.

* https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Chacha20.fst
* https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Poly1305.fst
* https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Chacha20Poly1305.fst

Sequences are lists, updated by `set`. The four disjoint writes of `setup`
cover the initial state, so concatenate their values. For Lib.ByteSequence's
little-endian conversions use `s2n.chacha20Words` (one word per four-byte
slice), `BitVec.toLEBytes` and `s2n.numOfBytelist`. Lib.Sequence's
`map_blocks` and `repeat_blocks` traverse full blocks in increasing order
and handle the remainder separately. Erase secrecy and size refinements,
retaining key and nonce lengths as hypotheses. Counters and length fields
wrap at their specified widths beyond the F* input domain.
-/

namespace rind.spec.hacl

abbrev Bytes := List (BitVec 8)
abbrev State := List (BitVec 32)

/-! ## Spec.Chacha20 -/

def line (a b d rot : Nat) (s : State) : State :=
  let s := s.set a (s[a]! + s[b]!)
  s.set d ((s[d]! ^^^ s[a]!).rotateLeft rot)

def quarterRound (a b c d : Nat) (s : State) : State :=
  s |> line a b d 16 |> line c d b 12 |> line a b d 8 |> line c d b 7

def doubleRound (s : State) : State :=
  s |> quarterRound 0 4 8 12 |> quarterRound 1 5 9 13
    |> quarterRound 2 6 10 14 |> quarterRound 3 7 11 15
    |> quarterRound 0 5 10 15 |> quarterRound 1 6 11 12
    |> quarterRound 2 7 8 13 |> quarterRound 3 4 9 14

def addCounter (s : State) (i : Nat) : State :=
  s.set 12 (s[12]! + BitVec.ofNat 32 i)

def core (i : Nat) (s : State) : State :=
  let k := doubleRound^[10] (addCounter s i)
  addCounter (List.zipWith (· + ·) k s) i

def init (key nonce : Bytes) (c : BitVec 32) : State :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
    (s2n.chacha20Words 8 key ++ (c :: s2n.chacha20Words 3 nonce))

def keyBlock (s : State) : Bytes := (core 0 s).flatMap BitVec.toLEBytes

def encryptBlock (s : State) (i : Nat) (b : Bytes) : Bytes :=
  (List.zipWith (· ^^^ ·) (s2n.chacha20Words 16 b) (core i s)).flatMap BitVec.toLEBytes

def encryptLast (s : State) (i : Nat) (b : Bytes) : Bytes :=
  (encryptBlock s i (b ++ List.replicate (64 - b.length) 0)).take b.length

def encryptBytes (key nonce : Bytes) (c : BitVec 32) (msg : Bytes) : Bytes :=
  let s := init key nonce c
  let n := msg.length / 64
  let bs := (List.range n).flatMap fun i => encryptBlock s i ((msg.drop (64 * i)).take 64)
  if msg.length % 64 > 0 then bs ++ encryptLast s n (msg.drop (64 * n)) else bs

private theorem doubleRound_eq (s : State) (hs : s.length = 16) :
    doubleRound s = chacha20.innerBlock s := by
  match s, hs with
  | [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15], _ =>
    simp only [doubleRound, quarterRound, line, chacha20.innerBlock, chacha20.quarterRound,
      chacha20.qr, List.getElem!_cons_zero, List.getElem!_cons_succ, List.set_cons_zero,
      List.set_cons_succ]

private theorem rounds_eq (s : State) (hs : s.length = 16) (n : Nat) :
    doubleRound^[n] s = s2n.chacha20Rounds n s := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, s2n.chacha20Rounds]
  | succ n ih =>
    have hl := (s2n.chacha20Rounds_eq _ hs n).2
    rw [Function.iterate_succ_apply', ih, doubleRound_eq _ hl, s2n.chacha20Rounds,
      s2n.chacha20DoubleRound_eq _ hl]

private theorem addCounter_init (key nonce : Bytes) (c : BitVec 32) (i : Nat) :
    addCounter (init key nonce c) i = init key nonce (c + BitVec.ofNat 32 i) := rfl

-- The second increment supplies the counter to the feed-forward add.
private theorem addCounter_sum (k s : State) (i : Nat) :
    addCounter (List.zipWith (· + ·) k s) i = List.zipWith (· + ·) k (addCounter s i) := by
  unfold addCounter
  apply List.ext_getElem (by simp)
  intro j h h'
  simp only [List.length_set, List.length_zipWith] at h h'
  by_cases hj : 12 = j
  · subst j
    simp only [List.getElem_set_self, getElem!_pos (List.zipWith (· + ·) k s) 12 (by simp; omega), List.getElem_zipWith,
      getElem!_pos s 12 (by omega), BitVec.add_assoc]
  · rw [List.getElem_set_ne hj, List.getElem_zipWith, List.getElem_zipWith, List.getElem_set_ne hj]

private theorem core_eq (key nonce : Bytes) (c : BitVec 32) (i : Nat) :
    (core i (init key nonce c)).flatMap BitVec.toLEBytes =
      s2n.chacha20Block key (c + BitVec.ofNat 32 i) nonce := by
  have hs := s2n.length_chacha20State key (c + BitVec.ofNat 32 i) nonce
  have hr := (s2n.chacha20Rounds_eq _ hs 10).2
  simp only [core, addCounter_sum, addCounter_init, s2n.chacha20Block]
  rw [s2n.map2_eq _ _ _ (by rw [hr, hs]), s2n.foldr_bytelistOfNum, ← rounds_eq _ hs]
  rfl

/-- The key block at any initial counter, including HACL*'s key_block0. -/
theorem block_eq (key nonce : Bytes) (c : BitVec 32) (hk : key.length = 32)
    (hn : nonce.length = 12) :
    keyBlock (init key nonce c) = chacha20.block key c nonce := by
  rw [keyBlock, core_eq, show c + BitVec.ofNat 32 0 = c from BitVec.add_zero c,
    s2n.chacha20Block_eq _ _ _ hk hn]

private theorem words_bytes (b : Bytes) (n : Nat) (h : 4 * n ≤ b.length) :
    (s2n.chacha20Words n b).flatMap BitVec.toLEBytes = b.take (4 * n) := by
  induction n with
  | zero => simp [s2n.chacha20Words]
  | succ n ih =>
    unfold s2n.chacha20Words at *
    rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega),
      List.map_singleton, List.flatMap_singleton, Nat.mul_succ, List.take_add,
      s2n.take_four (by omega), s2n.le32_eq, chacha20.le32, exec.packLE_eq,
      rind.vale.toLEBytes_fromLEBytes]

private theorem xor_bytes (x y : State) :
    (List.zipWith (· ^^^ ·) x y).flatMap BitVec.toLEBytes =
      List.zipWith (· ^^^ ·) (x.flatMap BitVec.toLEBytes) (y.flatMap BitVec.toLEBytes) := by
  induction x generalizing y with
  | nil => simp
  | cons a x ih =>
    cases y with
    | nil => simp
    | cons b y =>
      simp only [List.zipWith_cons_cons, List.flatMap_cons, rind.vale.toLEBytes_xor,
        rind.vale.xorBytes, ih, List.zipWith_append (by simp : a.toLEBytes.length = b.toLEBytes.length)]

private theorem encryptBlock_eq (key nonce : Bytes) (c : BitVec 32) (hk : key.length = 32)
    (hn : nonce.length = 12) (i : Nat) (b : Bytes) (hb : b.length = 64) :
    encryptBlock (init key nonce c) i b =
      List.zipWith (· ^^^ ·) b (chacha20.block key (c + BitVec.ofNat 32 i) nonce) := by
  rw [encryptBlock, xor_bytes, words_bytes _ _ (by omega), List.take_of_length_le (by omega),
    core_eq, s2n.chacha20Block_eq _ _ _ hk hn]

/-- Word XOR and the padded, truncated last block give RFC 8439 byte encryption. -/
theorem encrypt_eq (key nonce : Bytes) (c : BitVec 32) (msg : Bytes) (hk : key.length = 32)
    (hn : nonce.length = 12) :
    encryptBytes key nonce c msg = chacha20.encrypt key c nonce msg := by
  let n := msg.length / 64
  let block := fun i => chacha20.block key (c + BitVec.ofNat 32 i) nonce
  have whole : (List.range n).flatMap (fun i =>
      encryptBlock (init key nonce c) i ((msg.drop (64 * i)).take 64)) =
      (List.range n).flatMap fun i => List.zipWith (· ^^^ ·) ((msg.drop (64 * i)).take 64) (block i) := by
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact encryptBlock_eq _ _ _ hk hn _ _ (by simp; omega)
  simp only [encryptBytes, chacha20.encrypt]
  rw [whole]
  split
  · have hl : (msg.drop (64 * n)).length < 64 := by simp; omega
    rw [show (msg.length + 63) / 64 = n + 1 by omega, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.take_of_length_le hl.le, encryptLast,
      encryptBlock_eq _ _ _ hk hn _ _ (by simp; omega), List.take_zipWith,
      List.take_left]
    have trunc (x y : Bytes) :
        List.zipWith (· ^^^ ·) x (y.take x.length) = List.zipWith (· ^^^ ·) x y := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp
    rw [trunc]
  · rw [show (msg.length + 63) / 64 = n by omega]

/-! ## Spec.Poly1305 -/

def prime : Nat := 2 ^ 130 - 5

def fadd (x y : Nat) := (x + y) % prime

def fmul (x y : Nat) := (x * y) % prime

def encodeR (rb : Bytes) : Nat :=
  let lo := BitVec.ofNat 64 (s2n.numOfBytelist (rb.take 8))
  let hi := BitVec.ofNat 64 (s2n.numOfBytelist ((rb.drop 8).take 8))
  (hi &&& 0x0ffffffc0ffffffc).toNat * 2 ^ 64 + (lo &&& 0x0ffffffc0fffffff).toNat

def encode (len : Nat) (b : Bytes) := fadd (2 ^ (8 * len)) (s2n.numOfBytelist b)

def update1 (r len : Nat) (b : Bytes) (acc : Nat) := fmul (fadd (encode len b) acc) r

def finish (k : Bytes) (acc : Nat) : Bytes :=
  let s := s2n.numOfBytelist ((k.drop 16).take 16)
  s2n.bytelistOfNum 16 ((acc + s) % 2 ^ 128)

def update (text : Bytes) (acc r : Nat) : Nat :=
  let n := text.length / 16
  let a := (List.range n).foldl (fun a i => update1 r 16 ((text.drop (16 * i)).take 16) a) acc
  let len := text.length % 16
  if len = 0 then a else update1 r len (text.drop (16 * n)) a

def mac (msg k : Bytes) : Bytes :=
  finish k (update msg 0 (encodeR (k.take 16)))

private theorem encodeR_eq (b : Bytes) (hb : b.length = 16) :
    encodeR b = poly1305.clamp (poly1305.leNum b) := by
  let lo := poly1305.leNum (b.take 8)
  let hi := poly1305.leNum (b.drop 8)
  have bound (l : Bytes) (hl : l.length = 8) : poly1305.leNum l < 2 ^ 64 := by
    have h := Nat.ofDigits_lt_base_pow_length (b := 256) (by norm_num) (s2n.digits_lt l)
    rw [List.length_map, hl] at h
    rw [poly1305.leNum, exec.digits_eq]
    exact h
  have hlo := bound (b.take 8) (by simp [hb])
  have hhi := bound (b.drop 8) (by simp [hb])
  have split : poly1305.leNum b = lo + 2 ^ 64 * hi := by
    conv_lhs => rw [← List.take_append_drop 8 b]
    simp only [lo, hi, poly1305.leNum, exec.digits_eq, List.map_append, Nat.ofDigits_append, List.length_map,
      List.length_take, hb]
    rfl
  simp only [encodeR, s2n.numOfBytelist_eq, List.take_of_length_le (by simp [hb] :
    (b.drop 8).length ≤ 8), BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo,
    Nat.mod_eq_of_lt hhi, split, poly1305.clamp]
  let z := (lo + 2 ^ 64 * hi) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  have hm : z % 2 ^ 64 = lo &&& 0x0ffffffc0fffffff := by
    unfold z
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hd : z / 2 ^ 64 = hi &&& 0x0ffffffc0ffffffc := by
    unfold z
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, zero_add]
  change (hi &&& 0x0ffffffc0ffffffc) * 2 ^ 64 + (lo &&& 0x0ffffffc0fffffff) = z
  omega

private theorem update1_eq (r a : Nat) (b : Bytes) :
    update1 r b.length b a =
      (a + poly1305.leNum b + 2 ^ (8 * b.length)) * r % poly1305.p := by
  simp only [update1, fmul, fadd, encode, prime, poly1305.p, s2n.numOfBytelist_eq,
    Nat.mod_add_mod, Nat.mod_mul_mod]
  ac_rfl

-- A single fold including the final short block is Rind's accumulator.
private def fold (text : Bytes) (acc r n : Nat) :=
  (List.range n).foldl (fun a i =>
    let b := (text.drop (16 * i)).take 16
    update1 r b.length b a) acc

private theorem fold_congr (l : List Nat) (f g : Nat → Nat → Nat) (a : Nat)
    (h : ∀ i ∈ l, ∀ x, f x i = g x i) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, h i (by simp)]
    exact ih _ (fun j hj => h j (by simp [hj]))

private theorem update_eq (text : Bytes) (acc r : Nat) :
    update text acc r = fold text acc r ((text.length + 15) / 16) := by
  let n := text.length / 16
  have h : (List.range n).foldl (fun a i => update1 r 16 ((text.drop (16 * i)).take 16) a) acc =
      fold text acc r n := by
    unfold fold
    apply fold_congr
    intro i hi a
    rw [List.mem_range] at hi
    simp [show 16 ≤ text.length - 16 * i by omega]
  simp only [update]
  rw [h]
  split
  · rw [show (text.length + 15) / 16 = n by omega]
  · rw [show (text.length + 15) / 16 = n + 1 by omega]
    simp only [fold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.take_of_length_le (by simp; omega : (text.drop (16 * n)).length ≤ 16)]
    rw [show (text.drop (16 * n)).length = text.length % 16 by simp; omega]

/-- The two masked halves and optional final block give the RFC MAC. -/
theorem mac_eq (msg k : Bytes) (hk : k.length = 32) : mac msg k = poly1305.mac k msg := by
  simp only [mac, finish, encodeR_eq _ (by simp [hk] : (k.take 16).length = 16),
    update_eq, fold, update1_eq, s2n.numOfBytelist_eq, s2n.bytelistOfNum_eq, poly1305.mac, exec.bytesLE_eq,
    List.take_of_length_le (by simp [hk] : (k.drop 16).length ≤ 16)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem fold_append (x y : Bytes) (r a m n : Nat) (hx : x.length = 16 * m) :
    fold (x ++ y) a r (m + n) = fold y (fold x a r m) r n := by
  unfold fold
  rw [List.range_add, List.foldl_append, List.foldl_map]
  have front (i : Nat) (hi : i ∈ List.range m) :
      ((x ++ y).drop (16 * i)).take 16 = (x.drop (16 * i)).take 16 := by
    rw [List.mem_range] at hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have back (i : Nat) : (x ++ y).drop (16 * (m + i)) = y.drop (16 * i) := by
    rw [Nat.mul_add, ← hx, ← List.drop_drop, List.drop_left]
  simp only [back]
  congr 1
  apply fold_congr
  intros
  rw [front _ (by assumption)]

private theorem update_append (x y : Bytes) (r a : Nat) (hx : x.length % 16 = 0) :
    update (x ++ y) a r = update y (update x a r) r := by
  simp only [update_eq, List.length_append]
  rw [show (x.length + y.length + 15) / 16 = (x.length + 15) / 16 + (y.length + 15) / 16 by omega,
    fold_append _ _ _ _ _ _ (by omega)]

/-! ## Spec.Chacha20Poly1305 -/

def padded (r : Nat) (text : Bytes) (acc : Nat) : Nat :=
  let n := text.length / 16
  let rem := text.length % 16
  let a := update (text.take (16 * n)) acc r
  let tmp := text.drop (16 * n) ++ List.replicate (16 - rem) 0
  if rem > 0 then update1 r 16 tmp a else a

def lengths (aad ct : Bytes) : Bytes :=
  (BitVec.ofNat 64 aad.length).toLEBytes ++ (BitVec.ofNat 64 ct.length).toLEBytes

def poly1305Do (k m aad : Bytes) : Bytes :=
  let r := encodeR (k.take 16)
  let a := if aad.length ≠ 0 then padded r aad 0 else 0
  let a := if m.length ≠ 0 then padded r m a else a
  finish k (update1 r 16 (lengths aad m) a)

def polyKey (key nonce : Bytes) : Bytes :=
  (encryptBytes key nonce 0 (List.replicate 64 0)).take 32

def aeadEncrypt (key nonce msg aad : Bytes) : Bytes :=
  let ct := encryptBytes key nonce 1 msg
  ct ++ poly1305Do (polyKey key nonce) ct aad

def aeadDecrypt (key nonce ct tag aad : Bytes) : Option Bytes :=
  if poly1305Do (polyKey key nonce) ct aad = tag then
    some (encryptBytes key nonce 1 ct)
  else none

private theorem single (x : Bytes) (r a : Nat) (hx : x.length = 16) :
    update x a r = update1 r 16 x a := by
  simp [update, hx, show List.range 1 = [0] by rfl, List.take_of_length_le hx.le]

private theorem padded_eq (r a : Nat) (x : Bytes) :
    (if x.length ≠ 0 then padded r x a else a) =
      update (x ++ chacha20poly1305.pad16 x) a r := by
  by_cases empty : x.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    simp [chacha20poly1305.pad16, update]
  rw [ite_eq_left empty]
  simp only [padded, chacha20poly1305.pad16]
  split
  · conv_rhs => arg 1; lhs; rw [← List.take_append_drop (16 * (x.length / 16)) x]
    rw [List.append_assoc, update_append _ _ _ _ (by simp; omega),
      Nat.mod_eq_of_lt (show 16 - x.length % 16 < 16 by omega)]
    exact (single (x.drop (16 * (x.length / 16)) ++ List.replicate (16 - x.length % 16) 0)
      r _ (by simp; omega)).symm
  · rw [List.take_of_length_le (by omega), show (16 - x.length % 16) % 16 = 0 by omega]
    simp

private theorem poly1305Do_eq (k ct aad : Bytes) (hk : k.length = 32) :
    poly1305Do k ct aad = poly1305.mac k (chacha20poly1305.macData aad ct) := by
  have whole (x : Bytes) : (x ++ chacha20poly1305.pad16 x).length % 16 = 0 := by
    simp [chacha20poly1305.pad16]
    omega
  have data : chacha20poly1305.macData aad ct =
      (aad ++ chacha20poly1305.pad16 aad) ++
        ((ct ++ chacha20poly1305.pad16 ct) ++ lengths aad ct) := by
    simp [chacha20poly1305.macData, lengths]
  rw [← mac_eq _ k hk, data]
  simp only [mac, poly1305Do, padded_eq, update_append _ _ _ _ (whole aad),
    update_append _ _ _ _ (whole ct), single (lengths aad ct) _ _ (by simp [lengths])]

private theorem polyKey_eq (key nonce : Bytes) (hk : key.length = 32) (hn : nonce.length = 12) :
    polyKey key nonce = chacha20poly1305.otk key nonce := by
  have zeros (x : Bytes) (hx : x.length = 64) :
      List.zipWith (· ^^^ ·) (List.replicate 64 (0 : BitVec 8)) x = x := by
    apply List.ext_getElem (by simp [hx])
    intro i hi hi'
    simp only [List.getElem_zipWith, List.getElem_replicate]
    exact BitVec.zero_xor
  rw [polyKey, encrypt_eq _ _ _ _ hk hn, chacha20.encrypt, List.length_replicate,
    show List.range ((64 + 63) / 64) = [0] by rfl, List.flatMap_singleton,
    Nat.mul_zero, List.drop_zero, List.take_of_length_le (by simp : (List.replicate 64 (0 : BitVec 8)).length ≤ 64),
    show (0 : BitVec 32) + BitVec.ofNat 32 0 = 0 by rfl, zeros _ (s2n.length_block _ _ _ hk hn)]
  rfl

private theorem tag_eq (key nonce ct aad : Bytes) (hk : key.length = 32) (hn : nonce.length = 12) :
    poly1305Do (polyKey key nonce) ct aad =
      poly1305.mac (chacha20poly1305.otk key nonce) (chacha20poly1305.macData aad ct) := by
  rw [polyKey_eq _ _ hk hn, poly1305Do_eq _ _ _ (by
    simp [chacha20poly1305.otk, s2n.length_block _ _ _ hk hn])]

/-- HACL* appends the tag to the ciphertext returned separately by Rind. -/
theorem seal_eq (key nonce msg aad : Bytes) (hk : key.length = 32) (hn : nonce.length = 12) :
    aeadEncrypt key nonce msg aad =
      let result := chacha20poly1305.seal key nonce aad msg
      result.1 ++ result.2 := by
  simp only [aeadEncrypt, encrypt_eq _ _ _ _ hk hn, tag_eq _ _ _ _ hk hn, chacha20poly1305.seal]

/-- HACL* releases plaintext exactly when Rind's authentication bit is set. -/
theorem open_eq (key nonce ct tag aad : Bytes) (hk : key.length = 32) (hn : nonce.length = 12) :
    aeadDecrypt key nonce ct tag aad =
      let result := chacha20poly1305.open key nonce aad ct tag
      if result.2 then some result.1 else none := by
  simp only [aeadDecrypt, encrypt_eq _ _ _ _ hk hn, tag_eq _ _ _ _ hk hn, chacha20poly1305.open,
    beq_iff_eq]

end rind.spec.hacl
