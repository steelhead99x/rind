module
public import Rind.BytesLayout
public import Rind.VgChaCha20
public import Rind.VgCurve25519
@[expose] public section
open Aeneas Aeneas.Std rind.spec
open VG.Spec.ChaCha20 (bytesAt leftAt restAt keystreamOf wordLE)

/-!
# What both targets' proofs of `cipher::ChaCha20`'s glue share

x86_64 and aarch64 keep the key and the block counter and nonce as `u32`
words, whose little-endian bytes are what pyca/verified-garbage's (VG's)
routines read, and start a keystream with `init` that the `apply` routines
XOR in. These facts about the words and that keystream name nothing either
target's translation defines, so both `Rind.X86_64.VgChaCha20` and
`Rind.Aarch64.VgChaCha20` take them from here, as do the facts about lists
and `chacha20.encrypt` that both targets' loops over a buffer use.
-/

namespace rind.spec.vg

theorem length_wordBytes (ws : List U32) : (wordBytes ws).length = 4 * ws.length := by
  rw [wordBytes, length_flatMap_toLEBytes, List.length_map]

theorem wordBytes_drop_one (ws : List U32) : (wordBytes ws).drop 4 = wordBytes (ws.drop 1) := by
  cases ws with
  | nil => simp [wordBytes]
  | cons w ws =>
    simp only [wordBytes, List.map_cons, List.flatMap_cons, List.drop_one, List.tail_cons]
    rw [List.drop_append_of_le_length (by simp [BitVec.toLEBytes_length]),
      List.drop_eq_nil_of_le (by simp [BitVec.toLEBytes_length]), List.nil_append]

theorem wordLE_wordBytes (ws : List U32) (h : 0 < ws.length) : wordLE (wordBytes ws) 0 = ws[0]!.bv := by
  rw [wordBytes, wordLE_flatMap _ 0 (by simpa using h)]
  cases ws with
  | nil => simp at h
  | cons w ws => rfl

/-- Words read from bytes, as `Rind.Spec`'s `words` reads them, written back
out are those bytes. -/
theorem wordBytes_of_words (ws : List U32) (b : List (BitVec 8)) (n : Nat) (hb : b.length = 4 * n)
    (hw : ws.map (·.bv) = chacha20.words b) : wordBytes ws = b := by
  rw [wordBytes, hw, flatMap_words b n hb]

/-- The block counter and nonce read back from the words of their bytes. -/
theorem counter_nonce_words (ws : List U32) (c : BitVec 32) (n : List (BitVec 8)) (h0 : 0 < ws.length)
    (h : wordBytes ws = c.toLEBytes ++ n) : ws[0]!.bv = c ∧ wordBytes (ws.drop 1) = n := by
  have hT : c.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  refine ⟨?_, by rw [← wordBytes_drop_one, h, List.drop_left' hT]⟩
  rw [← wordLE_wordBytes _ h0, h]
  conv_rhs => rw [← wordLE_toLEBytes c]
  simp only [VG.Spec.ChaCha20.wordLE, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
  rw [List.getElem?_append_left (by simp [hT]), List.getElem?_append_left (by simp [hT]),
    List.getElem?_append_left (by simp [hT]), List.getElem?_append_left (by simp [hT])]

/-- VG's theorems hold for any memory holding the state: memory holding only
the state's 768 bytes, from address 0, does. -/
theorem bytesAt_mem_state (x : Std.Array U8 768#usize) : bytesAt (vg.mem (bvs x.val)) 0 768 = bvs x.val := by
  have hx : (bvs x.val).length = 768 := by simp [bvs]
  simpa [hx] using bytesAt_mem (bvs x.val) (by rw [hx]; decide)

/-- What a state `init` started holds, for a buffer the keystream covers. -/
theorem leftAt_init (m : VG.Mem) (p : VG.Addr) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize)
    (hr : restAt m p = keystreamOf (wordBytes key.val) (wordBytes counter_nonce.val)) (n : Nat)
    (hl : counter_nonce.val[0]!.val + (n + 63) / 64 ≤ 2 ^ 32) : n ≤ leftAt m p := by
  rw [← length_restAt, hr, length_keystreamOf _ _ (by simp [length_wordBytes])
    (by simp [length_wordBytes]), wordLE_wordBytes _ (by simp)]
  simp only [UScalar.bv_toNat]
  omega

/-- The keystream `init` sets up, XORed into a buffer it covers. -/
theorem keystream_encrypt (key : Std.Array U32 8#usize) (counter_nonce : Std.Array U32 4#usize)
    (msg : List (BitVec 8)) (hl : counter_nonce.val[0]!.val + (msg.length + 63) / 64 ≤ 2 ^ 32) :
    List.zipWith (· ^^^ ·) msg
        ((keystreamOf (wordBytes key.val) (wordBytes counter_nonce.val)).take msg.length) =
      chacha20.encrypt (wordBytes key.val) counter_nonce.val[0]!.bv
        (wordBytes (counter_nonce.val.drop 1)) msg := by
  have hk : (wordBytes key.val).length = 32 := by simp [length_wordBytes]
  have hn : (wordBytes counter_nonce.val).length = 16 := by simp [length_wordBytes]
  rw [keystreamOf_encrypt _ _ _ hk hn, wordLE_wordBytes _ (by simp), wordBytes_drop_one]
  rw [length_keystreamOf _ _ hk hn, wordLE_wordBytes _ (by simp)]
  simp only [UScalar.bv_toNat]
  omega

/-- Setting each index of a list from `k` on to `f`'s value there. -/
theorem foldl_set_range' {α : Type} (f : Nat → α) (a : List α) (k m : Nat) (h : k + m = a.length) :
    (List.range' k m).foldl (fun l i => l.set i (f i)) a = a.take k ++ (List.range' k m).map f := by
  induction m generalizing k a with
  | zero => simp [List.take_of_length_le (by omega : a.length ≤ k)]
  | succ m ih =>
    have hk : k < a.length := by omega
    rw [List.range'_succ, List.foldl_cons, ih _ (k + 1) (by simp; omega), List.map_cons, List.take_add_one,
      List.take_set_of_le (Nat.le_refl k), List.getElem?_set_self hk]
    simp

/-! ## Lists and the model's encryption, for the loops over a buffer -/

theorem list8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem list4 {α : Type} (l : List α) (h : l.length = 4) : ∃ a0 a1 a2 a3, l = [a0, a1, a2, a3] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, l⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨_, _, _, _, rfl⟩

theorem setSlice!_split {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length]

theorem length_setSlice! {α : Type} (s s' : List α) (i : Nat) : (s.setSlice! i s').length = s.length := by
  simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
  omega

/-- `chacha20.encrypt` of up to two blocks: the message XOR their keystream,
the second block's counter wrapping as the model's 32-bit counter does, which
RFC 8439 forbids and `Kernel`'s bound rules out. -/
theorem encrypt_two (key nonce msg : List (BitVec 8)) (c : BitVec 32) (hk : key.length = 32)
    (hn : nonce.length = 12) (hm : msg.length ≤ 128) :
    chacha20.encrypt key c nonce msg =
      List.zipWith (· ^^^ ·) msg (chacha20.block key c nonce ++ chacha20.block key (c + 1) nonce) := by
  have hg : ∀ j, (chacha20.block key (c + BitVec.ofNat 32 j) nonce).length = 64 :=
    fun j => s2n.length_block _ _ _ hk hn
  have h2 : chacha20.block key c nonce ++ chacha20.block key (c + 1) nonce =
      (List.range 2).flatMap fun j => chacha20.block key (c + BitVec.ofNat 32 j) nonce := by
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, BitVec.add_zero,
      show BitVec.ofNat 32 1 = 1 from rfl]
  rw [h2, s2n.zipWith_flatMap _ _ hg, chacha20.encrypt]
  set M := (msg.length + 63) / 64
  have hr : List.range 2 = List.range (M + (2 - M)) := by rw [Nat.add_sub_cancel' (by omega : M ≤ 2)]
  rw [hr, List.range_add, List.flatMap_append]
  conv => lhs; rw [← List.append_nil (List.flatMap _ _)]
  refine congrArg _ ?_
  symm
  rw [List.flatMap_eq_nil_iff]
  intro j hj
  simp only [List.mem_map, List.mem_range] at hj
  obtain ⟨k, -, rfl⟩ := hj
  have : msg.length ≤ 64 * (M + k) := by omega
  simp [List.drop_eq_nil_of_le this]

theorem encrypt_nil (key nonce : List (BitVec 8)) (c : BitVec 32) : chacha20.encrypt key c nonce [] = [] := by
  simp [chacha20.encrypt]

/-- One chunk of a loop over the buffer: the bytes before `d` are encrypted, the
rest are the message's, and the chunk from `d` to `e` is encrypted from block
`d / 64` on. -/
theorem chunk_step (K N B M S1 : List (BitVec 8)) (c0 : BitVec 32) (d e : Nat)
    (hB : B.length = M.length) (hde : d ≤ e) (he : e ≤ B.length) (hS : S1.length = e - d)
    (hd : d % 64 = 0) (h3 : B.take d = chacha20.encrypt K c0 N (M.take d)) (h4 : B.drop d = M.drop d)
    (hS1 : S1 = chacha20.encrypt K (c0 + BitVec.ofNat 32 (d / 64)) N ((M.drop d).take (e - d))) :
    (B.setSlice! d S1).take e = chacha20.encrypt K c0 N (M.take e) ∧
      (B.setSlice! d S1).drop e = M.drop e := by
  rw [setSlice!_split B S1 d (by omega)]
  have hA : (B.take d ++ S1).length = e := by simp [hS]; omega
  constructor
  · rw [List.take_left' hA, h3, hS1, ← vg.encrypt_append _ _ _ _ _ (d / 64) (by simp; omega),
      ← List.take_add, Nat.add_sub_cancel' hde]
  · rw [List.drop_left' hA, show d + S1.length = e by omega]
    rw [show e = d + (e - d) by omega, ← List.drop_drop, h4, List.drop_drop]

/-- RFC 8439's encryption of up to one block: the message XOR its keystream. -/
theorem encrypt_one (key nonce msg : List (BitVec 8)) (c : BitVec 32) (hk : key.length = 32)
    (hn : nonce.length = 12) (hm : msg.length ≤ 64) :
    chacha20.encrypt key c nonce msg = List.zipWith (· ^^^ ·) msg (chacha20.block key c nonce) := by
  have hb : (chacha20.block key c nonce).length = 64 := s2n.length_block _ _ _ hk hn
  rw [encrypt_two _ _ _ _ hk hn (by omega), ← vg.zipWith_take_length,
    List.take_append_of_le_length (by omega), vg.zipWith_take_length]

end rind.spec.vg
