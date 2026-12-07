module
public import Rind.Aarch64.ChaCha20Poly1305OpenTail
public import Rind.VgChaCha20
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)
open rind.spec.vg (length_flatMap_toLEBytes words_flatMap)

set_option linter.unusedSimpArgs false

/-!
# The key stream of rind's copy of aws-lc's aarch64 ChaCha20-Poly1305

The tails take the key stream as bytes (`KS`, `Rind.Aarch64.ChaCha20Poly1305Tail`),
and the rounds leave it in rows of 32-bit lanes (`Rows`,
`Rind.Aarch64.ChaCha20Poly1305Rounds`). `ksOf` is the key stream as bytes,
block `j` RFC 8439's block function of the state with `j + 1` added to its
counter (`keyBlock`, `bump`), and `KS_rows` turns blocks' rows in `v0` to
`v19` into `KS` of it. `stateOf` is RFC 8439's state of a key, a counter, and
a nonce, and `ksOf_encrypt` shows the message XOR `ksOf` of it is RFC 8439's
encryption from the next counter on, and `otk_r` and `otk_s` that its block
is Poly1305's key, as `final128_ok` and `finalInit_ok` leave it.
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Bytes of words and vectors -/

theorem toLEBytes_inj {w : Nat} {a b : BitVec w} (h : a.toLEBytes = b.toLEBytes) : a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← leNum_toLEBytes a, ← leNum_toLEBytes b, h]

theorem toNat_W (a b c d : BitVec 32) :
    (W a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [ofVWords, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt a.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt c.isLt]
  simp only [Nat.shiftLeft_eq]
  ring

theorem toLEBytes_W (a b c d : BitVec 32) :
    (W a b c d).toLEBytes = a.toLEBytes ++ b.toLEBytes ++ c.toLEBytes ++ d.toLEBytes := by
  apply bytes_ext (by simp [BitVec.toLEBytes_length])
  rw [leNum_toLEBytes, leNum_append, leNum_append, leNum_append, leNum_toLEBytes, leNum_toLEBytes,
    leNum_toLEBytes, leNum_toLEBytes, toNat_W]
  simp only [List.length_append, BitVec.toLEBytes_length]
  norm_num

theorem flatMap_drop4 (ws : List chacha20.Word) (i : Nat) :
    (ws.flatMap BitVec.toLEBytes).drop (4 * i) = (ws.drop i).flatMap BitVec.toLEBytes := by
  induction i generalizing ws with
  | zero => simp
  | succ i ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      rw [List.flatMap_cons, show 4 * (i + 1) = 4 + 4 * i by ring, ← List.drop_drop,
        List.drop_left' (by simp [BitVec.toLEBytes_length]), ih]
      simp

theorem flatMap_take4 (ws : List chacha20.Word) (i : Nat) :
    (ws.flatMap BitVec.toLEBytes).take (4 * i) = (ws.take i).flatMap BitVec.toLEBytes := by
  induction i generalizing ws with
  | zero => simp
  | succ i ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      rw [List.flatMap_cons, show 4 * (i + 1) = 4 + 4 * i by ring, List.take_add,
        List.take_left' (by simp [BitVec.toLEBytes_length]),
        List.drop_left' (by simp [BitVec.toLEBytes_length]), ih]
      simp

theorem getElem!_lt' {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Four elements of a list from `n` on. -/
theorem take4_drop {α : Type} [Inhabited α] (y : List α) (n : Nat) (h : n + 4 ≤ y.length) :
    (y.drop n).take 4 = [y[n]!, y[n + 1]!, y[n + 2]!, y[n + 3]!] := by
  have h0 : n < y.length := by omega
  have h1 : n + 1 < y.length := by omega
  have h2 : n + 2 < y.length := by omega
  have h3 : n + 3 < y.length := by omega
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp only [List.length_cons, List.length_nil] at hi2
  simp only [List.getElem_take, List.getElem_drop]
  interval_cases i <;>
    simp only [getElem!_lt' y _ h0, getElem!_lt' y _ h1, getElem!_lt' y _ h2, getElem!_lt' y _ h3] <;> rfl

/-- One element of a list at `n`. -/
theorem take1_drop {α : Type} [Inhabited α] (y : List α) (n : Nat) (h : n < y.length) :
    (y.drop n).take 1 = [y[n]!] := by
  rw [List.drop_eq_getElem_cons h, getElem!_lt' y _ h]
  rfl

/-- Row `k` of a block's words, as bytes: its 16 bytes from `16 k` on. -/
theorem row_toLEBytes (y : List chacha20.Word) (hy : y.length = 16) (k : Nat) (hk : k < 4) :
    (row y k).toLEBytes = ((y.flatMap BitVec.toLEBytes).drop (16 * k)).take 16 := by
  rw [show 16 * k = 4 * (4 * k) by ring, flatMap_drop4, show (16 : Nat) = 4 * 4 from rfl, flatMap_take4,
    take4_drop y (4 * k) (by omega), row, toLEBytes_W]
  simp

/-! ## The key stream -/

/-- The key stream of `n` blocks from the state `x`: block `j` is the block
function of `x` with `j + 1` added to its counter. -/
def ksOf (x : List chacha20.Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun j => (keyBlock (bump x (j + 1))).flatMap BitVec.toLEBytes

theorem keyBlock_length (x : List chacha20.Word) (hx : x.length = 16) : (keyBlock x).length = 16 := by
  simp only [keyBlock, List.length_zipWith, iterate_length, hx, min_self]

theorem block_length' (x : List chacha20.Word) (hx : x.length = 16) (j : Nat) :
    ((keyBlock (bump x j)).flatMap BitVec.toLEBytes).length = 64 := by
  rw [length_flatMap_toLEBytes, keyBlock_length _ (by rw [bump_length, hx])]

theorem length_ksOf (x : List chacha20.Word) (hx : x.length = 16) (n : Nat) : (ksOf x n).length = 64 * n := by
  simp only [ksOf, List.length_flatMap, block_length' x hx, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]
  ring

/-- 16 bytes of the key stream from row `k` of block `i`. -/
theorem ksOf_chunk (x : List chacha20.Word) (hx : x.length = 16) (n i k : Nat) (hi : i < n) (hk : k < 4) :
    ((ksOf x n).drop (64 * i + 16 * k)).take 16 = (row (keyBlock (bump x (i + 1))) k).toLEBytes := by
  have hs : ksOf x n = ksOf x i ++ ((keyBlock (bump x (i + 1))).flatMap BitVec.toLEBytes ++
      (List.range' (i + 1) (n - (i + 1))).flatMap fun j => (keyBlock (bump x (j + 1))).flatMap BitVec.toLEBytes) := by
    simp only [ksOf]
    rw [show n = i + 1 + (n - (i + 1)) by omega, List.range_add, List.flatMap_append, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    simp [List.range'_eq_map_range, List.flatMap_map, Nat.add_comm]
  rw [hs, ← List.drop_drop, List.drop_left' (length_ksOf x hx i), List.drop_append_of_le_length
    (by rw [block_length' x hx]; omega), List.take_append_of_le_length (by simp [block_length' x hx]; omega),
    row_toLEBytes _ (keyBlock_length _ (by rw [bump_length, hx])) k hk]

/-- Vector register `n`, below 32. -/
def vr (n : Nat) : VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31][n]!

/-- `s` holds block `i`'s rows, `y`, in `v<i>`, `v<5 + i>`, `v<10 + i>`, and `v<15 + i>`. -/
def RowsAt (s : S) (i : Nat) (y : List chacha20.Word) : Prop :=
  Rows s (vr i) (vr (5 + i)) (vr (10 + i)) (vr (15 + i)) y

/-- Blocks `b` to `b + nb - 1` of the key stream in rows, at most five of
them, are `KS` of it from block `b` on, up to `len` bytes. -/
theorem KS_rows (x : List chacha20.Word) (hx : x.length = 16) (s : S) (N b nb len : Nat) (hN : b + nb ≤ N)
    (hnb : nb ≤ 5) (hlen : len ≤ 64 * (b + nb))
    (hr : ∀ i < nb, RowsAt s i (keyBlock (bump x (b + i + 1)))) :
    KS (ksOf x N) s.vg (64 * b) len := by
  intro q hq
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 4 ∧ q = 4 * i + k := ⟨q / 4, q % 4, by omega, by omega⟩
  have hi : i < nb := by omega
  rw [show 64 * b + 16 * (4 * i + k) = 64 * (b + i) + 16 * k by ring, ksOf_chunk x hx N _ k (by omega) hk]
  obtain ⟨h0, h1, h2, h3⟩ := hr i hi
  congr 1
  have hi5 : i < 5 := by omega
  interval_cases i <;> interval_cases k <;> simp_all [vr, ksRegs]

/-! ## RFC 8439's state -/

/-- RFC 8439's ChaCha20 constant. -/
def sigma : List chacha20.Word := [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]

/-- RFC 8439's state of a key, a counter, and a nonce. -/
def stateOf (key : List (BitVec 8)) (ctr : chacha20.Word) (nonce : List (BitVec 8)) : List chacha20.Word :=
  sigma ++ chacha20.words key ++ [ctr] ++ chacha20.words nonce

theorem length_words' (b : List (BitVec 8)) : (chacha20.words b).length = b.length / 4 := by
  simp [chacha20.words]

theorem stateOf_length (key nonce : List (BitVec 8)) (ctr : chacha20.Word) (hk : key.length = 32)
    (hn : nonce.length = 12) : (stateOf key ctr nonce).length = 16 := by
  simp [stateOf, sigma, length_words', hk, hn]

theorem stateOf_12 (key nonce : List (BitVec 8)) (ctr : chacha20.Word) (hk : key.length = 32) :
    (stateOf key ctr nonce)[12]! = ctr := by
  have : (chacha20.words key).length = 8 := by rw [length_words', hk]
  simp [stateOf, sigma, List.getElem!_eq_getElem?_getD, List.getElem?_append_right, this]

theorem bump_stateOf (key nonce : List (BitVec 8)) (ctr : chacha20.Word) (hk : key.length = 32) (j : Nat) :
    bump (stateOf key ctr nonce) j = stateOf key (ctr + BitVec.ofNat 32 j) nonce := by
  have : (chacha20.words key).length = 8 := by rw [length_words', hk]
  simp only [bump, stateOf_12 key nonce ctr hk]
  simp [stateOf, sigma, List.set_append, this]

theorem block_stateOf (key nonce : List (BitVec 8)) (ctr : chacha20.Word) :
    (keyBlock (stateOf key ctr nonce)).flatMap BitVec.toLEBytes = chacha20.block key ctr nonce := by
  rw [block_eq]; rfl

/-- RFC 8439's encryption, as a message XOR a key stream long enough for it. -/
theorem encrypt_eq_zipWith (key nonce msg : List (BitVec 8)) (c : chacha20.Word) (hk : key.length = 32)
    (hn : nonce.length = 12) (n : Nat) (hm : msg.length ≤ 64 * n) :
    chacha20.encrypt key c nonce msg = List.zipWith (· ^^^ ·) msg
      ((List.range n).flatMap fun j => chacha20.block key (c + BitVec.ofNat 32 j) nonce) := by
  have hg : ∀ j, (chacha20.block key (c + BitVec.ofNat 32 j) nonce).length = 64 :=
    fun j => s2n.length_block _ _ _ hk hn
  rw [s2n.zipWith_flatMap _ _ hg, chacha20.encrypt]
  set M := (msg.length + 63) / 64
  have hr : List.range n = List.range (M + (n - M)) := by rw [Nat.add_sub_cancel' (by omega : M ≤ n)]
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

theorem ctr_succ (c : chacha20.Word) (j : Nat) : c + BitVec.ofNat 32 (j + 1) = c + 1 + BitVec.ofNat 32 j := by
  bv_omega

/-- The message XOR the key stream of the state is RFC 8439's encryption from the next counter on. -/
theorem ksOf_encrypt (key nonce msg : List (BitVec 8)) (ctr : chacha20.Word) (hk : key.length = 32)
    (hn : nonce.length = 12) (n : Nat) (hm : msg.length ≤ 64 * n) :
    List.zipWith (· ^^^ ·) msg (ksOf (stateOf key ctr nonce) n) = chacha20.encrypt key (ctr + 1) nonce msg := by
  rw [encrypt_eq_zipWith key nonce msg _ hk hn n hm, ksOf]
  simp only [bump_stateOf key nonce ctr hk, block_stateOf, ctr_succ]

/-! ## Poly1305's key -/

/-- Poly1305's clamp of `r`, as `consts`' words 12 to 15 hold it, as a number. -/
theorem clampW_toNat : clampW.toNat = 0x0ffffffc0ffffffc0ffffffc0fffffff := by decide

theorem otk_take (y : List chacha20.Word) (hy : y.length = 16) :
    ((y.flatMap BitVec.toLEBytes).take 32).take 16 = (row y 0).toLEBytes := by
  rw [List.take_take, row_toLEBytes y hy 0 (by omega)]; simp

theorem otk_drop (y : List chacha20.Word) (hy : y.length = 16) :
    ((y.flatMap BitVec.toLEBytes).take 32).drop 16 = (row y 1).toLEBytes := by
  rw [row_toLEBytes y hy 1 (by omega), List.drop_take]

theorem lo_lt (v : BitVec 128) : ((v &&& clampW).extractLsb' 0 64).toNat < 2 ^ 60 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_and, clampW_toNat, Nat.shiftRight_zero, Nat.and_mod_two_pow]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem hi_lt (v : BitVec 128) : ((v &&& clampW).extractLsb' 64 64).toNat < 2 ^ 60 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_and, clampW_toNat, Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (Nat.div_le_div_right Nat.and_le_right) (by norm_num))

/-- `r`, as `final128_ok` and `finalInit_ok` leave it in `x16` and `x17`: RFC 8439's clamp of the one-time key's first half. -/
theorem otk_r (y : List chacha20.Word) (hy : y.length = 16) :
    ((row y 0 &&& clampW).extractLsb' 0 64).toNat + 2 ^ 64 * ((row y 0 &&& clampW).extractLsb' 64 64).toNat =
      clamp (leNum (((y.flatMap BitVec.toLEBytes).take 32).take 16)) := by
  rw [halves_toNat, otk_take y hy, leNum_toLEBytes, BitVec.toNat_and, clampW_toNat, clamp]

/-- `s`, as they leave it in `v27`: the one-time key's second half. -/
theorem otk_s (y : List chacha20.Word) (hy : y.length = 16) :
    (row y 1).toNat = leNum (((y.flatMap BitVec.toLEBytes).take 32).drop 16) := by
  rw [otk_drop y hy, leNum_toLEBytes]

end rind.aarch64.chacha20poly1305asm
