module
public import Rind.Aarch64.AesGcmShortSteps
@[expose] public section

/-! # The state between the steps of rind's one-pass AES-GCM

`Pre` is what the routine needs of its caller, `Inv` what holds between any
two of its steps: how many counter blocks and message bytes are done, and
which blocks are hashed. -/

open VG VG.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n rind.aarch64.aesBlock
open Rind.AArch64.AesGcmShort hiding swap eor reduce loadBytes storeBytes

namespace rind.aarch64.gcmShort

/-! ## Memory -/

theorem xorInto_append (m : Mem) (p : Addr) {f g h : Nat → BitVec 8} {a b : Nat} (hf : ∀ i < a, f i = h i)
    (hg : ∀ i < b, g i = h (a + i)) (hab : a + b ≤ 2 ^ 64) :
    xorInto (xorInto m p f a) (p + BitVec.ofNat 64 a) g b = xorInto m p h (a + b) := by
  funext x
  simp only [xorInto]
  by_cases h₁ : (x - p).toNat < a
  · rw [ite_eq_right (by bv_omega), ite_eq_left h₁, ite_eq_left (by omega), hf _ h₁]
  · by_cases h₂ : (x - p).toNat < a + b
    · have e : (x - (p + BitVec.ofNat 64 a)).toNat = (x - p).toNat - a := by bv_omega
      rw [ite_eq_left (by omega), ite_eq_right h₁, ite_eq_left h₂, e, hg ((x - p).toNat - a) (by omega)]
      congr 2; omega
    · rw [ite_eq_right (by bv_omega), ite_eq_right h₁, ite_eq_right h₂]

theorem xorInto_congr (m : Mem) (p : Addr) {f g : Nat → BitVec 8} {a : Nat} (h : ∀ i < a, f i = g i) :
    xorInto m p f a = xorInto m p g a := by
  funext x; simp only [xorInto]; split
  · rw [h _ (by assumption)]
  · rfl

theorem xorInto_zero (m : Mem) (p : Addr) (f : Nat → BitVec 8) : xorInto m p f 0 = m := by
  funext x; simp [xorInto]

/-- Bytes the XOR has not reached. -/
theorem read_xorInto_after (m : Mem) (p : Addr) (f : Nat → BitVec 8) {a k n : Nat} (h : a ≤ k) (hk : k + n ≤ 2 ^ 64) :
    (xorInto m p f a).read (p + BitVec.ofNat 64 k) n = m.read (p + BitVec.ofNat 64 k) n :=
  Mem.read_congr fun i hi => by
    rw [xorInto, ite_eq_right]
    rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]; omega

/-- Bytes it is done with. -/
theorem read_xorInto_before (m : Mem) (p : Addr) (f : Nat → BitVec 8) {a b k n : Nat} (h : k + n ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 ^ 64) :
    (xorInto m p f a).read (p + BitVec.ofNat 64 k) n = (xorInto m p f b).read (p + BitVec.ofNat 64 k) n :=
  Mem.read_congr fun i hi => by
    have e : (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i - p).toNat = k + i := by
      rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]
    simp only [xorInto, e, show k + i < a by omega, show k + i < b by omega, ↓reduceIte]

theorem read_xorInto_apart (m : Mem) (p q : Addr) (f : Nat → BitVec 8) {a n : Nat}
    (h : ∀ i < n, a ≤ (q + BitVec.ofNat 64 i - p).toNat) : (xorInto m p f a).read q n = m.read q n :=
  Mem.read_congr fun i hi => by rw [xorInto, ite_eq_right]; have := h i hi; omega

/-! ## The blocks hashed -/

/-- Block `i` of the `len` bytes at `p`, zero-padded, as GHASH takes it. -/
def block (m : Mem) (p : Addr) (len i : Nat) : BitVec 128 :=
  reverseBytesQuad32 ((m.read (p + BitVec.ofNat 64 (16 * i)) (min 16 (len - 16 * i))).setWidth 128)

theorem block_whole (m : Mem) (p : Addr) {len i : Nat} (h : 16 * i + 16 ≤ len) :
    block m p len i = reverseBytesQuad32 (m.read (p + BitVec.ofNat 64 (16 * i)) 16) := by
  rw [block, show min 16 (len - 16 * i) = 16 by omega]; exact congrArg _ (BitVec.setWidth_eq _)

theorem block_partial (m : Mem) (p : Addr) {len : Nat} :
    block m p len (len / 16) =
      reverseBytesQuad32 ((m.read (p + BitVec.ofNat 64 (16 * (len / 16))) (len % 16)).setWidth 128) := by
  rw [block, show min 16 (len - 16 * (len / 16)) = len % 16 by omega]

/-- The first `k` blocks. -/
def blocks (m : Mem) (p : Addr) (len k : Nat) : List (BitVec 128) := (List.range k).map (block m p len)

theorem blocks_succ (m : Mem) (p : Addr) (len k : Nat) :
    blocks m p len (k + 1) = blocks m p len k ++ [block m p len k] := by
  simp [blocks, List.range_succ]

/-- How many blocks `len` bytes take. -/
def count (len : Nat) : Nat := (len + 15) / 16

/-! ## The contract -/

/-- The first counter block, in x0 and x1. -/
def first (s : S) : BitVec 128 := s.vg.gpr .x1 ++ s.vg.gpr .x0

/-- Its last four bytes, big-endian. -/
def start (s : S) : BitVec 32 := rev32 ((s.vg.gpr .x1 >>> 32).setWidth 32)

/-- Byte `i` of the keystream. -/
def stream (n : Nat) (rk : List (BitVec 128)) (s : S) (i : Nat) : BitVec 8 :=
  byteOf (result false n (counterBlock (first s) (start s + BitVec.ofNat 32 (i / 16 + 1))) rk) (i % 16)

/-- x2 holds the `n + 1` round keys, x3 the hash key's `htable8`, x4 the
`alen` bytes of AAD, and x6 the `len` bytes of message, apart from the last
round key and the table. -/
structure Pre (n : Nat) (rk : List (BitVec 128)) (H : BitVec 128) (alen len : Nat) (s : S) : Prop where
  rounds : n = 10 ∨ n = 12 ∨ n = 14
  length : rk.length = n + 1
  keys : ∀ i ≤ n, s.vg.load (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!
  table : Table s H
  aad : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x4) alen
  data : InRegions s.vg.wr (s.vg.gpr .x6) len
  x5 : s.vg.gpr .x5 = BitVec.ofNat 64 alen
  x7 : s.vg.gpr .x7 = BitVec.ofNat 64 len
  alen_lt : alen < 2 ^ 63
  len_lt : len < 2 ^ 63
  key_apart : ∀ i < 16, len ≤ (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 i - s.vg.gpr .x6).toNat
  table_apart : ∀ i < 192, len ≤ (s.vg.gpr .x3 + BitVec.ofNat 64 i - s.vg.gpr .x6).toNat

/-- The message after `m` of its bytes. -/
def after (n : Nat) (rk : List (BitVec 128)) (s : S) (m : Nat) : Mem :=
  xorInto s.vg.mem (s.vg.gpr .x6) (stream n rk s) m

/-- The memory that holds the ciphertext. -/
def cipher (dec : Bool) (n : Nat) (rk : List (BitVec 128)) (s : S) (len : Nat) : Mem :=
  if dec then s.vg.mem else after n rk s len

/-- The lengths in bits, the last block. -/
def lengths (alen len : Nat) : BitVec 128 := BitVec.ofNat 64 (8 * alen) ++ BitVec.ofNat 64 (8 * len)

/-- Everything hashed, and what remains is the last block. -/
def hashed (dec : Bool) (n : Nat) (rk : List (BitVec 128)) (alen len : Nat) (s : S) : List (BitVec 128) :=
  blocks s.vg.mem (s.vg.gpr .x4) alen (count alen) ++
    blocks (cipher dec n rk s len) (s.vg.gpr .x6) len (count len)

/-- The routine writes no other registers. AAPCS64 preserves none of them. -/
def vectors : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
   .v26, .v27, .v28, .v29, .v30, .v31]
def gprs : List Reg := [.x0, .x1, .x4, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- The message is encrypted or decrypted in place, and x0 and x1 return the
tag: GHASH of the AAD's blocks, the ciphertext's, and the lengths, plus the
first counter block's keystream. -/
structure Post (dec : Bool) (n : Nat) (rk : List (BitVec 128)) (H : BitVec 128) (alen len : Nat) (s t : S) :
    Prop where
  mem : t.vg.mem = after n rk s len
  tag : t.vg.gpr .x1 ++ t.vg.gpr .x0 =
    reverseBytesQuad32 (nistGhash H 0 (hashed dec n rk alen len s ++ [lengths alen len])) ^^^
      result false n (first s) rk
  frame : Frame s t vectors gprs

/-! ## The invariant -/

/-- `c` counter blocks and `m` bytes of the message are done, and the blocks
`l` of the `N` in all are hashed. -/
structure Inv (n : Nat) (rk : List (BitVec 128)) (H : BitVec 128) (N : Nat) (s : S) (c m : Nat)
    (l : List (BitVec 128)) (u : S) : Prop where
  keys : RoundKeys n rk u
  first : u.vg.v .v4 = first s
  counter : (u.vg.gpr .x8).setWidth 32 = start s + BitVec.ofNat 32 c
  hash : Hash H ((Agg.init N).addAll H l) u
  mem : u.vg.mem = after n rk s m
  frame : Frame s u vectors gprs

/-- The registers free between steps. -/
def freeVectors : List VReg := [.v0, .v1, .v2, .v3, .v28, .v31]
def freeGprs : List Reg := [.x0, .x1, .x4, .x6, .x9, .x13, .x14, .x15, .x16, .x17]

variable {n : Nat} {rk : List (BitVec 128)} {H : BitVec 128} {alen len N c m : Nat} {s u w : S}
  {l : List (BitVec 128)}

theorem Pre.le (p : Pre n rk H alen len s) : n ≤ 14 ∧ 0 < n ∧ n ≤ rk.length := by
  have := p.length; rcases p.rounds with rfl | rfl | rfl <;> omega

theorem Pre.lastKey (p : Pre n rk H alen len s) (f : Frame s u vectors gprs) (hm : m ≤ len)
    (e : u.vg.mem = after n rk s m) : LastKey n rk u := by
  unfold LastKey
  rw [f.gpr _ (by decide), load_congr f.rd f.wr, p.keys n le_rfl]
  rw [e]; exact read_xorInto_apart _ _ _ _ fun i hi => by have := p.key_apart i hi; omega

theorem Pre.tableOf (p : Pre n rk H alen len s) (f : Frame s u vectors gprs) (hm : m ≤ len)
    (e : u.vg.mem = after n rk s m) : Table u H := fun i hi => by
  rw [f.gpr _ (by decide), f.rd, f.wr, e]
  refine ⟨(p.table i hi).1, (read_xorInto_apart _ _ _ _ fun j hj => ?_).trans (p.table i hi).2⟩
  rw [add_ofNat]; have := p.table_apart (16 * i + j) (by omega); omega

theorem Inv.keep (h : Inv n rk H N s c m l u) (hn : n ≤ 14) {vs gs} (k : Keeps u w vs gs)
    (dv : ∀ r ∈ vs, r ∈ freeVectors) (dg : ∀ r ∈ gs, r ∈ freeGprs) : Inv n rk H N s c m l w := by
  have nv (r) (h : r ∉ freeVectors) : r ∉ vs := fun e => h (dv r e)
  have ng (r) (h : r ∉ freeGprs) : r ∉ gs := fun e => h (dg r e)
  exact ⟨h.keys.keep hn k.frame fun r hr => (by decide : ∀ r ∈ freeVectors, r ∉ keyRegs) r (dv r hr),
    by rw [k.frame.v _ (nv _ (by decide)), h.first], by rw [k.frame.gpr _ (ng _ (by decide)), h.counter],
    ⟨h.hash.sums.keep k.frame fun r hr => nv r ((by decide : ∀ r ∈ [VReg.v5, .v6, .v7], r ∉ freeVectors) r hr),
      h.hash.powers.keep k.frame fun r hr =>
        ng r ((by decide : ∀ r ∈ [Reg.x3, .x10, .x11, .x12], r ∉ freeGprs) r hr),
      h.hash.table.keep k (ng _ (by decide)), h.hash.small⟩,
    by rw [k.2, h.mem],
    h.frame.trans (k.frame.mono (fun r hr => (by decide : ∀ r ∈ freeVectors, r ∈ vectors) r (dv r hr))
      fun r hr => (by decide : ∀ r ∈ freeGprs, r ∈ gprs) r (dg r hr))⟩

/-- The message moves on; only free registers change. -/
theorem Inv.write (p : Pre n rk H alen len s) (h : Inv n rk H N s c m l u) {m' : Nat} (hm : m' ≤ len) {vs gs}
    (k : Frame u w vs gs) (dv : ∀ r ∈ vs, r ∈ freeVectors) (dg : ∀ r ∈ gs, r ∈ freeGprs)
    (e : w.vg.mem = after n rk s m') : Inv n rk H N s c m' l w := by
  have nv (r) (h : r ∉ freeVectors) : r ∉ vs := fun e => h (dv r e)
  have ng (r) (h : r ∉ freeGprs) : r ∉ gs := fun e => h (dg r e)
  have f := h.frame.trans (k.mono (fun r hr => (by decide : ∀ r ∈ freeVectors, r ∈ vectors) r (dv r hr))
      fun r hr => (by decide : ∀ r ∈ freeGprs, r ∈ gprs) r (dg r hr))
  exact ⟨h.keys.keep p.le.1 k fun r hr => (by decide : ∀ r ∈ freeVectors, r ∉ keyRegs) r (dv r hr),
    by rw [k.v _ (nv _ (by decide)), h.first], by rw [k.gpr _ (ng _ (by decide)), h.counter],
    ⟨h.hash.sums.keep k fun r hr => nv r ((by decide : ∀ r ∈ [VReg.v5, .v6, .v7], r ∉ freeVectors) r hr),
      h.hash.powers.keep k fun r hr =>
        ng r ((by decide : ∀ r ∈ [Reg.x3, .x10, .x11, .x12], r ∉ freeGprs) r hr),
      p.tableOf f hm e, h.hash.small⟩, e, f⟩

/-- `gcm_hash x` hashes the block in `x`. -/
theorem Inv.hash_step (h : Inv n rk H N s c m l u) (hn : n ≤ 14) {x : VReg} (hx : x ∈ [VReg.v0, .v1, .v2, .v28]) :
    ∃ w, (∀ rest t, Runs rest w t → Run (Rind.AArch64.AesGcmShort.hash x rest) u t) ∧
      Inv n rk H N s c m (l ++ [reverseBytesQuad32 (u.vg.v x)]) w ∧ Keeps u w (x :: hashRegs) powerGprs := by
  obtain ⟨w, r, h', k⟩ := hash_ok u h.hash
    ((by decide : ∀ x ∈ [VReg.v0, .v1, .v2, .v28], x ∉ hashRegs) x hx)
  have d : ∀ r ∈ x :: hashRegs, r ∉ .v4 :: keyRegs ∧ r ∈ vectors := by
    rw [List.forall_mem_cons]
    exact ⟨(by decide : ∀ x ∈ [VReg.v0, .v1, .v2, .v28], x ∉ VReg.v4 :: keyRegs ∧ x ∈ vectors) x hx, by decide⟩
  refine ⟨w, r, ⟨h.keys.keep hn k.frame fun r hr e => (d r hr).1 (List.mem_cons_of_mem _ e),
    by rw [k.frame.v _ fun e => (d _ e).1 (by simp), h.first], by rw [k.frame.gpr _ (by decide), h.counter],
    ?_, by rw [k.2, h.mem], h.frame.trans (k.frame.mono (fun r hr => (d r hr).2) (by decide))⟩, k⟩
  rw [Agg.addAll_append]; exact h'

/-- `gcm_counter r`. -/
theorem Inv.counter_step (h : Inv n rk H N s c m l u) (hn : n ≤ 14) {r : VReg} (hr : r ∈ freeVectors) :
    ∃ w, Runs (Rind.AArch64.AesGcmShort.counter r) u w ∧ Inv n rk H N s (c + 1) m l w ∧
      w.vg.v r = counterBlock (gcmShort.first s) (start s + BitVec.ofNat 32 (c + 1)) ∧
      Keeps u w [r] [.x8, .x9] := by
  obtain ⟨w, run, v, x8, k⟩ := counter_ok u r
  have e : (u.vg.gpr .x8).setWidth 32 + 1#32 = start s + BitVec.ofNat 32 (c + 1) := by
    rw [h.counter, BitVec.ofNat_add, BitVec.add_assoc]
  have d := (by decide : ∀ r ∈ freeVectors, r ∉ VReg.v4 :: .v5 :: .v6 :: .v7 :: keyRegs ∧ r ∈ vectors) r hr
  have ne (x) (hx : x ∈ VReg.v4 :: .v5 :: .v6 :: .v7 :: keyRegs) : x ∉ [r] := fun e =>
    d.1 (List.mem_singleton.1 e ▸ hx)
  refine ⟨w, run, ⟨h.keys.keep hn k.frame (by simpa using fun e => d.1 (by simp [e])),
    by rw [k.frame.v _ (ne _ (by simp)), h.first], by rw [x8, e],
    ⟨h.hash.sums.keep k.frame fun x hx => ne x (by simp at hx ⊢; tauto), h.hash.powers.keep k.frame (by decide),
      h.hash.table.keep k (by decide), h.hash.small⟩, by rw [k.2, h.mem],
    h.frame.trans (k.frame.mono (by simpa using d.2) (by decide))⟩, by rw [v, h.first, e], k⟩

/-- Block `i` of the keystream. -/
def keystream (n : Nat) (rk : List (BitVec 128)) (s : S) (i : Nat) : BitVec 128 :=
  result false n (counterBlock (gcmShort.first s) (start s + BitVec.ofNat 32 (i + 1))) rk

theorem stream_block (i j : Nat) (hj : j < 16) : stream n rk s (16 * i + j) = byteOf (keystream n rk s i) j := by
  rw [stream, keystream, show (16 * i + j) / 16 = i by omega, show (16 * i + j) % 16 = j by omega]

/-- `gcm_crypt r` writes block `i`. -/
theorem Inv.crypt_step (p : Pre n rk H alen len s) {i : Nat} (h : Inv n rk H N s c (16 * i) l u) {r : VReg}
    (hr : r ∈ [VReg.v0, .v1, .v2, .v28]) (v : u.vg.v r = keystream n rk s i)
    (x6 : u.vg.gpr .x6 = s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) (hi : 16 * i + 16 ≤ len) :
    ∃ w, Runs (crypt r) u w ∧ Inv n rk H N s c (16 * (i + 1)) l w ∧
      reverseBytesQuad32 (w.vg.v r) = block (cipher false n rk s len) (s.vg.gpr .x6) len i ∧
      w.vg.gpr .x6 = s.vg.gpr .x6 + BitVec.ofNat 64 (16 * (i + 1)) ∧ Frame u w [r, .v31] [.x6] := by
  have hlt := p.len_lt
  obtain ⟨w, run, m, v', x6', f⟩ := crypt_ok u r
    ((by decide : ∀ r ∈ [VReg.v0, .v1, .v2, .v28], r ≠ .v31) r hr)
    (by rw [h.frame.wr, x6]; exact InRegions.sub p.data _ _ hi)
  have e : w.vg.mem = after n rk s (16 * (i + 1)) := by
    rw [m, h.mem, x6, v, after]
    exact xorInto_append _ _ (fun _ _ => rfl) (fun j hj => (stream_block i j hj).symm) (by omega)
  refine ⟨w, run, h.write p (by omega) f
    (by simpa [freeVectors] using (by decide : ∀ r ∈ [VReg.v0, .v1, .v2, .v28], r ∈ freeVectors) r hr) (by decide) e,
    ?_, by rw [x6', x6, add_ofNat, Nat.mul_add], f⟩
  rw [v', e, x6, block_whole _ _ hi]
  exact congrArg _ (read_xorInto_before (b := len) _ _ _ (by omega) (by omega) (by omega))

end rind.aarch64.gcmShort
