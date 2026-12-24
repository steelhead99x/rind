module
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Abi
public import Rind.Aarch64.AesGcmBytes
public import Rind.Aarch64.AesSail
public import Rind.Aarch64.CipherBytes
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# The AES instructions' routines through their Rust calls

The generic call rule gives each routine's proof its entry state and turns the
blocks that it stores into Rust's result. Every routine reads and writes
16-byte blocks, so `block` views both sides.
-/

open Aeneas Aeneas.Std Result VG VG.AArch64 rind.vale rind.simd rind.abi
open rind.aarch64.asm rind.aarch64.aapcs64 rind.aarch64.aesBlock

namespace rind.aarch64.aesFfi
open rind.aarch64.aes

abbrev Block := Std.Array U8 16#usize

/-- Block `i` of a value's bytes. -/
def block (bs : List (BitVec 8)) (i : Nat) : BitVec 128 := leBytesToQuad32 ((bs.drop (16 * i)).take 16)

/-! ## Rust values as blocks -/

theorem bytes_u8s {n : Usize} (b : Std.Array U8 n) : bytes b = bvs b.val :=
  (List.flatMap_congr fun x _ => by simp [bytes, BitVec.toLEBytes]).trans (List.map_eq_flatMap (f := U8.bv)).symm

theorem quad_take (l : List (BitVec 8)) : leBytesToQuad32 (l.take 16) = leBytesToQuad32 l :=
  eq_of_byte_eq fun i hi => by
    rw [byte_leBytesToQuad32 _ hi, byte_leBytesToQuad32 _ hi]
    simp [List.getElem!_eq_getElem?_getD, hi]

theorem piece {α : Type} [Inhabited α] {f : α → List (BitVec 8)} {k : Nat} (len : ∀ x, (f x).length = k) :
    ∀ (xs : List α) (i : Nat), i < xs.length → ((xs.flatMap f).drop (k * i)).take k = f xs[i]!
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp [← len x]
  | x :: xs, i + 1, h => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (len x),
      List.getElem!_cons_succ]
    exact piece len xs i (by simpa using h)

theorem block_flat (xs : List Block) {i : Nat} (hi : i < xs.length) :
    block (xs.flatMap bytes) i = loadBytes xs[i]!.val := by
  rw [block, piece (fun x => by simp) xs i hi, bytes_u8s]; rfl

theorem block_one (b : Block) : block (bytes b) 0 = loadBytes b.val := by
  simpa using block_flat [b] (i := 0) (by simp)

theorem block_chunk (xs : List (Std.Array U8 128#usize)) {q j : Nat} (hq : q < xs.length) (hj : j < 8) :
    block (xs.flatMap bytes) (8 * q + j) = block (bvs xs[q]!.val) j := by
  rw [← bytes_u8s, ← piece (f := bytes) (k := 128) (fun x => by simp) xs q hq, block, block, List.drop_take, List.take_take,
    List.drop_drop, show min 16 (128 - 16 * j) = 16 by omega, show 128 * q + 16 * j = 16 * (8 * q + j) by omega]

/-- The round keys that an array of blocks holds. -/
def keyList {N : Usize} (keys : Keys N) : List (BitVec 128) := keys.val.map fun k => loadBytes k.val

theorem block_keys {N : Usize} (keys : Keys N) {i : Nat} (hi : i < N.val) :
    block (bytes keys) i = (keyList keys)[i]! := by
  have hi : i < keys.val.length := by rw [keys.property]; exact hi
  rw [show bytes keys = keys.val.flatMap bytes from rfl, block_flat _ hi, keyList, getElem!_pos _ i hi,
    getElem!_pos _ i (by simpa using hi), List.getElem_map]

theorem keys_eq {N : Usize} {keys : Keys N} {rk : List (BitVec 128)} (len : rk.length = N.val)
    (h : ∀ i < N.val, block (bytes keys) i = rk[i]!) : keys.val = rk.map bytesOf := by
  have same : keyList keys = rk := by
    apply List.ext_getElem (by simp [keyList, len])
    intro i h1 h2
    rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, ← block_keys keys (by omega), h i (by omega)]
  rw [← same, keyList, List.map_map]
  simp [Function.comp_def]

/-! ## Blocks in memory -/

private theorem offset_le (p : Addr) (i : Nat) : (p + BitVec.ofNat 64 i - p).toNat ≤ i := by
  rw [show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  exact Nat.mod_le ..

theorem held_byte {m : Mem} {p : Addr} {len i : Nat} {bs : List (BitVec 8)} (h : memoryBytes m p len = bs)
    (hi : i < len) : m (p + BitVec.ofNat 64 i) = bs[i]! := by
  subst h
  rw [getElem!_pos _ i (by simpa [memoryBytes] using hi)]
  simp [memoryBytes]

theorem read_block {m : Mem} {p : Addr} {len i : Nat} {bs : List (BitVec 8)} (h : memoryBytes m p len = bs)
    (hi : 16 * i + 16 ≤ len) : m.read (p + BitVec.ofNat 64 (16 * i)) 16 = block bs i := by
  refine Mem.read_eq_of_bytes fun k hk => ?_
  rw [show (block bs i).extractLsb' (8 * k) 8 = byte (block bs i) k from rfl, block, byte_leBytesToQuad32 _ hk,
    BitVec.add_assoc, ← BitVec.ofNat_add, held_byte h (by omega)]
  simp [List.getElem!_eq_getElem?_getD, hk]

theorem writeKeys_eq (m : Mem) (p : Addr) (rk : List (BitVec 128)) :
    ∀ n, writeKeys m p rk n = cbcStores m p (rk[·]!) n
  | 0 => rfl
  | n + 1 => by rw [writeKeys, cbcStores, writeKeys_eq m p rk n]

theorem xorBlocks_eq (m : Mem) (p : Addr) (ks : Nat → BitVec 128) :
    ∀ n, xorBlocks m p ks n = cbcStores m p (fun i => m.read (p + BitVec.ofNat 64 (16 * i)) 16 ^^^ ks i) n
  | 0 => rfl
  | n + 1 => by rw [xorBlocks, cbcStores, xorBlocks_eq m p ks n]

theorem stores_congr (m : Mem) (p : Addr) {f g : Nat → BitVec 128} :
    ∀ n, (∀ i < n, f i = g i) → cbcStores m p f n = cbcStores m p g n
  | 0, _ => rfl
  | n + 1, h => by rw [cbcStores, cbcStores, stores_congr m p n fun i hi => h i (by omega), h n (by omega)]

theorem stores_other (m : Mem) (p : Addr) (f : Nat → BitVec 128) {x : Addr} :
    ∀ n, 16 * n ≤ 2 ^ 64 → 16 * n ≤ (x - p).toNat → cbcStores m p f n x = m x
  | 0, _, _ => rfl
  | n + 1, fit, hx => by
    have := x.isLt
    rw [cbcStores, rind.asm.write_other _ _ _ _ _ (by bv_omega), stores_other m p f n (by omega) (by omega)]

theorem stores_read (m : Mem) (p : Addr) (f : Nat → BitVec 128) {i : Nat} :
    ∀ n, 16 * n ≤ 2 ^ 64 → i < n → (cbcStores m p f n).read (p + BitVec.ofNat 64 (16 * i)) 16 = f i
  | n + 1, fit, hi => by
    rw [cbcStores]
    by_cases eq : i = n
    · subst eq
      refine Mem.read_eq_of_bytes fun k hk => ?_
      simp only [Mem.write, Mem.sub_ofNat_toNat _ (show k < 2 ^ 64 by omega), hk, ↓reduceIte]
    · rw [Mem.read_write_sep (by intro z hz; bv_omega) (by decide)]
      exact stores_read m p f n (by omega) (by omega)

/-! ## The call rule for routines that store blocks -/

section
variable {α : Type} [Layout α] {d : CallDesc α} {s : S} {r dst : Reg} {n i k : Nat} {bs : List (BitVec 8)}

/-- The call's one buffer is the `n` blocks at `dst`. -/
structure Writes (d : CallDesc α) (dst : Reg) (n : Nat) : Prop where
  one : ∀ g, refMuts d.args g = [⟨g dst, 16 * n⟩]
  clobbers : d.clobbers = volatile
  vectors : d.vectors = volatileV

/-- Register `r` points to the bytes `bs`. -/
def Points (d : CallDesc α) (r : Reg) (bs : List (BitVec 8)) : Prop := (r, .ref bs) ∈ d.args ∨ (r, .refMut bs) ∈ d.args

theorem Points.held (p : Points d r bs) (h : Entry d s) : memoryBytes s.vg.mem (s.vg.gpr r) bs.length = bs ∧
    ⟨s.vg.gpr r, bs.length⟩ ∈ s.vg.rd ++ s.vg.wr := by
  rw [h.rd, h.wr, List.mem_append]
  rcases p with m | m
  · exact ⟨(h.args _ m).1, .inl (List.mem_filterMap.mpr ⟨_, m, rfl⟩)⟩
  · exact ⟨(h.args _ m).1, .inr (List.mem_filterMap.mpr ⟨_, m, rfl⟩)⟩

theorem Points.readable (p : Points d r bs) (h : Entry d s) (fit : i + k ≤ bs.length) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r + BitVec.ofNat 64 i) k :=
  ⟨_, (p.held h).2, (Nat.add_le_add_right (offset_le ..) k).trans fit⟩

theorem Points.load (p : Points d r bs) (h : Entry d s) (fit : 16 * i + 16 ≤ bs.length) :
    s.vg.load (s.vg.gpr r + BitVec.ofNat 64 (16 * i)) 16 = some (block bs i) := by
  rw [State.load, ite_eq_left (p.readable h fit), read_block (p.held h).1 fit]

theorem Writes.out (w : Writes d dst n) (h : Entry d s) (hi : i < n) :
    InRegions s.vg.wr (s.vg.gpr dst + BitVec.ofNat 64 (16 * i)) 16 := by
  rw [h.wr, w.one]
  exact ⟨_, List.mem_singleton_self _, (Nat.add_le_add_right (offset_le ..) 16).trans (by dsimp only; omega)⟩

theorem Writes.all (w : Writes d dst n) (h : Entry d s) : InRegions s.vg.wr (s.vg.gpr dst) (16 * n) := by
  rw [h.wr, w.one]
  exact ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩

theorem Writes.owned (w : Writes d dst n) (s : S) : ⟨s.vg.gpr dst, 16 * n⟩ ∈ d.owned s.vg.gpr s.vg.sp := by
  rw [Operands.owned, w.one]; exact .tail _ (.head _)

theorem Writes.apart (w : Writes d dst n) (h : Entry d s) (m : (r, .ref bs) ∈ d.args) (hk : k < bs.length) :
    16 * n ≤ (s.vg.gpr r + BitVec.ofNat 64 k - s.vg.gpr dst).toNat := by
  exact rind.asm.outside (h.shared ⟨s.vg.gpr r, bs.length⟩ (List.mem_filterMap.mpr ⟨_, m, rfl⟩) _ (w.owned s) _
    ((Nat.add_le_add_right (offset_le ..) 1).trans hk))

/-- A call returns the blocks that its code stores. -/
theorem Writes.returns (w : Writes d dst n) {rust : Result α} {code : Prog I} {loads : Loads code}
    (sound : abi.Sound (d.sail rust code loads)) (fit : 16 * n < 2 ^ 64) (f : Nat → BitVec 128) {Q : α → Prop}
    (run : ∀ s, Entry d s → ∃ t u, ArmPilot.Routine.SailRun code s t u ∧
      u.vg.mem = cbcStores s.vg.mem (s.vg.gpr dst) f n ∧ Keeps s u)
    (done : ∀ r, (bytes r).length = 16 * n → (∀ i < n, block (bytes r) i = f i) → Q r) : rust ⦃ Q ⦄ := by
  apply sound
  intro s h
  obtain ⟨t, u, run, mem, keeps⟩ := run s h
  refine ⟨t, u, run, .of keeps ?_ ?_ (by decide) fun x hx => ?_, fun r hr => ?_⟩
  · rw [w.clobbers]; decide
  · rw [w.vectors]; decide
  · rw [mem, stores_other _ _ _ _ fit.le (rind.asm.outside (hx _ (w.owned s)))]
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
  rw [w.one, contents, List.flatMap_singleton] at hr
  refine done r (by rw [hr]; simp [memoryBytes]) fun i hi => ?_
  rw [← read_block hr.symm (by dsimp only; omega), mem, stores_read _ _ _ _ fit.le hi]

end

/-! ## The routines

`rust` is the opaque Rust call that each generated description binds to its
code. `shape` reads the hypotheses about its registers off that description. -/

macro "shape" : tactic => `(tactic| first
  | simp; done
  | apply Or.inl; simp; done
  | apply Or.inr; simp; done
  | exact { one := fun g => by simp [refMuts] <;> first | rfl | omega, clobbers := rfl, vectors := rfl })

section
variable {N : Usize} {rust : Result Block} {b : Block} {keys : Keys N}

/-- x1 holds the schedule. -/
theorem keys_loaded {α : Type} [Layout α] {d : CallDesc α} {s : S} (p : Points d .x1 (bytes keys)) (h : Entry d s) :
    aesBlock.Keys s (keyList keys) := fun i hi => by
  have hi : i < N.val := by simpa [keyList] using hi
  rw [p.load h (by simp; omega), block_keys keys hi]

theorem block_spec (dec : Bool) {n : Nat} (hN : N.val = n + 1) (hn : n = 10 ∨ n = 12 ∨ n = 14) {d : CallDesc Block}
    {loads : Loads (Rind.AArch64.AesBlock.prog dec n)}
    (sound : abi.Sound (d.sail rust (Rind.AArch64.AesBlock.prog dec n) loads))
    (input : Points d .x0 (bytes b)) (sched : Points d .x1 (bytes keys))
    (w : Writes d (Rind.AArch64.AesBlock.dest dec) 1) :
    rust ⦃ r => loadBytes r.val = result dec n (loadBytes b.val) (keyList keys) ⦄ := by
  refine w.returns sound (by decide) (fun _ => result dec n (loadBytes b.val) (keyList keys)) (fun s h => ?_)
    fun r _ hr => by rw [← block_one, hr 0 (by decide)]
  obtain ⟨t, u, run, mem, keeps⟩ := (block_sail dec hn).1 (loadBytes b.val, keyList keys) s
    { length := by simp [keyList, hN]
      block := by simpa [block_one] using input.load h (i := 0) (by simp)
      keys := keys_loaded sched h
      out := by simpa using w.out h (i := 0) (by decide) }
  exact ⟨t, u, run, by simpa [cbcStores] using mem, keeps⟩
end

theorem invert_spec (alg : Algorithm) {N : Usize} (hN : N.val = nr alg + 1) {rust : Result (Keys N)} {keys : Keys N}
    {d : CallDesc (Keys N)} {loads : Loads (Rind.AArch64.AesBlock.invert (nr alg))}
    (sound : abi.Sound (d.sail rust (Rind.AArch64.AesBlock.invert (nr alg)) loads))
    (input : Points d .x0 (bytes keys)) (w : Writes d .x0 (nr alg + 1)) :
    rust ⦃ r => r.val = (eqInvRoundKeys alg (keyList keys)).reverse.map bytesOf ⦄ := by
  have small : nr alg < 15 := by cases alg <;> decide
  refine w.returns sound (by omega) ((eqInvRoundKeys alg (keyList keys)).reverse[·]!) (fun s h => ?_) fun r _ hr =>
    keys_eq (by simp [eqInvRoundKeys, keyList, hN]) fun i hi => hr i (by omega)
  obtain ⟨t, u, run, mem, keeps⟩ := (invert_sail alg).1 (keyList keys) s
    { keys := fun i hi => by rw [input.load h (by simp; omega), block_keys keys (by omega)]
      out := fun i hi => w.out h (by omega) }
  exact ⟨t, u, run, by rw [mem, writeKeys_eq], keeps⟩

private theorem two_words (a b : BitVec 32) {k : Nat} (hk : k < 8) :
    (a ++ b : BitVec (8 * 8)).extractLsb' (8 * k) 8 = if k < 4 then wbyte b k else wbyte a (k - 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append (x := a) (y := b)]
  by_cases h : k < 4
  · simp [wbyte, h, hj, show 8 * k + j < 32 by omega]
  · simp [wbyte, h, hj, show ¬ 8 * k + j < 32 by omega, show 8 * (k - 4) + j = 8 * k + j - 32 by omega]

private theorem key_tail (alg : Algorithm) {K : Usize} (hK : K.val = 4 * nk alg) {key : Std.Array U8 K} {α : Type}
    [Layout α] {d : CallDesc α} {s : S} (input : Points d .x0 (bytes key)) (h : Entry d s) :
    Tail (bvs key.val) s alg := by
  have len : (bvs key.val).length = 4 * nk alg := by simp [hK]
  rw [bytes_u8s] at input
  cases alg
  · trivial
  · rw [Tail, State.load, ite_eq_left (input.readable h (by rw [len]; decide))]
    refine congrArg some (Mem.read_eq_of_bytes fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, held_byte (input.held h).1 (by rw [len]; simp [nk]; omega)]
    have word (i b : Nat) (hi : i < 6) (hb : b < 4) := wbyte_seqNat8ToSeqNat32LE (bvs key.val) (i := i) (b := b)
      (by rw [len]; exact hi) hb
    rw [two_words _ _ hk]
    split
    · rw [word 4 k (by decide) (by omega)]
    · rw [word 5 (k - 4) (by decide) (by omega), show 4 * 5 + (k - 4) = 16 + k by omega]
  · have := input.load h (i := 1) (by rw [len]; decide)
    rwa [block, quad_take] at this

theorem expand_spec (alg : Algorithm) {N K : Usize} (hN : N.val = nr alg + 1) (hK : K.val = 4 * nk alg)
    {rust : Result (Keys N)} {key : Std.Array U8 K} {d : CallDesc (Keys N)} {loads : Loads (schedule alg)}
    (sound : abi.Sound (d.sail rust (schedule alg) loads))
    (input : Points d .x0 (bytes key)) (w : Writes d .x1 (nr alg + 1)) :
    rust ⦃ r => r.val = (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  have small : nr alg < 15 := by cases alg <;> decide
  refine w.returns sound (by omega) ((keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val)))[·]!) (fun s h => ?_)
    fun r _ hr => keys_eq (by simp [keyToRoundKeys_eq, hN]) fun i hi => hr i (by omega)
  obtain ⟨t, u, run, mem, keeps⟩ := (expand_sail alg).1 (bvs key.val) s
    { length := by simp [hK]
      head := by
        have := input.load h (i := 0) (by simp [hK]; cases alg <;> decide)
        rw [bytes_u8s, block, Nat.mul_zero, List.drop_zero, quad_take] at this
        simpa using this
      tail := key_tail alg hK input h
      out := fun i hi => w.out h (by omega) }
  exact ⟨t, u, run, by rw [mem, writeKeys_eq], keeps⟩

/-- The run that the CBC routines make: the IV, round keys and blocks. -/
def cbcRun {N : Usize} (n : Nat) (iv : Block) (keys : Keys N) (blocks : Slice Block) : Cbc :=
  ⟨n, keyList keys, loadBytes iv.val, fun i => loadBytes blocks.val[i]!.val⟩

theorem cbc_spec (dec : Bool) {n : Nat} {N : Usize} (hN : N.val = n + 1) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    {rust : Result (Slice Block)} {iv : Block} {keys : Keys N} {blocks : Slice Block} {d : CallDesc (Slice Block)}
    {loads : Loads (aesBlock.cbc dec n)} (sound : abi.Sound (d.sail rust (aesBlock.cbc dec n) loads))
    (fit : 16 * blocks.length < 2 ^ 63) (first : Points d .x0 (bytes iv)) (sched : (.x1, .ref (bytes keys)) ∈ d.args)
    (input : Points d .x2 (bytes blocks)) (count : (.x3, .imm (BitVec.ofNat 64 blocks.length)) ∈ d.args)
    (w : Writes d .x2 blocks.length) :
    rust ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = (cbcRun n iv keys blocks).output dec i ⦄ := by
  have size : blocks.val.length = blocks.length := rfl
  refine w.returns sound (by omega) ((cbcRun n iv keys blocks).output dec) (fun s h => ?_) fun r len hr => ?_
  · obtain ⟨t, u, run, mem, frame⟩ := (cbc_sail dec hn).1 (cbcRun n iv keys blocks, blocks.length) s ⟨rfl,
      { rounds := hn
        length := by simp [cbcRun, keyList, hN]
        keys := keys_loaded (.inl sched) h
        iv := by simpa [block_one, cbcRun] using first.load h (i := 0) (by simp)
        blocks := w.all h
        input := fun i hi => by
          rw [read_block (input.held h).1 (by simp; omega)]
          exact block_flat blocks.val hi
        x3 := by rw [h.args _ count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        fits := by omega
        apart := fun k hk => w.apart h sched (by simp; omega) }⟩
    exact ⟨t, u, run, mem, frame.mono (by decide) (by decide)⟩
  · have len : r.length = blocks.length := by simpa using len
    exact ⟨len, fun i hi => (block_flat r.val (hi.trans_eq len.symm)).symm.trans (hr i hi)⟩

theorem ctr8_spec {n : Nat} {N : Usize} (hN : N.val = n + 1) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    {rust : Result (Slice (Std.Array U8 128#usize))} {nonce : Std.Array U8 12#usize} {keys : Keys N}
    {chunks : Slice (Std.Array U8 128#usize)} {counter : U32} {d : CallDesc (Slice (Std.Array U8 128#usize))}
    {loads : Loads (Rind.AArch64.AesBlock.ctr8 n)}
    (sound : abi.Sound (d.sail rust (Rind.AArch64.AesBlock.ctr8 n) loads))
    (nonempty : 0 < chunks.length) (fit : 128 * chunks.length < 2 ^ 63)
    (first : Points d .x0 (bytes nonce)) (sched : (.x1, .ref (bytes keys)) ∈ d.args)
    (input : Points d .x2 (bytes chunks)) (count : (.x3, .imm (BitVec.ofNat 64 chunks.length)) ∈ d.args)
    (start : (.x4, .imm (counter.bv.setWidth 64)) ∈ d.args) (w : Writes d .x2 (8 * chunks.length)) :
    rust ⦃ r => r.length = chunks.length ∧ ∀ i < 8 * chunks.length, block (bytes r) i =
      block (bytes chunks) i ^^^ keystream n ((loadBytes nonce.val).setWidth 96) counter.bv (keyList keys) i ⦄ := by
  have size : chunks.val.length = chunks.length := rfl
  refine w.returns sound (by omega) (fun i => block (bytes chunks) i ^^^
    keystream n ((loadBytes nonce.val).setWidth 96) counter.bv (keyList keys) i) (fun s h => ?_) fun r len hr => ?_
  · obtain ⟨t, u, run, mem, frame⟩ := (ctr8_sail hn).1 (keyList keys, chunks.length) s
      { rounds := hn
        length := by simp [keyList, hN]
        keys := keys_loaded (.inl sched) h
        nonce := by simpa using first.readable h (i := 0) (k := 12) (by simp)
        chunks := by simpa [show 16 * (8 * chunks.length) = 128 * chunks.length by omega] using w.all h
        x3 := by rw [h.args _ count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        nonempty := nonempty
        fits := by omega
        apart := fun k hk => by have := w.apart h sched (k := k) (by simp; omega); omega }
    refine ⟨t, u, run, ?_, frame⟩
    rw [mem, xorBlocks_eq]
    refine stores_congr _ _ _ fun i hi => ?_
    have first' := (first.held h).1
    rw [bytes_u8s] at first'
    rw [read_block (input.held h).1 (by simp; omega), h.args _ start,
      show (counter.bv.setWidth 64).setWidth 32 = counter.bv by simp, show s.vg.mem.read (s.vg.gpr .x0) 12 =
        (loadBytes nonce.val).setWidth 96 from Mem.read_eq_of_bytes fun k hk => ?_]
    rw [held_byte first' (by simpa using hk), loadBytes, ← byte_leBytesToQuad32 _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [byte, hj, show 8 * k + j < 96 by omega]
  · exact ⟨show r.val.length = _ by simp at len; omega, hr⟩

end rind.aarch64.aesFfi
