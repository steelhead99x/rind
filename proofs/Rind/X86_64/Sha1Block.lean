module
public import Rind.MemoryBytes
public import Rind.X86_64.Sha1Round
public import VerifiedGarbage.Proof.Framework.Mem
import Rind.VgPbkdf2
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # One 64-byte block, from the message's first word to the feed-forward -/

namespace rind.x86_64.sha1

open VG VG.X86_64 Rind.X86_64.Sha1 rind.x86_64.asm rind.spec.holSha1
open rind.spec (words)

/-- The stack's sixteen words. -/
def slots (a : Addr) : Region := ⟨a, 64⟩

/-- The five state words at `a`. -/
def stateAt (a : Addr) : Region := ⟨a, 20⟩

def digest (m : Mem) (a : Addr) : List (BitVec 32) := (List.range 5).map fun i => m.readW (at4 a i) 32

theorem at4_in {a : Addr} {n i : Nat} (h : i < n) : (⟨a, 4 * n⟩ : Region).Contains (at4 a i) 4 := by
  simp only [Region.Contains, at4, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  exact Nat.add_le_add_right (Nat.mod_le _ _) 4 |>.trans (by omega)

theorem at4_apart {a : Addr} {i j : Nat} (hi : i < 16) (hj : j < 16) (h : i ≠ j) :
    4 ≤ (at4 a j - at4 a i).toNat ∧ 4 ≤ (at4 a i - at4 a j).toNat := by
  simp only [at4, Offset.add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem digest_keep {m m' : Mem} {a : Addr} {rs : List Region} (f : VG.Frame rs m m')
    (h : ∀ r ∈ rs, (stateAt a).Disjoint r) : digest m' a = digest m a :=
  List.map_congr_left fun _ hi => f.readW (at4_in (n := 5) (List.mem_range.mp hi)) h (by decide)

/-! ## The message -/

theorem memoryBytes_keep {m m' : Mem} {a : Addr} {n : Nat} {rs : List Region} (f : VG.Frame rs m m')
    (h : ∀ r ∈ rs, (⟨a, n⟩ : Region).Disjoint r) : memoryBytes m' a n = memoryBytes m a n := by
  refine List.map_congr_left fun i hi => f _ fun r hr hc => h r hr _ ?_ hc
  have := Nat.mod_le i (2 ^ 64)
  have := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem memoryBytes_add (m : Mem) (a : Addr) (n k : Nat) :
    memoryBytes m a (n + k) = memoryBytes m a n ++ memoryBytes m (a + BitVec.ofNat 64 n) k := by
  simp only [memoryBytes, List.range_add, List.map_append, List.map_map, Function.comp_def,
    BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The block's big-endian words, as the byte swaps read them. -/
theorem message_word (m : Mem) (a : Addr) {i : Nat} (hi : i < 16) :
    bswap32 (m.readW (at4 a i) 32) = msgSchedule (words (memoryBytes m a 64)) i := by
  have len : (memoryBytes m a 64).length = 64 := by simp [memoryBytes]
  have get : ∀ j < 64, (memoryBytes m a 64)[j]! = m (a + BitVec.ofNat 64 j) := fun j hj => by
    rw [getElem!_pos _ j (by omega)]; simp [memoryBytes]
  rw [msgSchedule_lt _ hi, words, getElem!_pos _ i (by simp [len]; omega), List.getElem_map, List.getElem_range,
    get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega)]
  have byte := fun {j} (hj : j < 4) => Mem.readW_byte m (at4 a i) hj
  simp only [at4, BitVec.add_assoc, ← BitVec.ofNat_add] at byte
  rw [byte (j := 1) (by decide), byte (j := 2) (by decide), byte (j := 3) (by decide),
    show 4 * i = 4 * i + 0 from rfl, byte (j := 0) (by decide)]
  exact (rind.spec.vg.be32_eq _ _ _ _).symm

/-! ## The rounds -/

/-- The machine before round `i` of the block `M`, begun from the state `H` in `s`. -/
structure At (M H : List (BitVec 32)) (s u : S) (i : Nat) : Prop where
  work : working u i = compressRounds M H i
  word0 : i < 80 → word u (x i 0) = msgSchedule M i
  word1 : 1 ≤ i → word u (x i 2) = msgSchedule M (i - 1)
  word2 : 2 ≤ i → word u (x i 1) = msgSchedule M (i - 2)
  ring : ∀ j < 72, j < i → i ≤ j + 16 →
    u.vg.mem.readW (at4 (s.vg.gpr .rsp) (j % 16)) 32 = msgSchedule M j
  mem : VG.Frame [slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem
  fixed : fixed u = fixed s

/-- What a block may touch. -/
structure Buffers (s : S) : Prop where
  stack : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .rsp) 64
  state : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .r8) 20
  input : ∃ r ∈ s.vg.rd, r.Contains (s.vg.gpr .r9) 64
  apart : (stateAt (s.vg.gpr .r8)).Disjoint (slots (s.vg.gpr .rsp))
  inputRing : (⟨s.vg.gpr .r9, 64⟩ : Region).Disjoint (slots (s.vg.gpr .rsp))

theorem within {r : Region} {a : Addr} {n i : Nat} (h : r.Contains a (4 * n)) (hi : i < n) :
    r.Contains (at4 a i) 4 := by
  unfold Region.Contains at4 at *
  rw [show a + BitVec.ofNat 64 (4 * i) - r.base = a - r.base + BitVec.ofNat 64 (4 * i) by bv_omega,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * i) (2 ^ 64)
  have := Nat.mod_le ((a - r.base).toNat + 4 * i % 2 ^ 64) (2 ^ 64)
  omega

variable {M H : List (BitVec 32)} {s u w : S}

theorem Buffers.access (b : Buffers s) (h : fixed u = fixed s) (i : Nat) : Access u i := by
  simp only [fixed, Prod.mk.injEq] at h
  obtain ⟨sp, -, r9, -, rd, wr, -⟩ := h
  obtain ⟨r, hr, hc⟩ := b.stack
  obtain ⟨q, hq, hd⟩ := b.input
  constructor <;> rw [wr]
  · rw [sp]; exact fun j hj => ⟨r, hr, within (n := 16) hc hj⟩
  · rw [rd, r9]; exact fun hi => ⟨q, List.mem_append_left _ hq, within (n := 16) hd (by omega)⟩

theorem At.step {i : Nat} {next : BitVec 32} (h : At M H s u i) (hi : i < 80) (r : Round u w i next)
    (hn : i + 1 < 80 → next = msgSchedule M (i + 1)) : At M H s w (i + 1) := by
  have sp : u.vg.gpr .rsp = s.vg.gpr .rsp := congrArg Prod.fst h.fixed
  have back : x (i + 1) 2 = x i 0 := by simp only [x, show i + 1 + 2 = i + 0 + 3 by omega, Nat.add_mod_right]
  have m := r.mem
  rw [saved, sp, h.word0 hi] at m
  have inside : (slots (s.vg.gpr .rsp)).Contains (at4 (s.vg.gpr .rsp) (i % 16)) 4 :=
    at4_in (n := 16) (Nat.mod_lt _ (by decide))
  refine ⟨?_, fun hl => (show word w (x i 1) = _ from r.next).trans (hn hl), fun _ => ?_, fun _ => ?_, ?_, ?_,
    r.fixed.trans h.fixed⟩
  · rw [r.work, h.work, h.word0 hi]; rfl
  · rw [back, r.this, h.word0 hi]; rfl
  · exact r.prev.trans (h.word1 (by omega))
  · intro j hj lt le
    rw [m]
    split
    · by_cases e : j = i
      · subst e; exact Mem.readW_writeW_self32 ..
      · rw [readW_writeW_disj _ _ _ _ _ (at4_apart (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega))]
        exact h.ring j hj (by omega) (by omega)
    · exact h.ring j hj (by omega) (by omega)
  · rw [m]
    split
    · exact h.mem.writeW (List.mem_singleton_self _) _ inside
    · exact h.mem

/-- FIPS 180-4's recurrence over the stack's words. -/
theorem At.expanded {i : Nat} (h : At M H s u i) (lo : 15 ≤ i) (hi : i < 79) :
    expanded u i = msgSchedule M (i + 1) := by
  have sp : u.vg.gpr .rsp = s.vg.gpr .rsp := congrArg Prod.fst h.fixed
  have store : ∀ j < 72, i - 16 < j → j < i →
      (saved u i).readW (at4 (s.vg.gpr .rsp) (j % 16)) 32 = msgSchedule M j := fun j hj lt gt => by
    rw [saved, sp]
    split
    · rw [readW_writeW_disj _ _ _ _ _ (at4_apart (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega))]
      exact h.ring j hj gt (by omega)
    · exact h.ring j hj gt (by omega)
  simp only [sha1.expanded, sp]
  rw [h.word2 (by omega), show (i + 1) % 16 = (i - 15) % 16 by omega, h.ring (i - 15) (by omega) (by omega) (by omega),
    show (i + 3) % 16 = (i - 13) % 16 by omega, store (i - 13) (by omega) (by omega) (by omega),
    show (i + 9) % 16 = (i - 7) % 16 by omega, store (i - 7) (by omega) (by omega) (by omega)]
  have e := msgSchedule_add16 M (i - 15)
  rw [show i - 15 + 16 = i + 1 by omega, show i - 15 + 13 = i - 2 by omega, show i - 15 + 8 = i - 7 by omega,
    show i - 15 + 2 = i - 13 by omega] at e
  rw [e]
  congr 1
  ac_rfl

theorem round_run {i : Nat} (h : At (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) H s u i) (hi : i < 80)
    (b : Buffers s) :
    ∃ w, Runs (Rind.X86_64.Sha1.round i) u w ∧ At (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) H s w (i + 1) := by
  have acc := b.access h.fixed i
  let j : Fin 80 := ⟨i, hi⟩
  have r9 : u.vg.gpr .r9 = s.vg.gpr .r9 := congrArg (·.2.2.1) h.fixed
  unfold Rind.X86_64.Sha1.round
  split_ifs with h15 h20 h60 h79
  · obtain ⟨w, run, r⟩ := load_run u j h15 acc
    refine ⟨w, run, h.step hi r fun _ => ?_⟩
    rw [r9, h.mem.readW (r := ⟨s.vg.gpr .r9, 64⟩) (at4_in (n := 16) (show i + 1 < 16 by omega))
      (by simpa using b.inputRing) (by decide), message_word _ _ (show i + 1 < 16 by omega)]
  · obtain ⟨w, run, r⟩ := choose_run u j h20 acc
    exact ⟨w, run, h.step hi r fun _ => h.expanded (by omega) (by omega)⟩
  · obtain ⟨w, run, r⟩ := majority_run u j h60 acc
    exact ⟨w, run, h.step hi r fun _ => h.expanded (by omega) (by omega)⟩
  · obtain ⟨w, run, r⟩ := parity_run u j (show 20 ≤ i by omega) h60 acc
    exact ⟨w, run, h.step hi r fun _ => h.expanded (by omega) (by omega)⟩
  · obtain ⟨w, run, r⟩ := last_run u j (show i = 79 by omega)
    exact ⟨w, run, h.step hi r fun hl => by omega⟩

theorem rounds_run (h : At (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) H s u 0) (b : Buffers s) :
    ∀ n ≤ 80, ∃ w, Runs ((List.range n).flatMap Rind.X86_64.Sha1.round) u w ∧
      At (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) H s w n
  | 0, _ => ⟨u, ⟨[], rfl⟩, h⟩
  | n + 1, hn => by
    obtain ⟨w, run, hw⟩ := rounds_run h b n (by omega)
    obtain ⟨z, run', hz⟩ := round_run hw (by omega) b
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨z, run.append run', hz⟩

end rind.x86_64.sha1
