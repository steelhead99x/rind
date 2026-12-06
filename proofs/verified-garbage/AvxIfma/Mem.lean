import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Memory facts for the simulation

What a read of memory depends on, what a write changes, and where an access
within a region falls.
-/

namespace AvxIfma

open VG VG.X86_64

theorem read_congr {m m' : Mem} : ∀ (n : Nat) (a : Addr),
    (∀ k < n, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) → m.read a n = m'.read a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    have e0 : a + BitVec.ofNat 64 0 = a := by bv_omega
    rw [e0] at h0
    have ih := read_congr n (a + 1) fun k hk => by
      have e : a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by bv_omega
      exact e ▸ h (k + 1) (by omega)
    show (Mem.read m (a + 1) n ++ m a : BitVec (8 * n + 8)) = Mem.read m' (a + 1) n ++ m' a
    rw [ih, h0]

theorem readW_congr {m m' : Mem} {a : Addr} {w : Nat}
    (h : ∀ k < w / 8, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) :
    m.readW a w = m'.readW a w := by
  simp only [Mem.readW, read_congr _ _ h]

/-- A byte of an access within a region is within it. -/
theorem contains_byte {r : Region} {a : Addr} {n k : Nat} (h : r.Contains a n) (hk : k < n) :
    r.Contains (a + BitVec.ofNat 64 k) 1 := by
  unfold Region.Contains at *
  have e : a + BitVec.ofNat 64 k - r.base = a - r.base + BitVec.ofNat 64 k := by bv_omega
  have : (a + BitVec.ofNat 64 k - r.base).toNat ≤ (a - r.base).toNat + k := by
    rw [e]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

/-- The bytes a write of `n` bytes at `a` changes. -/
theorem write_apply (m : Mem) (a : Addr) (n : Nat) (v : BitVec (8 * n)) (x : Addr) :
    m.write a n v x = if (x - a).toNat < n then v.extractLsb' (8 * (x - a).toNat) 8 else m x := rfl

/-- A byte a write within a region changes is within it. -/
theorem contains_of_written {r : Region} {a x : Addr} {n : Nat} (h : r.Contains a n)
    (hx : (x - a).toNat < n) : r.Contains x 1 := by
  have := contains_byte h hx
  have e : a + BitVec.ofNat 64 (x - a).toNat = x := by bv_omega
  rwa [e] at this

/-- Memory holding the bytes of `v` from `a` reads as `v`. -/
theorem read_of_bytes {m : Mem} : ∀ (n : Nat) (a : Addr) (v : BitVec (8 * n)),
    (∀ i < n, m (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8) → m.read a n = v
  | 0, _, v, _ => by simp [Mem.read]; exact (BitVec.eq_nil v).symm
  | n + 1, a, v, h => by
    have ih := read_of_bytes (m := m) n (a + 1) (v.extractLsb' 8 (8 * n)) fun i hi => by
      have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [e, h (i + 1) (by omega)]
      ext j hj
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
      have hl : 8 * i + j < 8 * n := by omega
      rw [show 8 * (i + 1) + j = 8 + (8 * i + j) by omega]
      simp [hl]
    have h0 := h 0 (by omega)
    have e0 : a + BitVec.ofNat 64 0 = a := by bv_omega
    rw [e0] at h0
    show (Mem.read m (a + 1) n ++ m a : BitVec (8 * n + 8)) = v
    rw [ih, h0]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    split
    · rw [Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_eq_getElem]
    · rw [show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem]

theorem readW_of_bytes {m : Mem} {a : Addr} {v : BitVec 256}
    (h : ∀ i < 32, m (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8) : m.readW a 256 = v := by
  simp only [Mem.readW]
  rw [read_of_bytes 32 a v h]
  exact BitVec.setWidth_eq v

/-- The bytes of a 256-bit write. -/
theorem writeW_byte (m : Mem) (a : Addr) (v : BitVec 256) {i : Nat} (hi : i < 32) :
    m.writeW a v (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have e1 : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by bv_omega
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [e1, BitVec.toNat_ofNat]; omega
  simp only [Mem.writeW, write_apply, e]
  rw [if_pos (by omega)]
  congr 1

end AvxIfma
