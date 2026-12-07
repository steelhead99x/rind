import AvxIfma.Check

/-!
# Vector instructions on registers alone

Each instruction `vinfo` describes writes to its destination what `ev`
computes of its sources' 256 bits, and accesses no memory: whether VEX
(`VOp`) or EVEX (`EOp`) encoded, as `vexOf` re-encodes it.
-/

namespace AvxIfma

open VG VG.X86_64

theorem ex_lo (hi lo : BitVec 128) : (hi ++ lo).extractLsb' 0 128 = lo :=
  BitVec.extractLsb'_append_eq_right

theorem ex_hi (hi lo : BitVec 128) : (hi ++ lo).extractLsb' 128 128 = hi :=
  BitVec.extractLsb'_append_eq_left

theorem join256 (x : BitVec 256) : x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x :=
  BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128)

theorem qword_ymm (s : State) (r : XReg) : qword (s.xmm r) 0 = qword256 (s.ymm r) 0 := by
  simp only [qword, qword256, State.ymm]
  exact (BitVec.extractLsb'_append_eq_of_add_le (by omega)).symm

theorem lane0 (s : State) (r : XReg) : s.lane r 0 = lane256 (s.ymm r) 0 := by
  simp [State.lane, lane256, State.ymm, ex_lo]

theorem lane1 (s : State) (r : XReg) : s.lane r 1 = lane256 (s.ymm r) 1 := by
  simp [State.lane, lane256, State.ymm, ex_hi]

theorem lane_fun (s : State) (r : XReg) (k : Nat) (hk : k < 2) :
    s.lane r k = lane256 (s.ymm r) k := by
  match k, hk with
  | 0, _ => exact lane0 s r
  | 1, _ => exact lane1 s r

theorem lane_fun' (s : State) (r : XReg) (k : Nat) :
    s.lane r (k % 2) = lane256 (s.ymm r) (k % 2) := lane_fun s r _ (Nat.mod_lt _ (by omega))

theorem perm2_ymm (s : State) (a b : XReg) (n : BitVec 8) (j : Nat) :
    perm2Lanes (s.lane a) (s.lane b) n j = perm2Lanes (lane256 (s.ymm a)) (lane256 (s.ymm b)) n j := by
  simp only [perm2Lanes, lane_fun' s a, lane_fun' s b]

theorem xmm_ymm (s : State) (r : XReg) : s.xmm r = (s.ymm r).extractLsb' 0 128 := by
  simp [State.ymm, ex_lo]

theorem setV256 (s : State) (r : XReg) (lo hi : BitVec 128) :
    s.setV .l256 r lo hi = s.setVy (.lo r) (hi ++ lo) := by
  simp [State.setVy, ex_lo, ex_hi]

theorem setV128 (s : State) (r : XReg) (lo hi : BitVec 128) :
    s.setV .l128 r lo hi = s.setVy (.lo r) ((0 : BitVec 128) ++ lo) := by
  simp [State.setVy, State.setV, ex_lo, ex_hi]

/-- A result as a VEX instruction of length `len` writes it. -/
def fit (len : VLen) (v : BitVec 256) : BitVec 256 :=
  match len with
  | .l256 => v
  | .l128 => (0 : BitVec 128) ++ v.extractLsb' 0 128

theorem ev_fit (k : VK) (len : VLen) (vs : List (BitVec 256)) (gs : List (BitVec 64)) :
    ev k len vs gs = fit len (evFull k vs gs) := by cases len <;> rfl

theorem movq_fit (g : BitVec 64) :
    fit .l128 ((0 : BitVec 128) ++ ((0 : BitVec 64) ++ g)) = fit .l128 ((0 : BitVec 192) ++ g) := by
  simp only [fit, ex_lo]
  congr 1
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h, show i < 128 by omega]
  · simp [h, hi]

theorem setVlen (s : State) (len : VLen) (r : XReg) (lo hi : BitVec 128) :
    s.setV len r lo hi = s.setVy (.lo r) (fit len (hi ++ lo)) := by
  cases len
  · rw [setV128]; simp [fit, ex_lo]
  · exact setV256 s r lo hi

/-- What an instruction `vinfo` describes does. -/
theorem exec_vinfo {i : Instr} {vi : VI} (h : vinfo i = some vi) (s : State) :
    exec i s = some (s.setVy vi.d (ev vi.k vi.len (vi.srcs.map s.vy) (vi.gs.map s.gpr))) ∧
      addrs i s = [] := by
  cases i <;> simp only [vinfo, reduceCtorEq] at h
  case vop op =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [vinfo, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp only [exec, VOp.exec, ev_fit, List.map, State.vy, evFull, setVlen, lanes256,
        lane0, lane1, Option.some.injEq, join256, qword_ymm, perm2_ymm, movq_fit]
  case eop op =>
    refine ⟨?_, rfl⟩
    cases op <;> simp only [vinfo, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

end AvxIfma
