module
public import Rind.Aarch64.VpaesCalls
@[expose] public section

/-! The public single-block VPAES entry points. They read the input
before the output is written, including when both pointers are equal. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

structure BlockPost (dec : Bool) (alg : Algorithm) (ks : List Quad32) (s u : S) : Prop where
  result : u.vg.mem.read (dst s) 16 = aes dec alg ks (s.vg.mem.read (src s) 16)
  mem : ∀ x, ¬(x - dst s).toNat < 16 → ¬(x - frame s).toNat < 16 → u.vg.mem x = s.vg.mem x
  abi : abiPreserved s.vg u.vg
  fp : u.x29 = s.x29

variable {s u : S} {dec : Bool} {alg : Algorithm} {ks : List Quad32}

theorem sep_sub {a b : Addr} {n k : Nat} (h : Mem.Sep a n b k) (i m : Nat) (hi : i + m ≤ n) :
    Mem.Sep (a + BitVec.ofNat 64 i) m b k := by
  intro x hx
  have : (x - a).toNat ≤ (x - (a + BitVec.ofNat 64 i)).toNat + i := by bv_omega
  exact h _ (by omega)

theorem save_other (s : S) (x : Addr) (hx : ¬(x - frame s).toNat < 16) : save s x = s.vg.mem x := by
  unfold frame at hx
  unfold save
  rw [Mem.write_apply (by bv_omega), Mem.write_apply (by bv_omega)]

theorem save_read {a : Addr} {n : Nat} (h : Mem.Sep a n (frame s) 16) (hn : n < 2^64) :
    (save s).read a n = s.vg.mem.read a n := by
  apply Mem.read_congr
  intro i hi
  apply save_other
  exact h _ (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi)

def entered (s : S) : S :=
  let g := {s.vg with sp := frame s, mem := save s}
  ⟨g.setV .v7 ((save s).read (src s) 16), frame s⟩

theorem halves {rs : List Region} {a : Addr} (h : InRegions rs a 16) :
    InRegions rs a 8 ∧ InRegions rs (a + 8) 8 :=
  ⟨by simpa using InRegions.sub h 0 8 (by decide), InRegions.sub h 8 8 (by decide)⟩

theorem prologue (h : BlockPre dec alg ks s) :
    Exec I (.block [.stpFrame, .movFp, .ld1 1 .b16 .v7 .x0 false]) s
      [.addr (frame s), .addr (s.vg.sp - 8), .addr (src s)] (entered s) := by
  obtain ⟨h0,h8⟩ := halves h.writable
  have hr := h.read
  unfold frame at h0 h8
  unfold src at hr
  apply Exec.block
  rw [execBlock_acc]
  a64_run [h.stack, h0, h8, hr, VG.AArch64.State.store, VG.AArch64.State.load, Rind.AArch64.ldVecs,
    Rind.AArch64.advance, Nat.reduceLeDiff, eq_self_iff_true, ite_true]
  simp [frame, src, entered, save]

theorem entered_constants (h : BlockPre dec alg ks s) : Constants (entered s) := by
  refine ⟨h.constants.readable, ?_⟩
  intro j hj
  exact (save_read (sep_sub h.tablesSafe (16*j) 16 (by omega)) (by decide)).trans (h.constants.row j hj)

theorem entered_schedule (h : BlockPre dec alg ks s) :
    Schedule (entered s) (nr alg - 1) (expanded dec alg ks) := by
  refine ⟨h.schedule.size, h.schedule.region, ?_, ?_⟩
  · exact (save_read (sep_sub h.keySafe 240 4 (by decide)) (by decide)).trans h.schedule.rounds
  · intro j hj
    have hn := h.schedule.size
    unfold sizeOk at hn
    exact (save_read (sep_sub h.keySafe (16*j) 16 (by omega)) (by decide)).trans (h.schedule.key _ hj)

def written (s u : S) := u.vg.mem.write (dst s) 16 (u.vg.v .v0)

theorem restored (h : BlockPre dec alg ks s) (f : CallFrame (entered s) u) :
    (written s u).read (frame s) 8 = s.x29 ∧
    (written s u).read (frame s + 8) 8 = s.vg.gpr .x30 := by
  have sep (i : Addr) (hi : i.toNat ≤ 8) : Mem.Sep (frame s + i) 8 (dst s) 16 := by
    intro x hx ha
    apply h.outputSafe x ha
    bv_omega
  have h0 : Mem.Sep (frame s) 8 (dst s) 16 := by simpa using sep 0 (by decide)
  have h8 : Mem.Sep (frame s) 8 (frame s + 8) 8 := by intro x hx; bv_omega
  unfold written
  rw [Mem.read_write_sep h0 (by decide), Mem.read_write_sep (sep 8 (by decide)) (by decide), f.mem]
  change (save s).read (frame s) 8 = _ ∧ (save s).read (frame s + 8) 8 = _
  unfold save
  unfold frame at *
  rw [Mem.read_write_sep h8 (by decide), rind.asm.read_write8, rind.asm.read_write8]
  exact ⟨rfl, rfl⟩

def returned (s u : S) : S :=
  ⟨{u.vg.write .x .x30 (s.vg.gpr .x30) with mem := written s u, sp := s.vg.sp}, s.x29⟩

theorem epilogue (h : BlockPre dec alg ks s) (f : CallFrame (entered s) u) :
    Exec I (.block [.st1 1 .b16 .v0 .x1 false, .restoreFrame16]) u
      [.addr (dst s), .addr (frame s), .addr (frame s + 8)] (returned s u) := by
  have sp : u.vg.sp = frame s := f.sp
  have pointer : u.vg.gpr .x1 = dst s := f.gpr .x1 (by decide)
  have w : InRegions u.vg.wr (dst s) 16 := by rw [f.wr]; exact h.write
  have r : InRegions (u.vg.rd ++ u.vg.wr) (frame s) 16 := by
    rw [f.wr]
    obtain ⟨t, ht, he⟩ := h.writable
    exact ⟨t, List.mem_append_right _ ht, he⟩
  obtain ⟨r0,r8⟩ := halves r
  obtain ⟨v0,v8⟩ := restored h f
  unfold written at v0 v8
  have al : (frame s).toNat % 16 = 0 := by have := h.stack; unfold frame; bv_omega
  apply Exec.block
  rw [execBlock_acc]
  a64_run [pointer, sp, al, w, r0, r8, v0, v8, VG.AArch64.State.store, VG.AArch64.State.load,
    Rind.AArch64.stVecs, Rind.AArch64.advance, Nat.reduceLeDiff, eq_self_iff_true, ite_true]
  simp [frame, returned, written, VG.AArch64.State.write]

theorem return_post (h : BlockPre dec alg ks s) (f : CallFrame (entered s) u)
    (v : ∀ r ∈ preservedV, u.vg.v r = (entered s).vg.v r)
    (out : u.vg.v .v0 = aes dec alg ks ((entered s).vg.v .v7)) :
    BlockPost dec alg ks s (returned s u) := by
  refine ⟨?_, ?_, ⟨?_, rfl, ?_⟩, rfl⟩
  · change (written s u).read (dst s) 16 = _
    have read : (entered s).vg.v .v7 = s.vg.mem.read (src s) 16 := save_read h.inputSafe (by decide)
    rw [written, out, read]
    apply Mem.read_eq_of_bytes
    intro i hi
    simp only [Mem.write, Mem.sub_ofNat_toNat _ (show i < 2^64 by omega), hi, ↓reduceIte]
  · intro x hx hf
    change written s u x = _
    rw [written, Mem.write_apply hx, f.mem]
    exact save_other _ _ hf
  · intro r hr
    change (u.vg.write .x .x30 (s.vg.gpr .x30)).gpr r = _
    rw [gpr_write]
    split
    · next h30 => rw [h30]
    · next h30 => exact f.gpr r (by cases r <;> first | decide | contradiction)
  · intro r hr
    change (u.vg.v r).extractLsb' 0 64 = _
    rw [v r hr]
    have ne : r ≠ .v7 := by cases r <;> first | decide | contradiction
    simp [entered, ne]

theorem block_run (h : BlockPre dec alg ks s) :
    ∃ t v, Exec I (blockCode dec) s t v ∧ BlockPost dec alg ks s v := by
  obtain ⟨_, u, e, out, f, v⟩ :=
    two_calls dec alg ks (entered_constants h) h.aligned (entered_schedule h)
  have eq : blockCode dec = oneBlock (direction dec) (preheatCode dec) (coreCode dec false) := by
    cases dec <;> rfl
  rw [eq]
  cases e with | seq ea eb =>
  exact ⟨_, returned s u, .seq (prologue h) (.seq ea (.seq eb (epilogue h f))), return_post h f v out⟩

theorem block_ct (dec : Bool) (alg : Algorithm) :
    ConstantTime I (fun s => ∃ ks, BlockPre dec alg ks s) Public (blockCode dec) := by
  have safe {a : S} (h : ∃ ks, BlockPre dec alg ks a) : FrameSafe a :=
    sep_sub h.choose_spec.keySafe 240 4 (by decide)
  intro s u t t' a b h g p e f
  have ct : ConstantTime I FrameSafe Public (blockCode dec) := by
    cases dec
    · exact encrypt_constant_time
    · exact decrypt_constant_time
  exact ct _ _ _ _ _ _ (safe h) (safe g) p e f

/-- An in-place call on any expanded schedule. -/
def scheduleImage (n : Nat) (keys : Nat → Quad32) : Mem := fun a =>
  let i := a.toNat
  if i < 240 then byte (keys (i/16)) (i%16)
  else if i < 244 then (BitVec.ofNat 32 n).extractLsb' (8*(i-240)) 8
  else if i < 1776 then byte rows[(i-1024)/16]! ((i-1024)%16) else 0

private def witness (dec : Bool) (alg : Algorithm) (ks : List Quad32) (x : Quad32) : S where
  vg := {
    gpr := fun r => if r = .x2 then 0 else 512
    sp := 4096
    mem := fun p => if 512 ≤ p.toNat ∧ p.toNat < 528 then byte x (p.toNat - 512)
      else scheduleImage (nr alg - 1) (expanded dec alg ks) p
    syms := fun _ => 1024
    rd := [⟨0,244⟩,⟨1024,752⟩]
    wr := [⟨512,16⟩,⟨4080,16⟩]}
  x29 := 0

theorem image_constants (n : Nat) (keys : Nat → Quad32) (j : Nat) (hj : j < 47) :
    (scheduleImage n keys).read (rowAddr 1024 j) 16 = rows[j]! := by
  apply Mem.read_eq_of_bytes
  intro i hi
  have addr : (rowAddr 1024 j + BitVec.ofNat 64 i).toNat = 1024 + 16*j + i := by
    unfold rowAddr; bv_omega
  simp only [scheduleImage, addr, show ¬1024 + 16*j + i < 240 by omega, show ¬1024 + 16*j + i < 244 by omega,
    show 1024 + 16*j + i < 1776 by omega, ↓reduceIte, show (1024 + 16*j + i - 1024)/16 = j by omega,
    show (1024 + 16*j + i - 1024)%16 = i by omega, byte]

theorem image_schedule (n : Nat) (keys : Nat → Quad32) (j : Nat) (hj : j ≤ 14) :
    (scheduleImage n keys).read (rowAddr 0 j) 16 = keys j := by
  apply Mem.read_eq_of_bytes
  intro i hi
  have addr : (rowAddr 0 j + BitVec.ofNat 64 i).toNat = 16*j+i := by unfold rowAddr; bv_omega
  simp only [scheduleImage, addr, show 16*j+i < 240 by omega, ↓reduceIte, show (16*j+i)/16 = j by omega,
    show (16*j+i)%16 = i by omega, byte]

theorem image_rounds (n : Nat) (keys : Nat → Quad32) :
    (scheduleImage n keys).read 240 4 = BitVec.ofNat 32 n := by
  apply Mem.read_eq_of_bytes
  intro i hi
  have addr : ((240 : Addr) + BitVec.ofNat 64 i).toNat = 240+i := by bv_omega
  simp only [scheduleImage, addr, show ¬240+i < 240 by omega, show 240+i < 244 by omega, ↓reduceIte,
    show 240+i-240 = i by omega]

private theorem witness_read (dec : Bool) (alg : Algorithm) (ks : List Quad32) (x : Quad32) (p : Addr) (n : Nat)
    (h : p.toNat + n ≤ 512 ∨ 528 ≤ p.toNat ∧ p.toNat + n ≤ 2048) :
    (witness dec alg ks x).vg.mem.read p n = (scheduleImage (nr alg - 1) (expanded dec alg ks)).read p n := by
  apply Mem.read_congr
  intro i hi
  exact ite_eq_right (by bv_omega)

/-- Every block and expanded schedule has a call, with the tables at 1024. -/
theorem block_witness (dec : Bool) (alg : Algorithm) (ks : List Quad32) (x : Quad32) :
    ∃ s, BlockPre dec alg ks s ∧ s.vg.mem.read (src s) 16 = x ∧ s.vg.syms consts = 1024 := by
  refine ⟨witness dec alg ks x, ⟨⟨?_, fun j hj => ?row⟩, ?_,
    ⟨by cases alg <;> simp [sizeOk, nr], ?_, ?rounds, ?key⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?block, rfl⟩
  case row =>
    exact (witness_read dec alg ks x (rowAddr 1024 j) 16 (.inr (by unfold rowAddr; bv_omega))).trans
      (image_constants _ _ _ hj)
  case rounds => exact (witness_read dec alg ks x 240 4 (.inl (by decide))).trans (image_rounds _ _)
  case key =>
    intro j hj
    have hj : j ≤ 14 := by cases alg <;> simp [nr] at hj <;> omega
    exact (witness_read dec alg ks x (rowAddr 0 j) 16 (.inl (by unfold rowAddr; bv_omega))).trans
      (image_schedule _ _ _ hj)
  case block =>
    apply Mem.read_eq_of_bytes
    intro i hi
    have at' : ((512 : Addr) + BitVec.ofNat 64 i).toNat = 512 + i := by bv_omega
    refine (ite_eq_left (show 512 ≤ ((512 : Addr) + BitVec.ofNat 64 i).toNat ∧
      ((512 : Addr) + BitVec.ofNat 64 i).toNat < 528 by omega)).trans ?_
    change byte x (((512 : Addr) + BitVec.ofNat 64 i).toNat - 512) = _
    rw [at', Nat.add_sub_cancel_left, byte]
  all_goals try (simp only [witness, frame, dst, src]; decide)
  all_goals
    intro x hx hy
    simp [src, dst, frame, witness] at hx hy
    bv_omega

/-- Both entry points implement FIPS 197 on any expanded key, preserve
the ABI and access the same addresses for different keys and blocks. -/
theorem block_correct (dec : Bool) (alg : Algorithm) (ks : List Quad32) :
    (∀ s, BlockPre dec alg ks s → ∃ t v, Exec I (blockCode dec) s t v ∧ BlockPost dec alg ks s v) ∧
    ConstantTime I (fun s => ∃ keys, BlockPre dec alg keys s) Public (blockCode dec) ∧
    ∃ s, BlockPre dec alg ks s :=
  ⟨fun _ => block_run, block_ct dec alg, (block_witness dec alg ks 0).imp fun _ => And.left⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.block_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.block_correct
