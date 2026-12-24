module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.KeccakLanesProof
public import Rind.X86_64.KeccakPermuteProof
public import Rind.X86_64.KeccakWordsProof
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the Keccak blocks' proofs their entry state
and turns their results into Rust's rows. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.asm rind.x86_64.sysv
open rind.spec (keccak)

namespace rind.x86_64.keccakLanes

/-! ## Rows in memory -/

/-- Item `j` of the `i`th of equal runs. -/
theorem run_get {α β : Type} (f : α → List β) {c : Nat} : ∀ {xs : List α}, (∀ x ∈ xs, (f x).length = c) →
    ∀ {i j : Nat} (hi : i < xs.length), j < c → (xs.flatMap f)[c * i + j]? = (f xs[i])[j]?
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, h, 0, j, _, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [h x (.head _)]; omega), Nat.mul_zero, Nat.zero_add]
    rfl
  | x :: xs, h, i + 1, j, hi, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [h x (.head _), Nat.mul_succ]; omega), h x (.head _),
      show c * (i + 1) + j - c = c * i + j by rw [Nat.mul_succ]; omega]
    exact run_get f (fun y hy => h y (.tail _ hy)) (Nat.lt_of_succ_lt_succ hi) hj

variable {m : Mem} {p : Addr} {k : Nat} {c n : Usize}

theorem rows_of {a : Std.Array (Std.Array U64 c) n} (h : memoryBytes m p k = bytes a) :
    rows m p c.val n.val = bits a := by
  have e : bytes a = le (a.val.flatMap fun r => r.val.map (·.bv)) := by
    rw [le, List.flatMap_assoc]; exact List.flatMap_congr fun r _ => flatMap_le UScalar.bv r.val
  have read := read_le (k := 8) (by decide) (h.trans e)
  refine List.ext_getElem (by simp [rows, bits]) fun i h1 h2 => ?_
  have hi : i < a.val.length := by simpa [bits] using h2
  refine List.ext_getElem (by simp [rows, bits]) fun j h3 h4 => ?_
  have hj : j < c.val := by simpa [rows] using h3
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp ((run_get (fun r : Std.Array U64 c => r.val.map (·.bv))
    (fun r _ => by simp) hi hj).trans (List.getElem?_eq_getElem (by simpa using hj)))
  simp only [rows, bits, List.getElem_map, List.getElem_range]
  exact (read _ lt).trans (get.trans (List.getElem_map ..))

theorem words_of {a : Std.Array U64 104#usize} (h : memoryBytes m p k = bytes a) :
    keccakPermute.words m p = a.val.map (·.bv) := by
  refine List.ext_getElem (by simp [keccakPermute.words]) fun i h1 h2 => ?_
  simp only [keccakPermute.words, List.getElem_map, List.getElem_range]
  exact read_words h i (by simpa using h2)

theorem outputs_of {r : Std.Array (Std.Array U8 32#usize) n} (h : bytes r = memoryBytes m p k) :
    r.val = outputs m p n.val := by
  have e : bytes r = r.val.flatMap fun d => d.val.map (·.bv) :=
    List.flatMap_congr fun d _ => flatMap_u8 d.val
  refine List.ext_getElem (by simp [outputs]) fun i h1 h2 => ?_
  simp only [outputs, List.getElem_map, List.getElem_range]
  apply Aeneas.Std.Array.ext
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  have hj : j < 32 := by simpa using h3
  have get := (run_get (fun d : Std.Array U8 32#usize => d.val.map (·.bv)) (c := 32) (fun d _ => by simp) h1 hj).trans
    (List.getElem?_eq_getElem (by simpa using hj))
  rw [← e, h] at get
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp get
  simp only [memoryBytes, List.getElem_map, List.getElem_range] at get
  simp only [Std.Array.make_val, List.getElem_map, List.getElem_range]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat get.symm)

/-! ## The blocks of `sha3_keccak_lanes` -/

section
variable {α : Type} [Layout α] {d : CallDesc α} {o i : List (BitVec 8)} {al bl : ℕ+} {rust : Result α} {prog : Prog I}

/-- A proof of a block that writes at RDI, reads at RSI and uses no stack gives Rust's result. -/
theorem call (sound : abi.Sound (d.call rust prog)) (args : d.args = [(.rdi, .refMut o al), (.rsi, .ref i bl)])
    (stack : d.stack = 0) (low : d.low = true) {Q : α → Prop}
    (correct : ∀ s, Pre i.length o.length s → memoryBytes s.vg.mem (s.vg.gpr .rdi) o.length = o →
      memoryBytes s.vg.mem (s.vg.gpr .rsi) i.length = i → ∃ t u, Exec I prog s t u ∧
        Frame d.clobbers o.length s u ∧ (d.high = false → high u = high s) ∧
        ∀ r, bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) o.length → Q r) : rust ⦃ Q ⦄ := by
  refine sound _ fun s ⟨⟨regs, _, shared⟩, _, rd, wr⟩ => ?_
  have reads : refs d.args s.vg.gpr = [⟨s.vg.gpr .rsi, i.length⟩] := by simp [args, refs]
  have writes : refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, o.length⟩] := by simp [args, refMuts]
  rw [reads] at rd shared
  rw [writes, stack] at wr
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨out, -⟩, ⟨inp, -⟩, -⟩ := regs
  obtain ⟨t, u, run, f, hi, res⟩ := correct s
    ⟨rd, wr, shared _ (.head _) _ (by rw [Operands.owned, writes]; exact .tail _ (.head _))⟩ out inp
  have rest := f.other
  simp only [other, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨f.gpr, by simp [low], hi, fun _ => rest.2.2.2.2.2, rest.2.2.1, fun x hx => f.mem x fun w hw => ?_⟩,
    fun r hr => res r ?_⟩
  · exact hx w (by rw [Operands.owned, writes]; exact .tail _ hw)
  · change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
    rwa [writes, contents, List.flatMap_singleton] at hr
end

/-- The rows of a permuted grid's states, given a block's proof. -/
theorem permuted {o : Nat} {a : Std.Array (Std.Array U64 c) n} {k : Std.Array U64 104#usize}
    {d : CallDesc (Std.Array (Std.Array U64 c) n)} {rust : Result (Std.Array (Std.Array U64 c) n)} {prog : Prog I}
    (sound : abi.Sound (d.call rust prog)) (args : d.args = [(.rdi, .refMut (bytes a) 8), (.rsi, .ref (bytes k) 8)])
    (stack : d.stack = 0) (clobbers : d.clobbers = [.rax, .rsi]) (low : d.low = true) (vectors : d.high = true)
    (hk : k.val.map (·.bv) = keccakPermute.constants)
    (correct : ∀ s, PermutePre (8 * (c.val * n.val)) s → ∃ t u, Exec I prog s t u ∧ Permuted c.val n.val o s u) :
    rust ⦃ r => ∀ i < o, (bits r)[i]! = (List.range c.val).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ := by
  have la : (bytes a).length = 8 * (c.val * n.val) := by simp [Nat.mul_assoc]
  have lk : (bytes k).length = 832 := by simp
  refine call sound args stack low fun s pre out inp => ?_
  rw [la, lk] at pre
  obtain ⟨t, u, run, post⟩ := correct s ⟨pre, (words_of inp).trans hk⟩
  refine ⟨t, u, run, ?_, fun no => absurd (vectors.symm.trans no) (by decide), fun r hr i hi => ?_⟩
  · rw [clobbers, la]; exact post.toFrame
  · rw [← rows_of hr.symm, ← rows_of out]; exact post.out i hi

/-- A transposed grid, given a block's proof. -/
theorem moved {out : Std.Array (Std.Array U64 n) c} {a : Std.Array (Std.Array U64 c) n}
    {d : CallDesc (Std.Array (Std.Array U64 n) c)} {rust : Result (Std.Array (Std.Array U64 n) c)} {prog : Prog I}
    (sound : abi.Sound (d.call rust prog)) (args : d.args = [(.rdi, .refMut (bytes out) 8), (.rsi, .ref (bytes a) 8)])
    (stack : d.stack = 0) (clobbers : d.clobbers = [.rax]) (low : d.low = true)
    (correct : ∀ s, Pre (8 * (c.val * n.val)) (8 * (n.val * c.val)) s →
      ∃ t u, Exec I prog s t u ∧ Moved c.val n.val s u) :
    rust ⦃ r => bits r = transpose (bits a) c.val n.val ⦄ := by
  have lo : (bytes out).length = 8 * (n.val * c.val) := by simp [Nat.mul_assoc]
  have la : (bytes a).length = 8 * (c.val * n.val) := by simp [Nat.mul_assoc]
  refine call sound args stack low fun s pre _ inp => ?_
  rw [lo, la] at pre
  obtain ⟨t, u, run, post⟩ := correct s pre
  refine ⟨t, u, run, ?_, fun _ => post.high, fun r hr => ?_⟩
  · rw [clobbers, lo]; exact post.toFrame
  · rw [← rows_of hr.symm, ← rows_of inp]; exact post.out

/-- The digests of a grid's states, given a block's proof. -/
theorem digested {l : Usize} {out : Std.Array (Std.Array U8 32#usize) l} {a : Std.Array (Std.Array U64 c) n}
    {d : CallDesc (Std.Array (Std.Array U8 32#usize) l)} {rust : Result (Std.Array (Std.Array U8 32#usize) l)}
    {prog : Prog I} (sound : abi.Sound (d.call rust prog))
    (args : d.args = [(.rdi, .refMut (bytes out)), (.rsi, .ref (bytes a) 8)])
    (stack : d.stack = 0) (clobbers : d.clobbers = []) (low : d.low = true)
    (correct : ∀ s, Pre (8 * (c.val * n.val)) (32 * l.val) s → ∃ t u, Exec I prog s t u ∧ Wrote c.val n.val l.val s u) :
    rust ⦃ r => r.val = digests (bits a) l.val ⦄ := by
  have lo : (bytes out).length = 32 * l.val := by simp
  have la : (bytes a).length = 8 * (c.val * n.val) := by simp [Nat.mul_assoc]
  refine call sound args stack low fun s pre _ inp => ?_
  rw [lo, la] at pre
  obtain ⟨t, u, run, post⟩ := correct s pre
  refine ⟨t, u, run, ?_, fun _ => post.high, fun r hr => ?_⟩
  · rw [clobbers, lo]; exact post.toFrame
  · rw [outputs_of hr, ← rows_of inp]; exact post.out

theorem permute4_rows (a : Std.Array (Std.Array U64 4#usize) 25#usize) (k : Std.Array U64 104#usize)
    (hk : k.val.map (·.bv) = keccakPermute.constants) :
    low.x86_64.sha3_keccak_lanes.permute4 a k ⦃ r => ∀ i < 25, (bits r)[i]! =
      (List.range (4#usize : Usize).val).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ :=
  permuted (sysv_x86_64_call.keccak (.permute4 a k)) rfl rfl rfl rfl rfl hk permute4_correct.1

theorem permute8_rows (a : Std.Array (Std.Array U64 8#usize) 25#usize) (k : Std.Array U64 104#usize)
    (hk : k.val.map (·.bv) = keccakPermute.constants) :
    low.x86_64.sha3_keccak_lanes.permute8 a k ⦃ r => ∀ i < 25, (bits r)[i]! =
      (List.range (8#usize : Usize).val).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ :=
  permuted (sysv_x86_64_call.keccak (.permute8 a k)) rfl rfl rfl rfl rfl hk permute8_correct.1

theorem absorb8_rows (a : Std.Array (Std.Array U64 8#usize) 17#usize) (k : Std.Array U64 104#usize)
    (hk : k.val.map (·.bv) = keccakPermute.constants) :
    low.x86_64.sha3_keccak_lanes.absorb8 a k ⦃ r => ∀ i < 4, (bits r)[i]! =
      (List.range (8#usize : Usize).val).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ :=
  permuted (sysv_x86_64_call.keccak (.absorb8 a k)) rfl rfl rfl rfl rfl hk absorb8_correct.1

theorem digests4_rows (out : Std.Array (Std.Array U8 32#usize) 4#usize)
    (a : Std.Array (Std.Array U64 4#usize) 25#usize) :
    low.x86_64.sha3_keccak_lanes.digests4 out a ⦃ r => r.val = digests (bits a) (4#usize : Usize).val ⦄ :=
  digested (sysv_x86_64_call.keccak (.digests4 out a)) rfl rfl rfl rfl digests4_correct.1

theorem digests8_rows (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (a : Std.Array (Std.Array U64 8#usize) 17#usize) :
    low.x86_64.sha3_keccak_lanes.digests8 out a ⦃ r => r.val = digests (bits a) (8#usize : Usize).val ⦄ :=
  digested (sysv_x86_64_call.keccak (.digests8 out a)) rfl rfl rfl rfl digests8_correct.1

theorem interleave_rows (out : Std.Array (Std.Array U64 8#usize) 25#usize)
    (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.x86_64.sha3_keccak_lanes.interleave out a ⦃ r => bits r = transpose (bits a) 25 8 ⦄ :=
  moved (sysv_x86_64_call.keccak (.interleave out a)) rfl rfl rfl rfl interleave_correct.1

theorem deinterleave_rows (out : Std.Array (Std.Array U64 25#usize) 8#usize)
    (a : Std.Array (Std.Array U64 8#usize) 25#usize) :
    low.x86_64.sha3_keccak_lanes.deinterleave out a ⦃ r => bits r = transpose (bits a) 8 25 ⦄ :=
  moved (sysv_x86_64_call.keccak (.deinterleave out a)) rfl rfl rfl rfl deinterleave_correct.1

/-! ## The AVX2 rounds, which reserve stack -/

set_option maxRecDepth 2048 in
theorem pack_lane (f : Nat → BitVec 64) {i : Nat} (hi : i < 4) :
    (keccakPermute.pack f).extractLsb' (64 * i) 64 = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [keccakPermute.pack, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true,
    Bool.true_and]
  interval_cases i <;> split <;> split <;> first | omega | (congr 1; omega)

/-- Row `k`'s words are lanes of vector `k`. -/
theorem vector_get (m : Mem) (p : Addr) {k i : Nat} (hk : k < 25) (hi : i < 4) :
    ((keccakPermute.vectors m p)[k]!).extractLsb' (64 * i) 64 = ((rows m p 4 25)[k]!)[i]! := by
  rw [rows_get m p hk hi, keccakPermute.vectors, getElem!_pos _ k (by simpa using hk), List.getElem_map,
    List.getElem_range, keccakPermute.read256, pack_lane _ hi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 3
  omega

/-- The AVX2 rounds, whose first four rows are all the digests read. -/
theorem permute_rows (a : Std.Array (Std.Array U64 4#usize) 25#usize) (k : Std.Array U64 104#usize)
    (hk : k.val.map (·.bv) = keccakPermute.constants) :
    low.x86_64.sha3_keccak4x_avx2.permute a k ⦃ r => ∀ i < 4, (bits r)[i]! =
      (List.range (4#usize : Usize).val).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ := by
  refine sysv_x86_64_call.keccak (.keccakPermute a k) _ fun s ⟨⟨regs, apart, shared⟩, room, rd, wr⟩ => ?_
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨out, -⟩, ⟨table, -⟩, -⟩ := regs
  simp only [Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u64,
    List.pairwise_cons, List.forall_mem_cons, List.mem_singleton, forall_eq] at rd wr apart shared
  obtain ⟨t, u, run, post⟩ := keccakPermute.permute_correct.1 s
    ⟨rd, wr, room, apart.1, shared.1.symm, shared.2, (words_of table).trans hk⟩
  have rest := post.other
  simp only [keccakPermute.other, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨fun r hr => post.gpr r ?_, nofun, fun _ => Prod.ext rest.1 rest.2.1, fun _ => rest.2.2.2.2.2,
    rest.2.2.1, ?_⟩, fun r hr i hi => ?_⟩
  · change r ∉ [Reg.r11, .rax, .rdi, .rdx, .rsi] at hr
    simp only [List.mem_cons, not_or] at hr ⊢
    tauto
  · simp only [Operands.owned, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u64]
    exact post.mem
  change bytes r = memoryBytes _ _ _ ++ [] at hr
  rw [List.append_nil] at hr
  have before : ∀ j < 4, keccakPermute.lanesOf (keccakPermute.vectors s.vg.mem (s.vg.gpr .rdi)) j =
      state (bits a) j := fun j hj => by
    rw [← rows_of out]
    refine List.ext_getElem (by simp [keccakPermute.lanesOf, keccakPermute.vectors, state]) fun l h1 h2 => ?_
    have hl : l < 25 := by simpa [state] using h2
    simp only [keccakPermute.lanesOf, state, List.getElem_map, List.getElem_range]
    exact vector_get _ _ hl hj
  have res := post.out i (by omega)
  rw [← rows_of hr.symm]
  refine List.ext_getElem (by simp [rows, show i < 25 by omega]) fun j h1 h2 => ?_
  have hj : j < 4 := by simpa using h2
  have lane := congrArg (BitVec.extractLsb' (64 * j) 64) res
  rw [vector_get _ _ (by omega) hj, pack_lane _ hj, before j hj] at lane
  rw [← getElem!_pos _ j h1, List.getElem_map, List.getElem_range]
  exact lane

end rind.x86_64.keccakLanes
