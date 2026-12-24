module
public import Rind.X86_64.Kraken.Places
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# The unknowns a run on the machine draws

RindIsa keeps what it leaves open in a stream of unknown words, and a proof
over it holds for every stream. A call draws the return address it pushes,
and a release of stack draws which released bytes are lost. On the machine
those words are known: the address after the call, and none.

`Places.serve` finds them for a routine that runs whatever the stream. The
words are a list the routine draws from the front of any stream, so a caller
continues with the rest.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open VG.X86_64

/-- `g` with the unknowns `U`. -/
def feed (g : Cpu) (U : Nat → BitVec 64) : Cpu := { g with unknowns := U }

/-- `s` with the unknowns `U`. -/
def fed (s : State) (U : Nat → BitVec 64) : State := { s with vg := feed s.vg U }

/-! No premise about the entry state sees its unknowns. -/

theorem Matches.fed {g : Cpu} {k : MachineData} (h : Matches g k) (U) : Matches (feed g U) k :=
  { h with }

theorem Linkage.Holds.fed {L : Linkage} {base : DataMem} {s : State} (h : L.Holds base s) (U) :
    L.Holds base (fed s U) :=
  { h with mapped := fun m => ⟨(h.mapped m).bytes, (h.mapped m).fits⟩ }

/-! ## Nothing but a move of the stack pointer reads the unknowns -/

section Vg
variable (g : Cpu) (U : Nat → BitVec 64)

private theorem setVy_feed (d : VReg) (v : BitVec 256) : (feed g U).setVy d v = feed (g.setVy d v) U := by
  cases d <;> rfl
private theorem setVz_feed (d : VReg) (a b c e : BitVec 128) :
    (feed g U).setVz d a b c e = feed (g.setVz d a b c e) U := by
  cases d <;> rfl

private theorem map_ite {α β} {p : Prop} [Decidable p] {f : α → β} {a a' : Option α} {b b' : Option β}
    (h : p → b = a.map f) (h' : ¬ p → b' = a'.map f) :
    (if p then b else b') = (if p then a else a').map f := by
  split <;> first | exact h ‹_› | exact h' ‹_›

private theorem map_bind {α} {o : Option α} {f f' : α → Option Cpu} (h : ∀ a, f a = (f' a).map (feed · U)) :
    o.bind f = (o.bind f').map (feed · U) := by cases o <;> simp [h]

private theorem map_map {α} {o : Option α} {f f' : α → Cpu} (h : ∀ a, f a = feed (f' a) U) :
    o.map f = (o.map f').map (feed · U) := by cases o <;> simp [h]

private theorem store64_feed (a v) : (feed g U).store64 a v = (g.store64 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store32_feed (a v) : (feed g U).store32 a v = (g.store32 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store16_feed (a v) : (feed g U).store16 a v = (g.store16 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store8_feed (a v) : (feed g U).store8 a v = (g.store8 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store128_feed (a v) : (feed g U).store128 a v = (g.store128 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store256_feed (a v) : (feed g U).store256 a v = (g.store256 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl
private theorem store512_feed (a v) : (feed g U).store512 a v = (g.store512 a v).map (feed · U) :=
  map_ite (fun _ => rfl) fun _ => rfl

private theorem vg_eval_feed (c : VG.X86_64.Cond) : VG.X86_64.eval c (feed g U) = VG.X86_64.eval c g := by
  cases c <;> rfl

theorem eval_feed (c : Cond) : eval c (feed g U) = eval c g := by
  cases c <;> first | exact vg_eval_feed g U _ | rfl

private theorem vg_feed (i : VG.X86_64.Instr) :
    VG.X86_64.exec i (feed g U) = (VG.X86_64.exec i g).map (feed · U) := by
  cases i <;> try simp only [reduceExec, Option.map_none, Option.map_some, Option.map_map, Function.comp_def]
  all_goals try rfl
  case xop op => cases op <;> rfl
  case vop op => cases op <;> first | rfl | (simp only [VOp.exec]; split <;> rfl)
  case zop op => cases op <;> rfl
  case eop op => cases op <;> first | rfl | exact congrArg some (setVy_feed _ _ _ _)
  case e5op op =>
    cases op <;> first
      | rfl
      | exact congrArg some (setVz_feed _ _ _ _ _ _ _)
      | exact congrArg some (setVy_feed _ _ _ _)
  case store => exact store64_feed ..
  case store32 | stmxcsr => exact store32_feed ..
  case store8 => exact store8_feed ..
  case store16 => exact store16_feed ..
  case movdquStore => exact store128_feed ..
  case vmovdqu32Store | e5Store => exact store512_feed ..
  case evStore | e5ExtractStore => exact store256_feed ..
  case evLoad d _ | evMadd52Load _ d _ _ | evBroadcastLoad d _ | e5InsertLoad d _ _ _ | e5Load d _ | e5Broadcast d _ | evMaskAddQ _ d _ _ =>
    cases d <;> rfl
  case vmovdquLoad len _ _ | vbinLoad _ len _ _ _  => cases len <;> simp only [reduceExec, Option.map_map] <;> rfl
  case vmovdquStore len _ _ => cases len <;> first | exact store128_feed .. | exact store256_feed ..
  case alu op d src =>
    rw [Taint.execAlu_eq, Taint.execAlu_eq]
    exact map_bind _ fun b => map_map _ fun _ => by cases Taint.writes op <;> rfl
  case alu32 op d src =>
    rw [Taint.execAlu32_eq, Taint.execAlu32_eq]
    exact map_bind _ fun b => map_map _ fun _ => by cases Taint.writes op <;> rfl
  case shift op _ _ => cases op <;> exact map_ite (fun _ => rfl) fun _ => rfl
  case shift32 op _ _ => cases op <;> exact map_ite (fun _ => rfl) fun _ => rfl
  case rorx | rorx32 | shld | btr | movdquTbl | vmovdquTbl | vmovdqu32Tbl => exact map_ite (fun _ => rfl) fun _ => rfl
  case mulx _ _ src => cases src <;> first | rfl | exact map_map _ fun _ => rfl
  case adcx _ src | adox _ src =>
    cases src <;> simp only [execAdcx, execAdox] <;> first
      | rfl
      | exact map_bind _ fun _ => by first | exact map_map (o := g.cf) _ fun _ => rfl | exact map_map (o := g.of) _ fun _ => rfl
  case cmov c d src =>
    have go (t) : ((VG.X86_64.eval c g).map fun b => if b then (feed g U).setReg d t else feed g U) =
        ((VG.X86_64.eval c g).map fun b => if b then g.setReg d t else g).map (feed · U) :=
      map_map U fun b => by cases b <;> rfl
    cases src <;> simp only [execCmov, vg_eval_feed] <;> first | rfl | exact map_bind _ fun t => go t
  case kStore | kStore8 =>
    simp only [State.storeMasked512, State.storeMasked512B]
    exact map_ite (fun _ => rfl) fun _ => rfl
  case aluTbl op _ _ _ _ =>
    refine map_ite (fun _ => ?_) fun _ => rfl
    rw [Taint.execAluW_eq, Taint.execAluW_eq]
    exact map_map _ fun _ => by cases Taint.writes op <;> rfl
  case ldmxcsr => exact map_bind _ fun _ => map_ite (fun _ => rfl) fun _ => rfl
end Vg

theorem exec_fed {i : Instr} (still : isa.writesSp i = false) (s : State) (U) :
    exec i (fed s U) = (exec i s).map (fed · U) := by
  have vg (j : VG.X86_64.Instr) : ((VG.X86_64.exec j (fed s U).vg).map fun g => { fed s U with vg := g }) =
      ((VG.X86_64.exec j s.vg).map fun g => { s with vg := g }).map (fed · U) := by
    rw [show VG.X86_64.exec j (fed s U).vg = _ from vg_feed s.vg U j, Option.map_map, Option.map_map]; rfl
  have stored {o o' : Option Cpu} {F F' : Cpu → State} (h : o = o'.map (feed · U)) (h' : ∀ g, F (feed g U) = fed (F' g) U) :
      o.map F = (o'.map F').map (fed · U) := by subst h; cases o' <;> simp [h']
  have mapped {α} {o : Option α} {F F' : α → State} (h : ∀ g, F g = fed (F' g) U) :
      o.map F = (o.map F').map (fed · U) := by cases o <;> simp [h]
  cases i
  case push | pop | aluRsp | leaRsp | movRsp => cases still
  case sub8Mem => exact map_ite (fun _ => rfl) fun _ => mapped fun _ => rfl
  case notMem | vstoreQ | storeImm | orMem => exact stored (store64_feed ..) fun _ => rfl
  case vmovdStore => exact stored (store32_feed ..) fun _ => rfl
  case vpextrw => exact stored (store16_feed ..) fun _ => rfl
  case pextrb => exact map_ite (fun _ => stored (store8_feed ..) fun _ => rfl) fun _ => rfl
  case movdqaStore => exact map_ite (fun _ => stored (store128_feed ..) fun _ => rfl) fun _ => rfl
  case vmovdqaStore l _ _ =>
    cases l
    · exact map_ite (fun _ => stored (store128_feed ..) fun _ => rfl) fun _ => rfl
    · exact map_ite (fun _ => stored (store256_feed ..) fun _ => rfl) fun _ => rfl
  case vmovdqu8StoreK => exact stored (map_ite (fun _ => rfl) fun _ => rfl) fun _ => rfl
  case cmov c d r =>
    change ((eval c (feed s.vg U)).map _) = _
    rw [eval_feed]
    exact mapped fun b => by cases b <;> rfl
  case vbinSym l _ _ _ => cases l <;> simp only [exec, Option.map_map] <;> rfl
  case zv op => cases op <;> exact congrArg (fun g => some { s with vg := g }) (setVz_feed ..)
  case vmovdqu8MovZ => exact congrArg (fun g => some { s with vg := g }) (setVz_feed ..)
  case vmovdqu8Load | vmovdqu8LoadZ => exact mapped fun _ => congrArg (fun g => { s with vg := g }) (setVz_feed ..)
  case vpbroadcastqR | vpblendmq => exact congrArg (fun g => some { s with vg := g }) (setVy_feed ..)
  case rip op _ _ =>
    cases op
    case vmovdqa64 => exact mapped fun _ => congrArg (fun g => { s with vg := g }) (setVy_feed ..)
    case vbin l _ _ | vmovdqu l _ => cases l <;> exact mapped fun _ => rfl
    all_goals exact mapped fun _ => rfl
  case vmovdqaLoad l _ _ => cases l <;> exact map_ite (fun _ => mapped fun _ => rfl) fun _ => rfl
  all_goals first
    | rfl
    | exact mapped fun _ => rfl
    | exact map_ite (fun _ => rfl) fun _ => rfl
    | exact map_ite (fun _ => mapped fun _ => rfl) fun _ => rfl
    | exact vg _

theorem leaks_fed (i : Instr) (s : State) (U) : leaks i (fed s U) = leaks i s := by
  have src (x : VG.X86_64.Src) : VG.X86_64.srcAddrs (fed s U).vg x = VG.X86_64.srcAddrs s.vg x := by cases x <;> rfl
  have vg (j : VG.X86_64.Instr) : VG.X86_64.addrs j (fed s U).vg = VG.X86_64.addrs j s.vg := by
    cases j <;> first | rfl | exact src _
  cases h : quiet i with
  | true => rw [leaks_quiet h, leaks_quiet h]; cases i <;> first | rfl | exact vg _
  | false =>
    unfold quiet at h
    split at h
    · rfl
    · cases h

/-! ## A stream that starts with given words -/

/-- `ws`, then `V`. -/
def supply (ws : List (BitVec 64)) (V : Nat → BitVec 64) (n : Nat) : BitVec 64 :=
  if h : n < ws.length then ws[n] else V (n - ws.length)

@[simp] theorem supply_nil (V) : supply [] V = V := by funext n; simp [supply]

theorem supply_append (xs ys : List (BitVec 64)) (V) : supply (xs ++ ys) V = supply xs (supply ys V) := by
  funext n
  simp only [supply, List.length_append, List.getElem_append]
  repeat' split
  all_goals first | rfl | omega | skip
  congr 1; omega

theorem supply_drop (ws : List (BitVec 64)) (V) : (fun i => supply ws V (i + ws.length)) = V := by
  funext i
  rw [supply, dite_eq_right (by omega), Nat.add_sub_cancel]

theorem supply_zeros {n i : Nat} (V) (h : i < n) : supply (List.replicate n 0) V i = 0 := by
  simp [supply, h]

/-! ## The words a move of the stack pointer draws -/

/-- On zeros `f` moves `s` to a state that is `Kept`, leaving the words after
them. -/
def Draws (f : State → Option State) (s : State) : Prop :=
  ∃ n t, ∀ V, f (fed s (supply (List.replicate n 0) V)) = some (fed t V) ∧
    Kept (fed s (supply (List.replicate n 0) V)) (fed t V)

private theorem lose_congr {m : VG.Mem} {a : VG.Addr} {n : Nat} {u v : Nat → BitVec 64}
    (h : ∀ i < 2 * ((n + 7) / 8), u i = v i) : lose m a n u = lose m a n v := by
  funext x
  unfold lose
  dsimp only
  split
  · rw [h _ (by omega), h _ (by omega)]
  · rfl

/-- A move down draws nothing. -/
private theorem moveSp_down {s : State} {v : VG.Addr} (can : (moveSp s v).isSome)
    (down : v.toNat ≤ (s.vg.gpr .rsp).toNat) : ∃ t, ∀ V, moveSp (fed s V) v = some (fed t V) := by
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp can
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, claim, e⟩ := e
  have claim (V) : claimed (feed s.vg V) = some n := claim
  split at e
  · rename_i bounds
    refine ⟨t, fun V => ?_⟩
    cases e
    simp only [moveSp, fed, claim, Option.bind_some]
    exact ite_eq_left bounds
  · split at e
    · omega
    · cases e

theorem moveSp_draws {s : State} {v : VG.Addr} (can : (moveSp s v).isSome) : Draws (moveSp · v) s := by
  by_cases down : v.toNat ≤ (s.vg.gpr .rsp).toNat
  · obtain ⟨t, move⟩ := moveSp_down can down
    refine ⟨0, t, fun V => ⟨move _, fun q hq => absurd hq ?_⟩⟩
    rw [moveSp_rsp (move _)]
    change ¬ 8 * q < v.toNat - (s.vg.gpr .rsp).toNat
    omega
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp can
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, claim, e⟩ := e
  have claim (V) : claimed (feed s.vg V) = some n := claim
  split at e
  · omega
  split at e <;> cases e
  rename_i low up
  let d := v.toNat - (s.vg.gpr .rsp).toNat
  let after (m : VG.Mem) (U : Nat → BitVec 64) : State := { s with vg :=
    { s.vg.setReg .rsp v with wr := ⟨v, n - d⟩ :: s.vg.wr.tail, mem := m, unknowns := U } }
  refine ⟨2 * ((d + 7) / 8), after (lose s.vg.mem (s.vg.gpr .rsp) d fun _ => 0) s.vg.unknowns,
    fun V => ⟨?_, fun q hq => ?_⟩⟩
  · simp only [moveSp, fed, claim, Option.bind_some]
    refine (ite_eq_right low).trans ((ite_eq_left up).trans ?_)
    have drop := supply_drop (List.replicate (2 * ((d + 7) / 8)) 0) V
    rw [List.length_replicate] at drop
    have mem : lose s.vg.mem (s.vg.gpr .rsp) d (supply (List.replicate (2 * ((d + 7) / 8)) 0) V) =
        lose s.vg.mem (s.vg.gpr .rsp) d fun _ => 0 := lose_congr fun i hi => supply_zeros V hi
    have both := congr (congrArg (fun m U => some (after m U)) mem) drop
    exact both
  · refine supply_zeros V ?_
    change 8 * q < d at hq
    omega

/-- `h` follows a draw if it reads no unknown and leaves `rsp`. -/
private theorem Draws.bind {f : State → Option State} {h : State → Option State} {s : State} (d : Draws f s)
    (blind : ∀ t V, h (fed t V) = (h t).map (fed · V))
    (rsp : ∀ t u, h t = some u → u.vg.gpr .rsp = t.vg.gpr .rsp)
    (can : ∀ U, ((f (fed s U)).bind h).isSome) : Draws (fun s => (f s).bind h) s := by
  obtain ⟨n, t, d⟩ := d
  have ok := can (supply (List.replicate n 0) fun _ => 0)
  rw [(d _).1, Option.bind_some, blind, Option.isSome_map] at ok
  obtain ⟨u, step⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨n, u, fun V => ⟨?_, fun q hq => (d V).2 q ?_⟩⟩
  · dsimp only
    rw [(d V).1, Option.bind_some, blind, step]; rfl
  · rw [← show (fed u V).vg.gpr .rsp = (fed t V).vg.gpr .rsp from rsp t u step]
    exact hq

private theorem Draws.of {f g : State → Option State} {s : State} (d : Draws f s)
    (same : ∀ U, g (fed s U) = f (fed s U)) : Draws g s :=
  have ⟨n, t, d⟩ := d
  ⟨n, t, fun V => ⟨(same _).trans (d V).1, (d V).2⟩⟩

theorem exec_draws {i : Instr} {s : State} (moves : isa.writesSp i = true)
    (can : ∀ U, (exec i (fed s U)).isSome) : Draws (exec i) s := by
  have go {v} (can : (moveSp s v).isSome) := moveSp_draws can
  cases i <;> first | cases moves; done | skip
  case leaRsp | movRsp => exact (go (can s.vg.unknowns)).of fun _ => rfl
  case push r =>
    by_cases sp : r = .rsp
    · have := can s.vg.unknowns; simp [exec, sp] at this
    let h (t : State) := (t.vg.store64 (t.vg.gpr .rsp) (s.vg.gpr r)).map fun g => { t with vg := g }
    have eq (U) : exec (.push r) (fed s U) = (moveSp (fed s U) (s.vg.gpr .rsp - 8)).bind h := ite_eq_right sp
    refine Draws.of (.bind (h := h) (go ?_) (fun t V => ?_) (fun t u e => ?_) fun U => eq U ▸ can U) eq
    · exact Option.isSome_of_isSome_bind (eq _ ▸ can s.vg.unknowns)
    · simp only [h]
      rw [show (fed t V).vg.store64 ((fed t V).vg.gpr .rsp) (s.vg.gpr r) = _ from store64_feed t.vg V _ _,
        Option.map_map, Option.map_map]; rfl
    · obtain ⟨g, store, rfl⟩ := Option.map_eq_some_iff.mp e
      unfold VG.X86_64.State.store64 at store
      split at store <;> cases store; rfl
  case pop r =>
    by_cases sp : r = .rsp
    · have := can s.vg.unknowns; simp [exec, sp] at this
    cases load : s.vg.load64 (s.vg.gpr .rsp) with
    | none => have := can s.vg.unknowns; simp [exec, sp, fed, feed, load] at this
    | some v =>
      let h (t : State) := some { t with vg := t.vg.setReg r v }
      have eq (U) : exec (.pop r) (fed s U) = (moveSp (fed s U) (s.vg.gpr .rsp + 8)).bind h := by
        refine (ite_eq_right sp).trans ?_
        rw [show (fed s U).vg.load64 ((fed s U).vg.gpr .rsp) = _ from load, Option.bind_some, Option.map_eq_bind]; rfl
      refine Draws.of (.bind (h := h) (go ?_) (fun t V => rfl) (fun t u e => ?_) fun U => eq U ▸ can U) eq
      · exact Option.isSome_of_isSome_bind (eq _ ▸ can s.vg.unknowns)
      · cases e; exact ite_eq_right (Ne.symm sp)
  case aluRsp op v =>
    by_cases ok : op = .add ∨ op = .sub ∨ op = .and
    · cases step : VG.X86_64.exec (.alu op .rsp (.imm v)) s.vg with
      | none => have := can s.vg.unknowns; simp [exec, ok, fed, feed, step] at this
      | some g =>
        have eq (U) : exec (.aluRsp op v) (fed s U) =
            moveSp (fed { s with vg := s.vg.setFlags g.cf g.of g.zf g.sf } U) (g.gpr .rsp) := by
          refine (ite_eq_left ok).trans ?_
          rw [show VG.X86_64.exec _ (fed s U).vg = _ from vg_feed s.vg U _, step]; rfl
        obtain ⟨n, t, d⟩ := moveSp_draws (s := { s with vg := s.vg.setFlags g.cf g.of g.zf g.sf }) (v := g.gpr .rsp)
          (eq s.vg.unknowns ▸ can _)
        exact ⟨n, t, fun V => ⟨(eq _).trans (d V).1, (d V).2⟩⟩
    · have := can s.vg.unknowns; simp [exec, ok] at this

/-- A call draws the address it pushes, and nothing where the stack is
`Clear`. -/
theorem call_draws {s : State} (ra : BitVec 64) (clear : Clear s) (can : ∀ U, (call (fed s U)).isSome) :
    (s.vg.gpr .rsp - 8).toNat + 8 = (s.vg.gpr .rsp).toNat ∧
    ∃ t, t.vg.gpr .rsp = s.vg.gpr .rsp - 8 ∧ ∀ V, call (fed s (supply [ra] V)) = some (fed t V) := by
  have move : (moveSp s (s.vg.gpr .rsp - 8)).isSome := Option.isSome_of_isSome_bind (can s.vg.unknowns)
  have low : 8 ≤ (s.vg.gpr .rsp).toNat := by
    obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp move
    simp only [moveSp, Option.bind_eq_some_iff] at e
    obtain ⟨n, claim, -⟩ := e
    unfold claimed at claim
    split at claim <;> try contradiction
    rename_i wr
    split at claim <;> try contradiction
    rename_i top
    have := clear.2 _ (by rw [wr]; rfl)
    have := clear.1
    rw [← top]; omega
  have down : (s.vg.gpr .rsp - 8).toNat + 8 = (s.vg.gpr .rsp).toNat := by bv_omega
  refine ⟨down, ?_⟩
  obtain ⟨m, move⟩ := moveSp_down move (by omega)
  have eq (V) : call (fed s (supply [ra] V)) =
      (m.vg.store64 (m.vg.gpr .rsp) ra).map fun g => fed { m with vg := g } V := by
    simp only [call]
    rw [show moveSp (fed s (supply [ra] V)) ((fed s (supply [ra] V)).vg.gpr .rsp - 8) = _ from move _, Option.bind_some,
      show (fed m (supply [ra] V)).vg.store64 _ _ = _ from store64_feed m.vg _ _ _, Option.map_map]
    have drop : (fun n => supply [ra] V (n + 1)) = V := supply_drop [ra] V
    exact congrArg (fun U => (m.vg.store64 (m.vg.gpr .rsp) ra).map fun g => fed { m with vg := g } U) drop
  have ok := can (supply [ra] s.vg.unknowns)
  rw [eq, Option.isSome_map] at ok
  obtain ⟨g, store⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨{ m with vg := g }, ?_, fun V => by rw [eq, store]; rfl⟩
  have to := moveSp_rsp (move s.vg.unknowns)
  unfold VG.X86_64.State.store64 at store
  split at store <;> cases store
  exact to

theorem ret_draws {u v : State} (can : (ret u v).isSome) : Draws (ret u) v := by
  have cond : _ := (Option.isSome_iff_exists.mp can).choose_spec
  unfold ret at cond
  split at cond <;> try contradiction
  rename_i same
  exact (moveSp_draws (v := v.vg.gpr .rsp + 8) (by rw [cond]; rfl)).of fun U => ite_eq_left same

/-! ## A stream for a whole routine -/

variable {L : Linkage} {prog : Program} [Kraken.WellFormedLayout prog] {code : VG.Prog observed}
    {a b : Int64} {s : State}

/-- The words `R` draws from `s`, whatever follows them. -/
def Serves (R : Rel) (s : State) : Prop :=
  ∃ ws l m t, ∀ V, R (fed s (supply ws V)) l m (fed t V)

/-- `code` runs from `s` whatever the unknowns. -/
def Always (code : VG.Prog observed) (s : State) : Prop :=
  ∀ U, ∃ l t, VG.Exec observed code (fed s U) l t

theorem Steps.serve {items : List Instr}
    (h : ∀ U, (VG.execBlock observed items (fed s U)).isSome) : Serves (Steps L items) s := by
  induction items generalizing s with
  | nil => exact ⟨[], [], [], s, fun V => by rw [supply_nil]; exact .nil⟩
  | cons i items ih =>
    have can U : (exec i (fed s U)).isSome := by
      have := h U
      rw [VG.execBlock] at this
      split at this
      · contradiction
      · rename_i step; exact Option.isSome_iff_exists.mpr ⟨_, step⟩
    obtain ⟨ws, u, step⟩ : ∃ ws u, ∀ V, exec i (fed s (supply ws V)) = some (fed u V) ∧
        (isa.writesSp i = true → Kept (fed s (supply ws V)) (fed u V)) := by
      cases moves : isa.writesSp i with
      | true =>
        obtain ⟨n, u, step⟩ := exec_draws moves can
        exact ⟨_, u, fun V => ⟨(step V).1, fun _ => (step V).2⟩⟩
      | false =>
        have ok := can s.vg.unknowns
        rw [exec_fed moves, Option.isSome_map] at ok
        obtain ⟨u, step⟩ := Option.isSome_iff_exists.mp ok
        exact ⟨[], u, fun V => ⟨by rw [supply_nil, exec_fed moves, step]; rfl, nofun⟩⟩
    obtain ⟨ws', l, m, t, rest⟩ := ih (s := u) fun U => by
      have := h (supply ws U)
      rw [VG.execBlock, show observed.exec i _ = _ from (step U).1] at this
      simpa using this
    refine ⟨ws ++ ws', (leaks i s).map .addr ++ l, L.expose i (leaks i s) ++ m, t, fun V => ?_⟩
    have here := step (supply ws' V)
    have := Steps.cons (L := L) here.1 here.2 (rest V)
    rw [leaks_fed] at this
    rwa [supply_append]

/-- Lists drawn one after another. -/
private def taken (w : Nat → List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 => w 0 ++ taken (fun i => w (i + 1)) k

private theorem taken_same : ∀ (w : Nat → List (BitVec 64)) (k k' n : Nat) {v v'}, (taken w k)[n]? = some v →
    (taken w k')[n]? = some v' → v = v'
  | _, 0, _, _, _, _, h, _ | _, _ + 1, 0, _, _, _, _, h => nomatch h
  | w, k + 1, k' + 1, n, v, v', h, h' => by
    simp only [taken, List.getElem?_append] at h h'
    split at h
    · rename_i lt
      rw [ite_eq_left lt, h] at h'
      exact Option.some.inj h'
    · rename_i ge
      rw [ite_eq_right ge] at h'
      exact taken_same _ k k' _ h h'

/-- The stream that serves infinitely many draws. -/
private noncomputable def limit (w : Nat → List (BitVec 64)) (n : Nat) : BitVec 64 :=
  open Classical in if h : ∃ v k, (taken w k)[n]? = some v then h.choose else 0

private theorem limit_eq {w n k v} (h : (taken w k)[n]? = some v) : limit w n = v := by
  have ex : ∃ v k, (taken w k)[n]? = some v := ⟨v, k, h⟩
  rw [limit, dite_eq_left ex]
  obtain ⟨k', h'⟩ := ex.choose_spec
  exact taken_same w k' k n h' h

private theorem limit_supply (w) : limit w = supply (w 0) (limit fun i => w (i + 1)) := by
  funext n
  unfold supply
  split
  · rename_i lt
    exact limit_eq (k := 1) (by simp [taken, lt])
  · rename_i ge
    by_cases ex : ∃ v k, (taken (fun i => w (i + 1)) k)[n - (w 0).length]? = some v
    · obtain ⟨v, k, h⟩ := ex
      rw [limit_eq h]
      refine limit_eq (k := k + 1) ?_
      rw [taken, List.getElem?_append_right (by omega)]
      exact h
    · rw [limit, limit, dite_eq_right ex, dite_eq_right]
      rintro ⟨v, k, h⟩
      cases k with
      | zero => cases h
      | succ k =>
        rw [taken, List.getElem?_append_right (by omega)] at h
        exact ex ⟨v, k, h⟩

/-- If every pass of a loop is served, no endless run of them is: the stream
that supplied it would have no execution. -/
theorem Laps.serve {x : VG.Prog observed} {c : Cond} {flip : Bool} {R : Rel} {s : State}
    (source : ∀ {s l m t}, R s l m t → VG.Exec observed x s l t)
    (body : ∀ {s}, (x.calls ≠ [] → Clear s) → Always x s → Serves R s)
    (clear : x.calls ≠ [] → Clear s) (h : Always (.loop x c) s) : Serves (Laps c flip R) s := by
  have pass {s} (h : Always (.loop x c) s) : Always x s := fun U => by
    obtain ⟨_, _, e⟩ := h U
    cases e with
    | loopExit e _ | loopNext e _ _ => exact ⟨_, _, e⟩
  let On (s : State) := (x.calls ≠ [] → Clear s) ∧ Always (.loop x c) s ∧ ¬ Serves (Laps c flip R) s
  let Again (ws : List (BitVec 64)) (s u : State) : Prop :=
    (∃ l m, ∀ V, R (fed s (supply ws V)) l m (fed u V)) ∧ eval c u.vg = some true
  refine Classical.byContradiction fun stuck => ?_
  have next : ∀ s : { s // On s },
      ∃ ws, ∃ u : { s // On s }, Again ws s.1 u.1 := by
    rintro ⟨s, clear, h, stuck⟩
    obtain ⟨ws, l, m, u, run⟩ := body clear (pass h)
    have each (V) : (eval c u.vg = some false) ∨
        (eval c u.vg = some true ∧ ∃ l t, VG.Exec observed (.loop x c) (fed u V) l t) := by
      obtain ⟨_, _, e⟩ := h (supply ws V)
      cases e with
      | loopExit e test =>
        obtain ⟨-, rfl⟩ := VG.Exec.det (source (run V)) e
        exact .inl ((eval_feed u.vg V c).symm.trans test)
      | loopNext e test rest =>
        obtain ⟨-, rfl⟩ := VG.Exec.det (source (run V)) e
        exact .inr ⟨(eval_feed u.vg V c).symm.trans test, _, _, rest⟩
    rcases each s.vg.unknowns with test | ⟨test, _⟩
    · exact absurd ⟨ws, l ++ [.branch false], m ++ [.branch flip], u, fun V => .exit (run V) ((eval_feed u.vg V c).trans test)⟩ stuck
    have next : Always (.loop x c) u := fun V => by
      rcases each V with no | ⟨_, e⟩
      · rw [test] at no; cases no
      · exact e
    refine ⟨ws, ⟨u, fun called => (Exec.keeps (source (run s.vg.unknowns))).clear (clear called), next, fun ⟨ws', l', m', t, rest⟩ => stuck ?_⟩, ⟨l, m, run⟩, test⟩
    refine ⟨ws ++ ws', l ++ .branch true :: l', m ++ .branch (!flip) :: m', t, fun V => ?_⟩
    rw [supply_append]
    exact .again (run _) ((eval_feed u.vg _ c).trans test) (rest V)
  let draw s := (next s).choose
  let step s := (next s).choose_spec.choose
  have again s : Again (draw s) s.1 (step s).1 := (next s).choose_spec.choose_spec
  let from_ : Nat → { s // On s } :=
    fun n => n.rec ⟨s, clear, h, stuck⟩ fun _ => step
  have endless {code s l t} (e : VG.Exec observed code s l t) : code = .loop x c →
      ∀ f : Nat → { s // On s },
        (∀ n, f (n + 1) = step (f n)) → s = fed (f 0).1 (limit fun n => draw (f n)) → False := by
    induction e with
    | loopExit e test =>
      rintro ⟨⟩ f chain rfl
      obtain ⟨⟨_, _, run⟩, on⟩ := again (f 0)
      rw [limit_supply] at e
      obtain ⟨-, rfl⟩ := VG.Exec.det (source (run _)) e
      exact nomatch test.symm.trans ((eval_feed _ _ c).trans on)
    | loopNext e _ rest _ ih =>
      rintro ⟨⟩ f chain rfl
      obtain ⟨⟨_, _, run⟩, _⟩ := again (f 0)
      rw [limit_supply] at e
      obtain ⟨-, rfl⟩ := VG.Exec.det (source (run _)) e
      exact ih rfl (fun n => f (n + 1)) (fun n => chain _) (by rw [chain])
    | _ => intro h; cases h
  obtain ⟨_, _, e⟩ := h (limit fun n => draw (from_ n))
  exact endless e rfl from_ (fun _ => rfl) rfl

/-- The machine follows a routine that runs whatever the unknowns, on the
words `Serves` finds. A call needs the stack `Clear` below it. -/
theorem Places.serve (d : Places L prog code a b) (clear : code.calls ≠ [] → Clear s) (h : Always code s) :
    Serves d.run s := by
  induction d generalizing s with
  | block =>
    exact Steps.serve fun U => by
      obtain ⟨_, _, e⟩ := h U
      cases e with
      | block e => exact Option.isSome_iff_exists.mpr ⟨_, e⟩
  | seq x y ihx ihy =>
    obtain ⟨ws, l, m, u, first⟩ := ihx (fun called => clear (by simp [VG.Code.calls, called])) fun U => by
      obtain ⟨_, _, e⟩ := h U
      cases e with
      | seq p _ => exact ⟨_, _, p⟩
    obtain ⟨ws', l', m', t, second⟩ := ihy
      (fun called => (Exec.keeps (x.source (first s.vg.unknowns))).clear (clear (by simp [VG.Code.calls, called])))
      fun U => by
        obtain ⟨_, _, e⟩ := h (supply ws U)
        cases e with
        | seq p q =>
          obtain ⟨-, rfl⟩ := VG.Exec.det (x.source (first U)) p
          exact ⟨_, _, q⟩
    exact ⟨ws ++ ws', l ++ l', m ++ m', t, fun V => by rw [supply_append]; exact .mk (first _) (second V)⟩
  | @ite c x y a yes no b flip test dx dy ihx ihy =>
    have test (U) := eval_feed s.vg U c
    cases bit : eval c s.vg with
    | none =>
      obtain ⟨_, _, e⟩ := h s.vg.unknowns
      cases e with
      | iteT e _ | iteF e _ => exact nomatch bit.symm.trans e
    | some bit' => cases bit' with
      | true =>
        obtain ⟨ws, l, m, t, run⟩ := ihx (fun called => clear (by simp [VG.Code.calls, called])) fun U => by
          obtain ⟨_, _, e⟩ := h U
          cases e with
          | iteT _ e => exact ⟨_, _, e⟩
          | iteF e _ => exact nomatch bit.symm.trans ((test U).symm.trans e)
        exact ⟨ws, _, _, t, fun V => .mk true ((test _).trans bit) (run V)⟩
      | false =>
        obtain ⟨ws, l, m, t, run⟩ := ihy (fun called => clear (by simp [VG.Code.calls, called])) fun U => by
          obtain ⟨_, _, e⟩ := h U
          cases e with
          | iteF _ e => exact ⟨_, _, e⟩
          | iteT e _ => exact nomatch bit.symm.trans ((test U).symm.trans e)
        exact ⟨ws, _, _, t, fun V => .mk false ((test _).trans bit) (run V)⟩
  | loop _ _ body _ ih => exact Laps.serve body.source ih clear h
  | @call name x _ ra _ _ _ _ _ _ _ _ _ body _ ih =>
    have clear := clear (by simp [VG.Code.calls])
    obtain ⟨down, u, sp, enter⟩ := call_draws ra.toBitVec clear fun U => by
      obtain ⟨_, _, e⟩ := h U
      cases e with
      | call e _ _ => exact Option.isSome_iff_exists.mpr ⟨_, e⟩
    have parts (U) : ∃ l v, VG.Exec observed x (fed u U) l v ∧ (ret u v).isSome := by
      obtain ⟨_, _, e⟩ := h (supply [ra.toBitVec] U)
      cases e with
      | call e r back =>
        cases (enter U).symm.trans e
        exact ⟨_, _, r, Option.isSome_iff_exists.mpr ⟨_, back⟩⟩
    obtain ⟨ws, l, m, v, run⟩ := ih (s := u) (fun _ => (call_keeps (enter s.vg.unknowns)).clear clear)
      fun U => have ⟨l, v, e, _⟩ := parts U; ⟨l, v, e⟩
    obtain ⟨_, _, r, back⟩ := parts (supply ws v.vg.unknowns)
    obtain ⟨-, rfl⟩ := VG.Exec.det (body.source (run _)) r
    obtain ⟨n, t, leave⟩ := ret_draws (u := u) (v := v) back
    have same : v.vg.gpr .rsp = u.vg.gpr .rsp := by
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.mp back
      unfold ret at e
      split at e <;> try contradiction
      rename_i same; exact same.1
    have after : t.vg.gpr .rsp = v.vg.gpr .rsp + 8 := by
      have e := (leave s.vg.unknowns).1
      unfold ret at e
      split at e <;> try contradiction
      have to := moveSp_rsp e
      exact to
    have up : (v.vg.gpr .rsp + 8).toNat = (v.vg.gpr .rsp).toNat + 8 := by rw [same, sp]; bv_omega
    refine ⟨ra.toBitVec :: ws ++ List.replicate n 0, [.addr (s.vg.gpr .rsp - 8)] ++ l ++ [.addr (v.vg.gpr .rsp)],
      [.addr (s.vg.gpr .rsp - 8)] ++ m ++ [.addr (v.vg.gpr .rsp), .addr ra.toBitVec], t, fun V => ?_⟩
    rw [supply_append, show ra.toBitVec :: ws = [ra.toBitVec] ++ ws from rfl, supply_append]
    refine Calls.mk (v := fed v (supply (List.replicate n 0) V)) (enter _) (run _) (leave V).1 rfl ?_ ((leave V).2 0 ?_) ?_
    · change (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat; omega
    · change 8 * 0 < (t.vg.gpr .rsp).toNat - (v.vg.gpr .rsp).toNat; rw [after]; omega
    · change (v.vg.gpr .rsp).toNat < (v.vg.gpr .rsp + 8).toNat; omega

/-- Some choice of unknowns gives a run the machine follows, and a proof for
every choice covers that one. -/
theorem Places.follows {code : VG.Prog isa} (d : Places L prog code a b) {Post : (Nat → BitVec 64) → State → Prop}
    (clear : code.calls ≠ [] → Clear s) (proven : ∀ U, ∃ l t, VG.Exec isa code (fed s U) l t ∧ Post U t) :
    ∃ U l m t, d.run (fed s U) l m t ∧ Post U t := by
  have retrace {U l t} (e : VG.Exec isa code (fed s U) l t) : ∃ m, VG.Exec observed code (fed s U) m t :=
    have ⟨m, e, _⟩ := Exec.retrace (f := addrs) (f' := leaks) (fun _ h s => (leaks_quiet h s).symm) e
    ⟨m, e⟩
  obtain ⟨ws, l, m, t, run⟩ := d.serve clear fun U =>
    have ⟨_, t, e, _⟩ := proven U
    have ⟨m, e⟩ := retrace e
    ⟨m, t, e⟩
  obtain ⟨_, _, e, post⟩ := proven (supply ws s.vg.unknowns)
  obtain ⟨_, e⟩ := retrace e
  obtain ⟨-, rfl⟩ := VG.Exec.det (d.source (run _)) e
  exact ⟨_, l, m, _, run _, post⟩

/-- info: 'Rind.X86_64.Ground.Places.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Places.follows

end Rind.X86_64.Ground
