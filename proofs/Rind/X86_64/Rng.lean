module
public import Rind.X86_64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Random sources on x86_64

`DrawsAt` records one buffer length and a state invariant preserved on each
draw. A failed draw returns `RngFailed`. `drawKey` is the loop each NIST curve
draws a private key with.
-/

namespace rind.x86_64

/-- The translated system source has unit state. Repeated calls on the
same input in this model return the same result. -/
theorem system_random_draw (s : Slice U8) (hf : ∃ r, getrandom.fill s = ok r) :
    ∃ d, (∀ rng, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill rng s = ok d) ∧
      ∀ e, d.1 = .Err e → e = .RngFailed := by
  obtain ⟨⟨r, out⟩, hf⟩ := hf
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rcases r with _ | e
  · exact ⟨(.Ok (), (), out), fun _ => by simp [hf, core.result.Result.map_err], by simp⟩
  · exact ⟨(.Err .RngFailed, (), out), fun _ => by
      simp [hf, core.result.Result.map_err,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once],
      by simp⟩

/-- A scalar draw from a fresh buffer preserves the generator invariant,
including across rejection and the next nonce attempt. -/
def DrawsAt {T : Type} (inst : mid.rng.RandomSource T) (n : Usize) (Inv : T → Prop) : Prop :=
  ∀ rng, Inv rng → inst.fill rng (Array.repeat n 0#u8).to_slice ⦃ r =>
    (∀ e, r.1 = .Err e → e = .RngFailed) ∧ Inv r.2.1 ⦄

theorem system_scalar_draw {n : Usize} (hf : getrandom.Returns n) :
    ∃ d, (∀ rng, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill rng
      (Array.repeat n 0#u8).to_slice = ok d) ∧ ∀ e, d.1 = .Err e → e = .RngFailed := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact system_random_draw _ ⟨(r, out), hr⟩

theorem system_draws_at {n : Usize} (hf : getrandom.Returns n) :
    DrawsAt mid.rng.SystemRandom.Insts.RindMidRngRandomSource n (fun _ => True) := by
  obtain ⟨d, hd, herr⟩ := system_scalar_draw hf
  intro rng _
  simp only [hd, WP.spec_ok]
  exact ⟨herr, trivial⟩

/-! ## Drawing a private key

Each NIST curve's `PrivateKey::generate` draws up to 64 times, until its
constructor accepts a draw. `loop_eq_drawKey` shows the translated loop is
`drawKey`, so its proofs follow one recursion instead of three loops. -/

/-- Up to `n` draws of `N` bytes, until `read` accepts one. -/
def drawKey {K T : Type} (inst : mid.rng.RandomSource T) (N : Usize)
    (read : Std.Array U8 N → Result (core.result.Result K error.Error)) :
    Nat → T → Result (core.result.Result K error.Error × T)
  | 0, rng => ok (.Err .RngFailed, rng)
  | n + 1, rng => do
    let (r, rng, s) ← inst.fill rng (Array.repeat N 0#u8).to_slice
    match r with
    | .Err e => ok (.Err e, rng)
    | .Ok _ => do
      let k ← read ((Array.repeat N 0#u8).from_slice s)
      match k with
      | .Ok k => ok (.Ok k, rng)
      | .Err _ => drawKey inst N read n rng

private theorem next_i32 (iter : core.ops.range.Range I32) (n : Nat)
    (hn : iter.start.val + n = iter.end.val) :
    match n with
    | 0 => core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (none, iter)
    | n + 1 => ∃ i iter', core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some i, iter') ∧
        iter'.start.val + n = iter'.end.val := by
  have hb := iter.end.hBounds
  cases n with
  | zero =>
    simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep]
    have h : core.cmp.impls.PartialOrdI32.lt iter.start iter.end = false := by
      simp only [core.cmp.impls.PartialOrdI32.lt, decide_eq_false_iff_not]
      scalar_tac
    simp [h]
  | succ n =>
    simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
      core.iter.range.IScalarStep.forward_checked]
    have h : core.cmp.impls.PartialOrdI32.lt iter.start iter.end = true := by
      simp only [core.cmp.impls.PartialOrdI32.lt, decide_eq_true_iff]
      scalar_tac
    have hmax : iter.start.val + (1#usize).val ≤ IScalar.max .I32 := by scalar_tac
    simp only [liftFun2, h, bind_ok, ↓reduceIte, hmax, ↓reduceDIte]
    exact ⟨_, _, rfl, by simp; omega⟩

/-- Writing back a slice of an array's own bytes leaves it. -/
theorem from_slice_twice {N : Usize} (a : Std.Array U8 N) (s : Slice U8) :
    (a.from_slice s).from_slice (a.from_slice s).to_slice = a.from_slice s := by
  simp [Array.from_slice, Array.to_slice]

/-- A translated loop whose body draws and reads as `drawKey` does is `drawKey`,
of as many draws as its range has left. -/
theorem loop_eq_drawKey {K T : Type} (inst : mid.rng.RandomSource T) (N : Usize)
    (read : Std.Array U8 N → Result (core.result.Result K error.Error))
    (body : core.ops.range.Range I32 × T →
      Result (ControlFlow (core.ops.range.Range I32 × T) (core.result.Result K error.Error × T)))
    (hbody : ∀ iter rng, body (iter, rng) = do
      let (o, iter) ← core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
      match o with
      | none => ok (.done (.Err .RngFailed, rng))
      | some _ => do
        let (r, rng, s) ← inst.fill rng (Array.repeat N 0#u8).to_slice
        match r with
        | .Err e => ok (.done (.Err e, rng))
        | .Ok _ => do
          let k ← read ((Array.repeat N 0#u8).from_slice s)
          match k with
          | .Ok k => ok (.done (.Ok k, rng))
          | .Err _ => ok (.cont (iter, rng)))
    (n : Nat) (iter : core.ops.range.Range I32) (hn : iter.start.val + n = iter.end.val) (rng : T) :
    loop body (iter, rng) = drawKey inst N read n rng := by
  induction n generalizing iter rng with
  | zero =>
    rw [loop, hbody, next_i32 iter 0 hn]
    simp [drawKey]
  | succ n ih =>
    obtain ⟨i, iter', hi, hn'⟩ := next_i32 iter (n + 1) hn
    rw [loop, hbody, hi, drawKey]
    simp only [bind_ok, uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun ⟨r, rng', s⟩ => ?_)
    rcases r with _ | e
    · simp only [uncurry_apply_pair, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun k => ?_)
      rcases k with k | e
      · simp
      · simpa using ih iter' hn' rng'
    · simp

/-- If each accepted draw makes a key in `P`, so does the loop, and it refuses
only with `RngFailed`. -/
theorem drawKey_spec {K T : Type} (inst : mid.rng.RandomSource T) {N : Usize}
    {read : Std.Array U8 N → Result (core.result.Result K error.Error)} {Inv : T → Prop} {P : K → Prop}
    (hd : DrawsAt inst N Inv) (hr : ∀ a, read a ⦃ r => ∀ k, r = .Ok k → P k ⦄) (n : Nat) (rng : T)
    (hrng : Inv rng) :
    drawKey inst N read n rng ⦃ res =>
      ((∀ k, res.1 = .Ok k → P k) ∧ ∀ e, res.1 = .Err e → e = .RngFailed) ∧ Inv res.2 ⦄ := by
  induction n generalizing rng with
  | zero => simp [drawKey, hrng]
  | succ n ih =>
    rw [drawKey]
    apply WP.spec_bind (hd rng hrng)
    rintro ⟨r, rng1, s⟩ ⟨he, hn⟩
    rcases r with _ | e
    · apply WP.spec_bind (hr _)
      intro r hk
      rcases r with k | e
      · simpa [WP.spec_ok, hn] using hk k rfl
      · exact ih rng1 hn
    · simpa [WP.spec_ok, hn] using he e rfl

/-- How `n` draws from the `i`th on end: with a key of the first valid one,
unless a draw fails first, and refused if none is valid. -/
def FirstKey {K : Type} {N : Usize} (valid : Std.Array U8 N → Prop) (holds : Std.Array U8 N → K → Prop)
    (draws : Nat → core.result.Result Unit error.Error × Std.Array U8 N) (i : Nat) :
    Nat → core.result.Result K error.Error → Prop
  | 0, r => r = .Err .RngFailed
  | n + 1, r =>
    match (draws i).1 with
    | .Err e => r = .Err e
    | .Ok _ => (valid (draws i).2 ∧ ∃ k, r = .Ok k ∧ holds (draws i).2 k) ∨
        (¬ valid (draws i).2 ∧ FirstKey valid holds draws (i + 1) n r)

/-- The loop's key is of the first valid draw, for any source, whose `i`th draw
leaves it in state `rngs (i + 1)`. -/
theorem drawKey_first {K T : Type} (inst : mid.rng.RandomSource T) {N : Usize}
    {read : Std.Array U8 N → Result (core.result.Result K error.Error)}
    {valid : Std.Array U8 N → Prop} {holds : Std.Array U8 N → K → Prop}
    (hr : ∀ a, read a ⦃ r => (valid a ∧ ∃ k, r = .Ok k ∧ holds a k) ∨ (¬ valid a ∧ ∃ e, r = .Err e) ⦄)
    (rngs : Nat → T) (draws : Nat → core.result.Result Unit error.Error × Std.Array U8 N)
    (hd : ∀ i, inst.fill (rngs i) (Array.repeat N 0#u8).to_slice =
      ok ((draws i).1, rngs (i + 1), (draws i).2.to_slice)) (n i : Nat) :
    drawKey inst N read n (rngs i) ⦃ res => FirstKey valid holds draws i n res.1 ⦄ := by
  induction n generalizing i with
  | zero => simp [drawKey, FirstKey]
  | succ n ih =>
    rw [drawKey, hd, bind_ok]
    simp only [FirstKey]
    rcases (draws i).1 with _ | e
    · simp only
      have hs : (Array.repeat N 0#u8).from_slice (draws i).2.to_slice = (draws i).2 := by
        simp [Array.from_slice, Array.to_slice]
      simp only [uncurry_apply_pair, hs]
      apply WP.spec_bind (hr _)
      rintro r (⟨hv, k, rfl, hk⟩ | ⟨hv, e, rfl⟩)
      · simp only [WP.spec_ok]
        exact .inl ⟨hv, k, rfl, hk⟩
      · exact WP.spec_mono (ih (i + 1)) fun _ h => .inr ⟨hv, h⟩
    · simp

/-- What a loop over the system source returns, given its first draw. The model
of `getrandom::fill` is a function of its buffer, so it says nothing of what a
redraw returns: the last case claims only that a key is of some valid draw. -/
def SystemKey {K : Type} {N : Usize} (valid : Std.Array U8 N → Prop) (holds : Std.Array U8 N → K → Prop)
    (r : core.result.Result Unit getrandom.error.Error) (a : Std.Array U8 N)
    (key : core.result.Result K error.Error) : Prop :=
  match r with
  | .Err _ => key = .Err .RngFailed
  | .Ok _ => (valid a ∧ ∃ k, key = .Ok k ∧ holds a k) ∨
      (¬ valid a ∧ (key = .Err .RngFailed ∨ ∃ b k, valid b ∧ key = .Ok k ∧ holds b k))

theorem drawKey_system {K : Type} {N : Usize}
    {read : Std.Array U8 N → Result (core.result.Result K error.Error)}
    {valid : Std.Array U8 N → Prop} {holds : Std.Array U8 N → K → Prop}
    (hr : ∀ a, read a ⦃ r => (valid a ∧ ∃ k, r = .Ok k ∧ holds a k) ∨ (¬ valid a ∧ ∃ e, r = .Err e) ⦄)
    {r : core.result.Result Unit getrandom.error.Error} {out : Slice U8}
    (hf : getrandom.fill (Array.repeat N 0#u8).to_slice = ok (r, out)) (n : Nat) :
    drawKey mid.rng.SystemRandom.Insts.RindMidRngRandomSource N read (n + 1) () ⦃ res =>
      SystemKey valid holds r ((Array.repeat N 0#u8).from_slice out) res.1 ⦄ := by
  have hl : out.length = N.val := by simpa [Slice.length] using getrandom.fill_length hf
  have hs : ((Array.repeat N 0#u8).from_slice out).to_slice = out := by
    simp only [Slice.length] at hl
    apply Slice.ext
    rw [Array.val_to_slice, Array.from_slice_val _ _ hl]
  let d : core.result.Result Unit error.Error × Std.Array U8 N :=
    (match r with | .Ok _ => .Ok () | .Err _ => .Err .RngFailed, (Array.repeat N 0#u8).from_slice out)
  have hd : mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () (Array.repeat N 0#u8).to_slice =
      ok (d.1, (), d.2.to_slice) := by
    simp only [mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill, hf, bind_ok, d, hs]
    rcases r with _ | e <;> simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  apply WP.spec_mono (drawKey_first _ hr (fun _ => ()) (fun _ => d) (fun _ => hd) (n + 1) 0)
  rintro ⟨key, _⟩ h
  simp only [FirstKey, SystemKey, d] at h ⊢
  rcases r with _ | e
  · rcases h with h | ⟨hv, h⟩
    · exact .inl h
    · refine .inr ⟨hv, .inl ?_⟩
      generalize 0 + 1 = i at h
      clear hd
      induction n generalizing i with
      | zero => exact h
      | succ n ih =>
        rcases h with ⟨hv', -⟩ | ⟨-, h⟩
        · exact absurd hv' hv
        · exact ih _ h
  · exact h

end rind.x86_64
