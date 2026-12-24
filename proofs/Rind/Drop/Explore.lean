module
public import Kraken.OmniSemantics
public import Rind.Drop.Heap
@[expose] public section

/-!
# Path exploration for release drop glue

`explore` follows every path of a symbolic machine within a bound on their
steps and collects how each ends. Paths may wait for each other where the
machine says so, and those in the same state go on as one: RSA's glue on
x86_64, which tests the CPU's features before each of 16 wipes, would
otherwise have 4¹⁶ paths.

`explore` knows no ISA. Each one supplies a symbolic step and proves `Sound`
over its audited semantics, `rind.drop.aarch64` over sail-arm and
`rind.drop.x86_64` over Kraken. Both machines run as Kraken's `Eventually`,
which holds only if every outcome the semantics allows is covered.
-/

namespace Rind.Drop

/-- What a path returns: null, the address of the value's byte at `off`, or
nothing to rely on. -/
inductive Ret where
  | any
  | null
  | field (off : Nat)
  deriving DecidableEq

def Ret.Holds (p : VG.Addr) : Ret → BitVec 64 → Prop
  | .any, _ => True
  | .null, x => x = 0
  | .field off, x => x = p + BitVec.ofNat 64 off

/-- How a path ends: what it found and did, and what it returns. -/
structure End extends Trace where
  ret : Ret := .any
  deriving DecidableEq

/-- What a symbolic step finds: the states that between them cover the
machine's next ones, the one next state, where other paths may meet this one,
or the end of the path. -/
inductive Next (σ : Type) where
  | go (next : List σ)
  | meet (next : σ)
  | done (path : End)

/-- A test that finds only equal states the same. -/
class Same (σ : Type) where
  same : σ → σ → Bool
  eq {s t : σ} : same s t = true → s = t

/-- The end of every path from the states `now` and `later`, or `none` if a path
reaches code `step` refuses or they take more than so many steps in all. Paths
that may meet wait in `later`, each state once, until none is left in `now`. -/
def exploreAll {σ : Type} [Same σ] (step : σ → Option (Next σ)) : Nat → List σ → List σ → Option (List End)
  | _, [], [] => some []
  | 0, _, _ => none
  | n + 1, [], later => exploreAll step n later []
  | n + 1, s :: now, later => (step s).bind fun
    | .done e => (exploreAll step n now later).map (e :: ·)
    | .go ss => exploreAll step n (ss ++ now) later
    | .meet s => exploreAll step n now (if later.any (Same.same s) then later else s :: later)

/-- The end of every path from a state. -/
def explore {σ : Type} [Same σ] (step : σ → Option (Next σ)) (fuel : Nat) (s : σ) : Option (List End) :=
  exploreAll step fuel [s] []

/-- The machine `m` is at one of the next states, or ended as the path does. -/
def Next.Covers {σ M : Type} (rel : σ → M → Prop) (post : End → M → Prop) : Next σ → M → Prop
  | .go next, m => ∃ s ∈ next, rel s m
  | .meet next, m => rel next m
  | .done path, m => post path m

/-- `step` covers a machine: from any machine state `s` describes, the machine
reaches one that some next state describes, or one that ends as the path does. -/
def Sound {σ M : Type} (trans : M → (M → Prop) → Prop) (step : σ → Option (Next σ))
    (rel : σ → M → Prop) (post : End → M → Prop) : Prop :=
  ∀ s m next, rel s m → step s = some next → Eventually trans (next.Covers rel post) m

/-- Every machine that one of the states describes ends as a path found. -/
theorem Sound.exploreAll {σ M : Type} [Same σ] {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : End → M → Prop} (sound : Sound trans step rel post) {s : σ} :
    ∀ {n : Nat} {now later : List σ} {ends : List End} {m : M}, exploreAll step n now later = some ends →
      s ∈ now ∨ s ∈ later → rel s m → Eventually trans (fun m' => ∃ e ∈ ends, post e m') m := by
  intro n
  induction n generalizing s with
  | zero =>
    intro now later ends m e hs r
    cases now <;> cases later <;> simp [Drop.exploreAll] at e hs
  | succ n ih =>
    intro now later ends m e hs r
    cases now with
    | nil =>
      cases later with
      | nil => simp at hs
      | cons t later => exact ih e (.inl (hs.resolve_left List.not_mem_nil)) r
    | cons t now =>
      obtain ⟨next, he, e⟩ := Option.bind_eq_some_iff.mp e
      -- The state itself steps, and the others wait.
      have here (h : s = t) : Eventually trans (next.Covers rel post) m := sound s m next r (h ▸ he)
      have others (h : ¬ s = t) : s ∈ now ∨ s ∈ later := hs.imp_left fun h' => (List.mem_cons.mp h').resolve_left h
      cases next with
      | done d =>
        obtain ⟨rest, more, rfl⟩ := Option.map_eq_some_iff.mp e
        by_cases h : s = t
        · exact eventually_weaken _ _ _ _ (fun _ p => ⟨d, .head _, p⟩) (here h)
        · exact eventually_weaken _ _ _ _ (fun _ ⟨d', mem, p⟩ => ⟨d', .tail _ mem, p⟩) (ih more (others h) r)
      | go ss =>
        by_cases h : s = t
        · refine eventually_trans _ _ _ _ (here h) ?_
          rintro m' ⟨s', mem, r'⟩
          exact ih e (.inl (List.mem_append_left _ mem)) r'
        · exact ih e ((others h).imp_left (List.mem_append_right _)) r
      | meet s' =>
        have kept {u : σ} (h : u ∈ later ∨ u = s') : u ∈ if later.any (Same.same s') then later else s' :: later := by
          split
          · next met =>
            rcases h with h | rfl
            · exact h
            · obtain ⟨v, hv, same⟩ := List.any_eq_true.mp met
              exact Same.eq same ▸ hv
          · exact List.mem_cons.mpr h.symm
        by_cases h : s = t
        · exact eventually_trans _ _ _ _ (here h) fun m' r' => ih e (.inr (kept (.inr rfl))) r'
        · exact ih e ((others h).imp_right fun h => kept (.inl h)) r

/-- Every machine a state describes ends as a path `explore` found. -/
theorem Sound.explore {σ M : Type} [Same σ] {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : End → M → Prop} (sound : Sound trans step rel post) {n : Nat} {s : σ} {m : M}
    {ends : List End} (e : explore step n s = some ends) (r : rel s m) :
    Eventually trans (fun m' => ∃ e ∈ ends, post e m') m :=
  sound.exploreAll e (.inl (.head _)) r

/-! ## Certificates -/

/-- The paths found do exactly what the certificate's do. -/
def Glue.found (g : Glue) (ends : List End) : Bool :=
  ends.all (fun e => g.paths.contains e.effects) && g.paths.all fun es => ends.any (·.effects == es)

/-- The bytes of the value that a certificate's paths leave zero: a key table's
`free` zeroes its box, and a `Boxed` wrapper's drop leaves its pointer. -/
def Glue.zeroed (g : Glue) : Nat :=
  match g.wipes with
  | .whole => g.size
  | .block => 0
  | .box => 8

/-- What a certificate that is `ok` does not say of a box's paths. -/
def Glue.boxed (g : Glue) : Bool := g.wipes != .box || g.paths.all (Covers g.size 8)

theorem Glue.covers {g : Glue} (ok : g.ok = true) (boxed : g.boxed = true) {es : List Effect} (mem : es ∈ g.paths) :
    Covers g.size g.zeroed es = true := by
  simp only [Glue.ok, Bool.and_eq_true, List.all_eq_true] at ok
  have path := ok.2 es mem
  simp only [Glue.pathOk, Bool.and_eq_true] at path
  cases is : g.wipes with
  | whole =>
    simp only [is, Glue.span, Bool.and_eq_true] at path
    simpa only [Glue.zeroed, is] using path.2.1
  | block =>
    simp only [is, Glue.span, Bool.and_eq_true] at path
    simpa only [Glue.zeroed, is] using path.2.1
  | box =>
    simp only [Glue.boxed, is, Bool.or_eq_true, List.all_eq_true] at boxed
    simpa only [Glue.zeroed, is] using boxed.resolve_left (by decide) es mem

/-- Every run from an entry whose paths are the certificate's ends as one of them. -/
theorem Sound.wipes {σ M : Type} [Same σ] {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : End → M → Prop} (sound : Sound trans step rel post)
    {n : Nat} {s : σ} {m : M} {g : Glue} (found : (Drop.explore step n s).any g.found = true) (r : rel s m) :
    Eventually trans (fun m' => ∃ e, e.effects ∈ g.paths ∧ post e m') m := by
  obtain ⟨ends, e, ok⟩ := Option.any_eq_true _ _ |>.mp found
  simp only [Glue.found, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
  refine eventually_weaken _ _ _ _ ?_ (sound.explore e r)
  rintro _ ⟨e, mem, h⟩
  exact ⟨e, ok.1 e mem, h⟩

/-! ## Enums

`admin/drop-glue.rs` exports an accessor per variant of an enum: rustc's own
`match`, which returns the address of that variant's payload, or null. -/

/-- The accessor's symbol. -/
def Enum.accessor (e : Enum) (v : Variant) : String := "variant_" ++ e.name ++ "_" ++ v.name

/-- The enum's tag in memory. -/
def Enum.tag (e : Enum) (m : VG.Mem) (p : VG.Addr) : Nat := (m.read (p + BitVec.ofNat 64 e.tagOff) e.tagWidth).toNat

/-- What the accessor of the variant `v` must return for the value at `p`. -/
def Variant.payload (v : Variant) (e : Enum) (m : VG.Mem) (p : VG.Addr) : BitVec 64 :=
  if v.lo ≤ e.tag m p ∧ e.tag m p ≤ v.hi then p + BitVec.ofNat 64 v.off else 0

/-- Every path of the accessor of `v` has no effect, tests nothing but the
one-byte tag and, on each value of it the path is for, returns the payload if
that value is the variant's and null if not. -/
def Variant.found (v : Variant) (e : Enum) (ends : List End) : Bool :=
  e.tagWidth == 1 && ends.all fun d => d.effects.isEmpty && d.facts.all (·.off == e.tagOff) &&
    (List.range 256).all fun t => !d.facts.all (·.on (.ofNat 8 t)) ||
      d.ret == if v.lo ≤ t ∧ t ≤ v.hi then .field v.off else .null

theorem Variant.found_payload {v : Variant} {e : Enum} {ends : List End} (h : v.found e ends = true)
    {d : End} (hd : d ∈ ends) {m : VG.Mem} {p : VG.Addr} {x : BitVec 64}
    (facts : ∀ f ∈ d.facts, f.on (m (p + BitVec.ofNat 64 f.off)) = true) (ret : d.ret.Holds p x) :
    d.effects = [] ∧ x = v.payload e m p := by
  simp only [Variant.found, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨width, h⟩ := h
  obtain ⟨⟨none, tag⟩, all⟩ := h d hd
  refine ⟨none, ?_⟩
  have byte : ∀ a w, w = 1 → (m.read a w).toNat = (m a).toNat := by
    rintro a _ rfl
    simp [VG.Mem.read]
  have one : e.tag m p = (m (p + BitVec.ofNat 64 e.tagOff)).toNat := byte _ _ width
  have lt := (m (p + BitVec.ofNat 64 e.tagOff)).isLt
  have is := all _ (List.mem_range.mpr lt)
  rw [Bool.or_eq_true, Bool.not_eq_true', BitVec.ofNat_toNat, BitVec.setWidth_eq, List.all_eq_false] at is
  have is := is.resolve_left fun ⟨f, hf, no⟩ => no (tag f hf ▸ facts f hf)
  rw [beq_iff_eq] at is
  rw [Variant.payload, one]
  rw [is] at ret
  split <;> rename_i c
  · rwa [ite_eq_left c] at ret
  · rwa [ite_eq_right c] at ret

/-- An accessor whose paths find the variant returns what it must. -/
theorem Sound.finds {σ M : Type} [Same σ] {trans : M → (M → Prop) → Prop} {step : σ → Option (Next σ)}
    {rel : σ → M → Prop} {post : End → M → Prop} (sound : Sound trans step rel post)
    {n : Nat} {s : σ} {m : M} {e : Enum} {v : Variant} (found : (Drop.explore step n s).any (v.found e) = true)
    (r : rel s m) : Eventually trans (fun m' => ∃ ends, v.found e ends = true ∧ ∃ d ∈ ends, post d m') m := by
  obtain ⟨ends, he, ok⟩ := Option.any_eq_true _ _ |>.mp found
  exact eventually_weaken _ _ _ _ (fun _ h => ⟨ends, ok, h⟩) (sound.explore he r)

end Rind.Drop
