module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# `ReuseCache`, modelled by hand

Aeneas cannot translate `ReuseCache`'s `AtomicU8` and `UnsafeCell`, so the
translation leaves its type and functions opaque and this file models them
by hand, quoting their Rust, which `admin/prove` checks against the source.
Each target's `TypesExternal` and `FunsExternal` name this model.

The translation passes `&self` by value and returns nothing for it, so a
use's writes are invisible to the next use of the same Lean value. A Lean
cache therefore stands for the state some use loads, any state a run can
reach, and `Owns` says which states those are: a cache is `ready` only with
what its owner's build returns. A cache `new` makes owns every build
(`new_spec`), a clone owns what its source does (`clone_spec`), and each use
leaves its cache owning what it did when its build returns what the owner's
does (`get_or_build_leaves_owns`, `get_or_build_now_leaves_owns`), whatever
other threads run between its atomic steps, since every state between a
use's exchange and its `READY` store is `building`. Every use in rind builds
with its owner's build, given the key's other caches' invariant where a build
reads one (the verifying keys' 17P..31P from their 1P..15P), so a key that
owns its caches when it is made owns them at every use. This step is argued
here, not proven per use; the one store of a value built elsewhere, x86_64's
checked P-256 encoding, has its own proof (`P256KeyKeep.key_check_keeps`).
`get_or_build_spec`, `get_or_build_dspec`, and `get_or_build_now_spec` give
what a use returns from that alone. A theorem about a use takes `Owns` of its cache rather than
computing with one state, which covers every interleaving.

```rust
const UNUSED: u8 = 0;

const USED_ONCE: u8 = 1;

const BUILDING: u8 = 2;

const READY: u8 = 3;

pub(crate) struct ReuseCache<T> {
    state: AtomicU8,
    value: UnsafeCell<T>,
}

impl<T: Default> ReuseCache<T> {
    pub(crate) fn new() -> Self {
        Self {
            state: AtomicU8::new(UNUSED),
            value: UnsafeCell::new(T::default()),
        }
    }

    /// The value, building it with `build` on the second call; `None` on the
    /// first, and while another thread builds it.
    pub(crate) fn get_or_build(&self, build: impl FnOnce() -> T) -> Option<&T> {
        match self.state.load(Ordering::Acquire) {
            UNUSED => {
                self.state.fetch_max(USED_ONCE, Ordering::Relaxed);
                None
            }
            USED_ONCE => {
                self.state
                    .compare_exchange(USED_ONCE, BUILDING, Ordering::Relaxed, Ordering::Relaxed)
                    .ok()?;
                let value = build();
                // SAFETY: winning the exchange makes this the only writer,
                // and no reader reads before `READY`.
                unsafe { *self.value.get() = value };
                self.state.store(READY, Ordering::Release);
                self.get()
            }
            _ => self.get(),
        }
    }

    fn get(&self) -> Option<&T> {
        match self.state.load(Ordering::Acquire) {
            // SAFETY: nothing writes `value` once `state` is `READY`.
            READY => Some(unsafe { &*self.value.get() }),
            _ => None,
        }
    }
}

impl<T: Copy + Default> ReuseCache<T> {
    /// The value, built with `build` if no use has kept it yet; one racing
    /// another thread's build builds its own copy.
    pub(crate) fn get_or_build_now(&self, build: impl FnOnce() -> T) -> T {
        if let Some(value) = self.get() {
            return *value;
        }
        let value = build();
        let state = self.state.load(Ordering::Relaxed);
        if state < BUILDING
            && self
                .state
                .compare_exchange(state, BUILDING, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        {
            // SAFETY: winning the exchange makes this the only writer, and no
            // reader reads before `READY`.
            unsafe { *self.value.get() = value };
            self.state.store(READY, Ordering::Release);
        }
        value
    }
}

impl<T: Copy + Default> Clone for ReuseCache<T> {
    fn clone(&self) -> Self {
        match self.get() {
            Some(value) => Self {
                state: AtomicU8::new(READY),
                value: UnsafeCell::new(*value),
            },
            None => Self::new(),
        }
    }
}

```

The model departs from the Rust in these ways, and adds no axiom:

- `state` is `State`, its four constants, and `value` the `UnsafeCell`'s
  contents.
- `get_or_build` returns its value, not a borrow of it, as the translation's
  signature has it.
- A use reads one state: the one its cache stands for. `get_or_build`'s
  exchange that another thread's change makes fail returns `None`, which the
  model's `building` state returns, and `get_or_build_now`'s second load
  decides only whether it stores, which `GetOrBuildNowLeaves` models.
- `get_or_build` loads `READY` again after storing it, finding its own
  value, since nothing writes `value` once `state` is `READY`.
- A build that panics, a failing `Result`, leaves the state `BUILDING` in
  `get_or_build` and unchanged in `get_or_build_now`, as unwinding does.
- `Debug`, which no theorem calls, is not modelled.
-/

namespace rind.reuseCache

/-- `state`'s values: `UNUSED`, `USED_ONCE`, `BUILDING`, and `READY`. -/
inductive State where
  | unused
  | usedOnce
  | building
  | ready
  deriving DecidableEq, Inhabited

/-- `ReuseCache`: the state a use loads, and the value it holds. -/
structure ReuseCache (T : Type) where
  state : State
  value : T

variable {T T1 : Type}

/-- `ReuseCache::new`. -/
def new (D : core.default.Default T) : Result (ReuseCache T) := do
  let value ← D.default
  ok { state := .unused, value }

/-- `get`. -/
def get (c : ReuseCache T) : Option T :=
  match c.state with
  | .ready => some c.value
  | _ => none

/-- `get_or_build`. -/
def get_or_build (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1) :
    Result (Option T) :=
  match c.state with
  | .unused => ok none
  | .usedOnce => do
    let value ← B.call_once build ()
    ok (some value)
  | _ => ok (get c)

/-- `get_or_build_now`. -/
def get_or_build_now (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1) :
    Result T :=
  match get c with
  | some value => ok value
  | none => B.call_once build ()

/-- `Clone::clone`. -/
def clone (D : core.default.Default T) (c : ReuseCache T) : Result (ReuseCache T) :=
  match get c with
  | some value => ok { state := .ready, value }
  | none => new D

/-- The states `get_or_build` may leave a cache in that was `c`, when no other
thread runs: an unused one used once, and one used once `BUILDING` while
its build runs, for good if the build panics, then `READY` with what the
build returned. -/
def GetOrBuildLeaves (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (c' : ReuseCache T) : Prop :=
  match c.state with
  | .unused => c' = { c with state := .usedOnce }
  | .usedOnce => c' = { c with state := .building } ∨
      ∃ value, B.call_once build () = ok value ∧ c' = { state := .ready, value }
  | _ => c' = c

/-- The states `get_or_build_now` may leave a cache in that was `c`, when no
other thread runs: one below `BUILDING` unchanged until its build returns,
then `BUILDING` and `READY` with what the build returned. -/
def GetOrBuildNowLeaves (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (c' : ReuseCache T) : Prop :=
  match c.state with
  | .unused | .usedOnce => c' = c ∨ c' = { c with state := .building } ∨
      ∃ value, B.call_once build () = ok value ∧ c' = { state := .ready, value }
  | _ => c' = c

/-- The invariant tying a cache to its owner's build `b`: it holds a value
only once `b` has returned it. -/
def Owns (c : ReuseCache T) (b : Result T) : Prop :=
  c.state = .ready → b = ok c.value

/-- A cache not yet `READY` owns every build. -/
theorem owns_of_ne {c : ReuseCache T} (h : c.state ≠ .ready) (b : Result T) : Owns c b :=
  fun h' => absurd h' h

/-- `new`'s cache, of the default value. -/
theorem new_ok (D : core.default.Default T) (v : T) (h : D.default = ok v) :
    new D = ok { state := .unused, value := v } := by
  simp [new, h]

/-- A cache `new` makes owns every build. -/
theorem new_spec (D : core.default.Default T) (v : T) (h : D.default = ok v) (b : Result T) :
    new D ⦃ c => Owns c b ⦄ := by
  rw [new_ok D v h, WP.spec_ok]
  exact owns_of_ne (by simp) b

/-- `new` returns, when its default does, a cache owning every build. -/
theorem new_exists (D : core.default.Default T) (v : T) (h : D.default = ok v) :
    ∃ c, new D = ok c ∧ ∀ b, Owns c b :=
  ⟨_, new_ok D v h, fun b => owns_of_ne (by simp) b⟩

/-- A clone owns what its source does. -/
theorem clone_spec (D : core.default.Default T) (v : T) (h : D.default = ok v) (c : ReuseCache T)
    (b : Result T) (hc : Owns c b) : clone D c ⦃ c' => Owns c' b ⦄ := by
  unfold clone get
  rcases hs : c.state
  · exact new_spec D v h b
  · exact new_spec D v h b
  · exact new_spec D v h b
  · rw [WP.spec_ok]
    exact fun _ => hc hs

/-- `get_or_build` returns nothing, or a value that either its build or its
cache's owner's build `b` returns. -/
theorem get_or_build_spec (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (b : Result T) (hc : Owns c b) (Q : T → Prop) (hb : b ⦃ Q ⦄) (hbuild : B.call_once build () ⦃ Q ⦄) :
    get_or_build B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄ := by
  unfold get_or_build get
  rcases hs : c.state
  · simp [WP.spec_ok]
  · exact WP.spec_bind hbuild fun v hv => by simp [WP.spec_ok, hv]
  · simp [WP.spec_ok]
  · rw [hc hs, WP.spec_ok] at hb
    simp [WP.spec_ok, hb]

/-- `get_or_build_spec` for builds that may diverge. -/
theorem get_or_build_dspec (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (b : Result T) (hc : Owns c b) (Q : T → Prop) (hb : b ⦃ Q ⦄div)
    (hbuild : B.call_once build () ⦃ Q ⦄div) :
    get_or_build B c build ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄div := by
  unfold get_or_build get
  rcases hs : c.state
  · simp [WP.dspec_ok]
  · exact WP.dspec_bind hbuild fun v hv => by simp [WP.dspec_ok, hv]
  · simp [WP.dspec_ok]
  · rw [hc hs, WP.dspec_ok] at hb
    simp [WP.dspec_ok, hb]

/-- `get_or_build_now` returns a value that either its build or its cache's
owner's build `b` returns. -/
theorem get_or_build_now_spec (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (b : Result T) (hc : Owns c b) (Q : T → Prop) (hb : b ⦃ Q ⦄) (hbuild : B.call_once build () ⦃ Q ⦄) :
    get_or_build_now B c build ⦃ Q ⦄ := by
  unfold get_or_build_now get
  rcases hs : c.state <;> try exact hbuild
  rw [hc hs, WP.spec_ok] at hb
  simpa [WP.spec_ok] using hb

/-- `get_or_build_now` returns, whatever its build, if that build does. -/
theorem get_or_build_now_returns (B : core.ops.function.FnOnce T1 Unit T) (c : ReuseCache T) (build : T1)
    (hb : B.call_once build () ⦃ _ => True ⦄) : get_or_build_now B c build ⦃ _ => True ⦄ := by
  unfold get_or_build_now get
  rcases hs : c.state <;> first | exact hb | simp [WP.spec_ok]

/-- Each state `get_or_build` leaves owns what its cache did, when its build
returns only what the owner's does. -/
theorem get_or_build_leaves_owns (B : core.ops.function.FnOnce T1 Unit T) (c c' : ReuseCache T) (build : T1)
    (b : Result T) (hc : Owns c b) (hb : ∀ v, B.call_once build () = ok v → b = ok v)
    (h : GetOrBuildLeaves B c build c') : Owns c' b := by
  unfold GetOrBuildLeaves at h
  rcases hs : c.state <;> simp only [hs] at h
  · subst h; exact owns_of_ne (by simp) b
  · rcases h with rfl | ⟨v, hv, rfl⟩
    · exact owns_of_ne (by simp) b
    · exact fun _ => hb v hv
  · subst h; exact hc
  · subst h; exact hc

/-- Each state `get_or_build_now` leaves owns what its cache did, when its
build returns only what the owner's does. -/
theorem get_or_build_now_leaves_owns (B : core.ops.function.FnOnce T1 Unit T) (c c' : ReuseCache T)
    (build : T1) (b : Result T) (hc : Owns c b) (hb : ∀ v, B.call_once build () = ok v → b = ok v)
    (h : GetOrBuildNowLeaves B c build c') : Owns c' b := by
  unfold GetOrBuildNowLeaves at h
  rcases hs : c.state <;> simp only [hs] at h
  all_goals first
    | (subst h; exact hc)
    | (rcases h with rfl | rfl | ⟨v, hv, rfl⟩
       · exact hc
       · exact owns_of_ne (by simp) b
       · exact fun _ => hb v hv)

end rind.reuseCache
