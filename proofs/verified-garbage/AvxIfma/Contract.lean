import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Spec.X25519.Contract

/-!
# The X25519 exchange's contract, at two stack sizes

What the re-encoded code's proof reads of `Spec.X25519.exchangeContract`:
its precondition at a stack of `n` bytes gives it at a smaller one, and on a
state that agrees on the arguments and regions; the public data likewise;
the postcondition, spelled out; and a state meeting it at 120 bytes.
-/

namespace AvxIfma

open VG VG.X86_64 VG.Spec.X25519

section Generic

variable {M : ISA} {A : Abi M} {sig : Sig} {post : sig.Post A.ptrBits}

/-- What a precondition says of the regions. -/
theorem pre_parts {n : Nat} {s : M.State} (h : (sig.contract A (post := post) (stack := n)).pre s) :
    ∃ vals, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals ∧
      A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n s ∧
      (∀ r ∈ A.reserved n s, ∀ r' ∈ A.rd s ++ A.wr s, r.Disjoint r') ∧
      (∀ a ∈ Sig.bufs sig.params (vals s), a.2 = false → a.1 ∈ A.rd s) ∧
      (∀ a ∈ Sig.bufs sig.params (vals s), a.2 = true → a.1 ∈ A.wr s) := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · next vals hv =>
    obtain ⟨wf, hrd, hwr, -, hres, -⟩ := h
    refine ⟨vals, hv, wf, fun r hr r' hr' => ?_, fun a ha hf => ?_, fun a ha hf => ?_⟩
    · rw [hrd, hwr] at hr'
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr'
        exact hres r hr a (List.mem_filter.1 ha).1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr'
        exact hres r hr a (List.mem_filter.1 ha).1
    · rw [hrd]
      exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨by simp [ha], by simp [hf]⟩, rfl⟩
    · rw [hwr]
      exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨by simp [ha], by simp [hf]⟩, rfl⟩

/-- The precondition at a stack of `n'` bytes on `s'`, from that at `n` on
`s`, where `s'` agrees with `s` on everything the precondition reads but the
reserved stack, which is no larger. -/
theorem pre_transfer {n n' : Nat} {s s' : M.State}
    (hv : ∀ vals, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals → vals s' = vals s)
    (hwf : A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n s →
      A.wf ((sig.words A.ptrBits).map (·.bits A.ptrBits)) n' s')
    (hrd : A.rd s' = A.rd s) (hwr : A.wr s' = A.wr s)
    (hlists : ∀ vs, Sig.lists A.ptrBits (A.mem s') sig.params vs = Sig.lists A.ptrBits (A.mem s) sig.params vs)
    (harea : A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s' =
      A.argArea ((sig.words A.ptrBits).map (·.bits A.ptrBits)) s)
    (hres : ∀ r ∈ A.reserved n' s', ∃ r' ∈ A.reserved n s, ∀ x, r.Contains x 1 → r'.Contains x 1)
    (halign : A.alignsBufs = false)
    (hpre : ∀ vs, Curry.apply (sig.words A.ptrBits) (Curry.const (fun _ => True) _) vs (A.mem s')) :
    (sig.contract A (post := post) (stack := n)).pre s →
      (sig.contract A (post := post) (stack := n')).pre s' := by
  intro h
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next vals hvals =>
    try simp only [hvals]
    obtain ⟨wf, hr, hw, pw, res, bnd, -⟩ := h
    rw [hv vals hvals, hrd, hwr, hlists, harea, halign]
    refine ⟨hwf wf, hr, hw, pw, fun r hr' a ha x hx => ?_, bnd, hpre _⟩
    obtain ⟨r', hr'', hc⟩ := hres r hr'
    exact res r' hr'' a ha x (hc x hx)

/-- Public data, on states that agree on the arguments, of a signature
without lists of slices. -/
theorem pub_transfer {n n' : Nat} {s₁ s₂ s₁' s₂' : M.State}
    (hv : ∀ vals, A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      vals s₁' = vals s₁ ∧ vals s₂' = vals s₂)
    (hpub : A.pub s₁ s₂ → A.pub s₁' s₂') (hdesc : ∀ vs, Sig.descs A.ptrBits sig.params vs = []) :
    (sig.contract A (post := post) (stack := n)).pub s₁ s₂ →
      (sig.contract A (post := post) (stack := n')).pub s₁' s₂' := by
  intro h
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · next vals hvals =>
    try simp only [hvals]
    obtain ⟨hp, hpubs, -⟩ := h
    rw [(hv vals hvals).1, (hv vals hvals).2]
    refine ⟨hpub hp, hpubs, fun r hr => ?_⟩
    rw [hdesc] at hr; cases hr

end Generic

/-! ## The exchange on x86-64 -/

theorem exchange_args :
    VG.X86_64.abi.args ((exchangeSig.words VG.X86_64.abi.ptrBits).map (·.bits VG.X86_64.abi.ptrBits)) =
      some fun s => [s.gpr .rdi, s.gpr .rsi, s.gpr .rdx, s.gpr .rcx] := rfl

theorem exchange_lists (m : Mem) (vs : List (BitVec 64)) :
    Sig.lists VG.X86_64.abi.ptrBits m exchangeSig.params vs = [] := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> rfl

theorem exchange_descs (vs : List (BitVec 64)) :
    Sig.descs VG.X86_64.abi.ptrBits exchangeSig.params vs = [] := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> rfl

/-- The postcondition, spelled out. -/
theorem exchange_post (n : Nat) (s s' : State) : (exchangeContract VG.X86_64.abi n).post s s' ↔
    (bytesAt s'.mem (s.gpr .rdi) 32 = x25519 (bytesAt s.mem (s.gpr .rsi) 32) (bytesAt s.mem (s.gpr .rdx) 32) ∧
      (s'.gpr .rax).setWidth 32 =
        if x25519 (bytesAt s.mem (s.gpr .rsi) 32) (bytesAt s.mem (s.gpr .rdx) 32) = List.replicate 32 0
        then 0 else 1) := Iff.rfl

/-- The precondition at 120 bytes: the regions, and what the proof reads of
them. -/
theorem exchange_pre_parts {n : Nat} {s : State} (h : (exchangeContract VG.X86_64.abi n).pre s) :
    (n ≠ 0 → n ≤ (s.gpr .rsp).toNat) ∧
      (∀ r ∈ stackBelow (s.gpr .rsp) n, ∀ r' ∈ s.rd ++ s.wr, r.Disjoint r') ∧
      (⟨s.gpr .rsi, 32⟩ : Region) ∈ s.rd ∧ (⟨s.gpr .rdx, 32⟩ : Region) ∈ s.rd ∧
      (∀ r' ∈ s.rd ++ s.wr, Region.Disjoint ⟨s.gpr .rsp, 8⟩ r') ∧
      (⟨s.gpr .rdi, 32⟩ : Region) ∈ s.wr := by
  obtain ⟨vals, hv, wf, res, rd, wr⟩ := pre_parts h
  rw [exchange_args] at hv; cases hv
  refine ⟨fun hn => ?_, fun r hr => res r (List.mem_cons_of_mem _ hr),
    rd (⟨s.gpr .rsi, 32⟩, false) ?_ rfl, rd (⟨s.gpr .rdx, 32⟩, false) ?_ rfl,
    res _ (List.mem_cons_self ..), wr (⟨s.gpr .rdi, 32⟩, true) ?_ rfl⟩
  · simp only [VG.X86_64.abi] at wf
    split at wf
    · match n, hn with
      | k + 1, _ => exact wf
    · next hc => exact absurd (by decide) hc
  · simp [Sig.bufs, exchangeSig, Elem.size]
  · simp [Sig.bufs, exchangeSig, Elem.size]
  · simp [Sig.bufs, exchangeSig, Elem.size]

/-- The precondition at `n'` bytes on a state that agrees with `s` on the
registers and regions, from that at `n` on `s`. -/
theorem exchange_pre_transfer {n n' : Nat} (hn : n' ≤ n) {s s' : State} (hg : s'.gpr = s.gpr)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    (exchangeContract VG.X86_64.abi n).pre s → (exchangeContract VG.X86_64.abi n').pre s' := by
  refine pre_transfer (fun vals hv => ?_) (fun wf => ?_) hrd hwr
    (fun vs => by rw [exchange_lists, exchange_lists]) rfl (fun r hr => ?_) rfl
    (fun vs => by rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> exact trivial)
  · rw [exchange_args] at hv; cases hv; simp [hg]
  · have key : ∀ r : BitVec 64, (match (generalizing := false) n with | 0 => True | n => n ≤ r.toNat) →
        (match (generalizing := false) n' with | 0 => True | n => n ≤ r.toNat) := by
      intro r
      match n, n', hn with
      | _, 0, _ => exact fun _ => trivial
      | k + 1, k' + 1, h => exact fun h' => by simp only at h' ⊢; omega
    simp only [VG.X86_64.abi] at wf ⊢
    rw [hg]
    split at wf
    · next hc => rw [if_pos hc]; exact key _ wf
    · next hc => rw [if_neg hc]; exact ⟨key _ wf.1, wf.2⟩
  · simp only [VG.X86_64.abi, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨_, List.mem_cons_self .., fun x hx => by rw [hg] at hx; exact hx⟩
    · match n', n, hn, hr with
      | 0, _, _, hr => simp [stackBelow] at hr
      | k' + 1, k + 1, h, hr =>
        simp only [stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        refine ⟨⟨s.gpr .rsp - BitVec.ofNat 64 (k + 1), k + 1⟩, by simp [VG.X86_64.abi, stackBelow],
          fun x hx => ?_⟩
        rw [hg] at hx
        simp only [Region.Contains] at hx ⊢
        have hk : k < 2 ^ 64 ∨ 2 ^ 64 ≤ k := Nat.lt_or_ge _ _
        bv_omega

theorem exchange_pub_transfer {n n' : Nat} {s₁ s₂ s₁' s₂' : State} (hg₁ : s₁'.gpr = s₁.gpr)
    (hg₂ : s₂'.gpr = s₂.gpr) (hm₁ : s₁'.mxcsr = s₁.mxcsr) (hm₂ : s₂'.mxcsr = s₂.mxcsr) :
    (exchangeContract VG.X86_64.abi n).pub s₁ s₂ → (exchangeContract VG.X86_64.abi n').pub s₁' s₂' :=
  pub_transfer (fun vals hv => by rw [exchange_args] at hv; cases hv; simp [hg₁, hg₂])
    (fun ⟨h₁, h₂⟩ => ⟨by rw [hg₁, hg₂]; exact h₁, by rw [hm₁, hm₂]; exact h₂⟩) exchange_descs

/-! ## A state meeting the precondition -/

theorem disjoint_of_le {r₁ r₂ : Region}
    (h : r₁.base.toNat + r₁.len ≤ r₂.base.toNat ∨ r₂.base.toNat + r₂.len ≤ r₁.base.toNat)
    (h₁ : r₁.base.toNat + r₁.len ≤ 2 ^ 64) (h₂ : r₂.base.toNat + r₂.len ≤ 2 ^ 64) : r₁.Disjoint r₂ := by
  intro a c₁ c₂
  simp only [Region.Contains] at c₁ c₂
  bv_omega

/-- Regions one after the other, neither wrapping around. -/
def Apart (r₁ r₂ : Region) : Prop :=
  (r₁.base.toNat + r₁.len ≤ r₂.base.toNat ∨ r₂.base.toNat + r₂.len ≤ r₁.base.toNat) ∧
    r₁.base.toNat + r₁.len ≤ 2 ^ 64 ∧ r₂.base.toNat + r₂.len ≤ 2 ^ 64

instance (r₁ r₂ : Region) : Decidable (Apart r₁ r₂) := by unfold Apart; infer_instance

theorem Apart.disjoint {r₁ r₂ : Region} (h : Apart r₁ r₂) : r₁.Disjoint r₂ := disjoint_of_le h.1 h.2.1 h.2.2

/-- A state meeting the precondition at 120 bytes. -/
def witness : State where
  gpr r := match r with
    | .rsp => 0x100000 | .rdi => 0x200000 | .rsi => 0x200040 | .rdx => 0x200080 | .rcx => 0x201000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x200040, 32⟩, ⟨0x200080, 32⟩]
  wr := [⟨0x200000, 32⟩, ⟨0x201000, 4096⟩]

theorem witness_pre : (exchangeContract VG.X86_64.abi 120).pre witness := by
  simp only [exchangeContract, Sig.contract]
  split
  · next h => rw [exchange_args] at h; cases h
  · next vals h =>
    rw [exchange_args] at h; cases h
    have hb : Sig.bufs exchangeSig.params [witness.gpr .rdi, witness.gpr .rsi, witness.gpr .rdx,
        witness.gpr .rcx] = [(⟨0x200000, 32⟩, true), (⟨0x200040, 32⟩, false), (⟨0x200080, 32⟩, false),
        (⟨0x201000, 4096⟩, true)] := rfl
    rw [hb, exchange_lists]
    refine ⟨by simp [VG.X86_64.abi, witness, exchangeSig, Sig.words, Param.words, argRegs],
      by decide, by decide, ?_, fun r hr a ha => ?_, by decide, trivial⟩
    · refine List.Pairwise.imp (R := fun (a b : Region × Bool) => (a.2 || b.2) = true → Apart a.1 b.1)
        (fun h hab => (h hab).disjoint) ?_
      decide
    · have : ∀ r ∈ VG.X86_64.abi.reserved 120 witness, ∀ a ∈ [((⟨0x200000, 32⟩ : Region), true),
          (⟨0x200040, 32⟩, false), (⟨0x200080, 32⟩, false), (⟨0x201000, 4096⟩, true)] ++
          List.map (fun r => (r, false)) [] ++
          List.map (fun x => (x.1, x.2 && false)) (VG.X86_64.abi.argArea
            ((exchangeSig.words VG.X86_64.abi.ptrBits).map (·.bits VG.X86_64.abi.ptrBits)) witness),
          Apart r a.1 := by decide
      exact (this r hr a ha).disjoint

end AvxIfma
