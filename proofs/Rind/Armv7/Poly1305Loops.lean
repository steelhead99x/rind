module
public import Rind.Armv7.Poly1305Asm
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The prefix of a loop's addressed words holds the new values. All other
words keep their initial values. -/
private def written (initial current : List U32) (addr : Nat → Nat) (word : Nat → U32)
    (lo pos : Nat) : Prop :=
  (∀ j, lo ≤ j → j < pos → current[addr j]! = word j) ∧
    ∀ k < 12, (∀ j, lo ≤ j → j < pos → k ≠ addr j) → current[k]! = initial[k]!

private theorem written_set {initial current : List U32} {addr : Nat → Nat} {word : Nat → U32}
    {lo j : Nat} (inv : written initial current addr word lo j) (len : current.length = 12)
    (lower : lo ≤ j) (inj : Function.Injective addr) (fit : addr j < 12) :
    written initial (current.set (addr j) (word j)) addr word lo (j+1) := by
  have get (i : Nat) (h : i < 12) :
      (current.set (addr j) (word j))[i]! = if i = addr j then word j else current[i]! := by
    rw [getElem!_pos _ i (by simp; omega), List.getElem_set, getElem!_pos current i (by omega)]
    split <;> split <;> first | rfl | omega
  constructor
  · intro i hlo hpos
    by_cases eq : i = j
    · subst eq; simp [get _ fit]
    · have ne : addr j ≠ addr i := fun h => eq (inj h).symm
      have := inv.1 i hlo (by omega)
      rw [← this]
      simp [List.getElem!_eq_getElem?_getD, ne]
  · intro k hk other
    rw [get k hk, ite_eq_right (by by_contra e; subst k; exact other _ (by omega) (by omega) rfl)]
    exact inv.2 k hk fun i a b => other i a (by omega)

/-- The range loops that copy, add or clear a lane all visit distinct
addresses. A loop-specific step determines the written word. -/
private theorem range_writes {S O : Type} (arr : S → Std.Array U32 12#usize)
    (finish : S → O) (body : core.ops.range.Range Usize → S →
      Result (ControlFlow (core.ops.range.Range Usize × S) O))
    (lo hi : Usize) (order : lo.val ≤ hi.val) (initial : S)
    (addr : Nat → Nat) (word : Nat → U32) (inj : Function.Injective addr)
    (fit : ∀ j < hi.val, addr j < 12)
    (next : ∀ (it : core.ops.range.Range Usize) s, lo.val ≤ it.start.val → it.start.val < hi.val →
      it.end = hi → written (arr initial).val (arr s).val addr word lo.val it.start.val →
      body it s ⦃ c => ∃ it' s', c = .cont (it',s') ∧ it'.start.val = it.start.val+1 ∧
        it'.end = hi ∧ (arr s').val = (arr s).val.set (addr it.start.val) (word it.start.val) ⦄)
    (done : ∀ (it : core.ops.range.Range Usize) s, it.start.val = hi.val → it.end = hi →
      body it s ⦃ c => c = .done (finish s) ⦄) :
    loop (fun (it,s) => body it s) (⟨lo,hi⟩,initial) ⦃ out =>
      ∃ s, out = finish s ∧ written (arr initial).val (arr s).val addr word lo.val hi.val ⦄ := by
  apply loop.spec_decr_nat (fun x : core.ops.range.Range Usize × S => hi.val-x.1.start.val)
    (fun x => lo.val ≤ x.1.start.val ∧ x.1.start.val ≤ hi.val ∧ x.1.end = hi ∧
      written (arr initial).val (arr x.2).val addr word lo.val x.1.start.val)
  · rintro ⟨it,s⟩ ⟨lower,upper,e,inv⟩
    simp only at lower upper e inv ⊢
    by_cases lt : it.start.val < hi.val
    · apply WP.spec_mono (next it s lower lt e inv)
      rintro _ ⟨it',s',rfl,hpos,hend,hset⟩
      simp only
      refine ⟨⟨by omega, by omega, hend, ?_⟩, by omega⟩
      rw [hpos, hset]
      exact written_set inv (arr s).property lower inj (fit _ lt)
    · have eq : it.start.val = hi.val := by omega
      apply WP.spec_mono (done it s eq e)
      rintro _ rfl
      exact ⟨s,rfl,eq ▸ inv⟩
  · dsimp only
    exact ⟨le_rfl, order, rfl, fun _ a b => by omega, fun _ _ _ => rfl⟩

private def word (s : Fe1305x2) (i : Fin 2) (j : Nat) : U32 := s.v.val[2*j+i.val]!

private def five (f : Nat → Nat) : Limbs := ⟨f 0, f 1, f 2, f 3, f 4⟩

private theorem lane_five (s : Fe1305x2) (i : Fin 2) :
    lane s i = five (fun j => (word s i j).val) := by
  simp [lane, five, word, Nat.add_comm]

private theorem five_congr (a b : Nat → Nat) (h : ∀ j < 5, a j = b j) : five a = five b := by
  simp only [five, Limbs.mk.injEq]
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

private theorem bounded_word (s : Fe1305x2) (i : Fin 2) (n : Nat)
    (h : (lane s i).Bounded n) {j : Nat} (hj : j < 5) : (word s i j).val < 2^n := by
  rw [lane_five] at h
  obtain ⟨a,b,c,d,e⟩ := h
  interval_cases j <;> assumption

private theorem lane_same {out src : Fe1305x2} {i : Fin 2}
    (h : ∀ j < 5, word out i j = word src i j) : lane out i = lane src i := by
  rw [lane_five, lane_five]
  exact five_congr _ _ fun j hj => congrArg (fun w : U32 => w.val) (h j hj)

private def oddAddr (j : Nat) := 2*j+1

private theorem odd_inj : Function.Injective oddAddr := by
  intro a b h
  unfold oddAddr at h
  omega

private theorem odd_fit (j : Nat) (hj : j < (5#usize).val) : oddAddr j < 12 := by
  change j < 5 at hj
  unfold oddAddr
  omega

/-- The empty second block clears the odd lane, preserving the decoded even lane. -/
theorem clear_odd (r : Fe1305x2) :
    fe1305x2_frombytearray_loop ⟨0#usize,5#usize⟩ r ⦃ out =>
      lane out 0 = lane r 0 ∧ lane out 1 = ⟨0,0,0,0,0⟩ ⦄ := by
  unfold fe1305x2_frombytearray_loop
  apply WP.spec_mono (range_writes Fe1305x2.v id fe1305x2_frombytearray_loop.body
    0#usize 5#usize (by decide) r oddAddr (fun _ => 0#u32) odd_inj odd_fit ?_ ?_)
  · rintro out ⟨a,eq,writes,frame⟩
    subst out
    have even (j : Nat) (hj : j < 5) := frame (2*j) (by omega)
      (by intro k _ _; unfold oddAddr; omega)
    have odd (j : Nat) (hj : j < 5) := writes j (by simp) hj
    change lane a 0 = lane r 0 ∧ lane a 1 = _
    refine ⟨lane_same (fun j hj => by simpa [word] using even j hj), ?_⟩
    rw [lane_five]
    apply five_congr _ (fun _ => 0)
    intro j hj
    exact congrArg (fun w : U32 => w.val) (odd j hj)
  · rintro it s hlo hlt hend inv
    unfold fe1305x2_frombytearray_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨index,hi⟩
    step as ⟨dest,hd⟩
    step as ⟨out,hout⟩
    exact ⟨it',⟨out⟩,rfl,hnext,hen.trans hend,by rw [hout,Std.Array.set_val_eq,hd,hi]; rfl⟩
  · rintro it s heq hend
    unfold fe1305x2_frombytearray_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

/-- Finalization replaces just the odd multiplier of a key pair. -/
theorem copy_odd_spec (dst src : Fe1305x2) :
    copy_odd dst src ⦃ out => lane out 0 = lane dst 0 ∧ lane out 1 = lane src 1 ⦄ := by
  unfold copy_odd copy_odd_loop
  apply WP.spec_mono (range_writes Fe1305x2.v id (copy_odd_loop.body src)
    0#usize 5#usize (by decide) dst oddAddr (word src 1) odd_inj odd_fit ?_ ?_)
  · rintro out ⟨a,eq,update,frame⟩
    subst out
    constructor <;> apply lane_same <;> intro j hj
    · simpa [word] using frame (2*j) (by omega) (by intro k _ _; unfold oddAddr; omega)
    · exact update j (by simp) hj
  · rintro it s hlo hlt hend inv
    unfold copy_odd_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨index,hi⟩
    step as ⟨dest,hd⟩
    step as ⟨v,hv⟩
    step as ⟨out,hout⟩
    refine ⟨it',⟨out⟩,rfl,hnext,hen.trans hend,?_⟩
    have bound : oddAddr it.start.val < src.v.val.length := by
      have len : src.v.val.length = 12 := src.v.property
      rw [len]; exact odd_fit _ hlt
    rw [hout,Std.Array.set_val_eq,hd,hi]
    congr 1
    simpa only [word, Fin.val_one, ← hd, ← hi, getElem!_pos src.v.val dest.val (by scalar_tac)] using hv
  · rintro it s heq hend
    unfold copy_odd_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

private theorem lane_add_words {out a b : Fe1305x2} {dst src : Fin 2}
    (ha : (lane a dst).Bounded 28) (hb : (lane b src).Bounded 28)
    (h : ∀ j < 5, word out dst j = core.num.U32.wrapping_add (word a dst j) (word b src j)) :
    lane out dst = (lane a dst).plus (lane b src) := by
  rw [lane_five, lane_five a, lane_five b]
  apply five_congr _ (fun j => (word a dst j).val + (word b src j).val)
  intro j hj
  rw [h j hj]
  have x := bounded_word a dst 28 ha hj
  have y := bounded_word b src 28 hb hj
  change ((word a dst j).val + (word b src j).val) % 2^32 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- Adding the pad adds corresponding even limbs without overflowing a word. -/
theorem add_pad_spec (h p : Fe1305x2) (hh : (lane h 0).Bounded 28) (hp : (lane p 0).Bounded 28) :
    add_pad h p ⦃ out => lane out 0 = (lane h 0).plus (lane p 0) ⦄ := by
  unfold add_pad add_pad_loop
  let addr : Nat → Nat := fun j => 2*j
  let value : Nat → U32 := fun j => core.num.U32.wrapping_add (word h 0 j) (word p 0 j)
  apply WP.spec_mono (range_writes Fe1305x2.v id (add_pad_loop.body p)
    0#usize 5#usize (by decide) h addr value (by intro a b eq; dsimp [addr] at eq; omega)
    (by intro j hj; change j < 5 at hj; dsimp [addr]; omega) ?_ ?_)
  · rintro out ⟨a,eq,update,frame⟩
    subst out
    apply lane_add_words hh hp
    intro j hj
    simpa [word,addr,value] using update j (by simp) hj
  · rintro it s hlo hlt hend inv
    unfold add_pad_loop.body
    simp only [lift, bind_ok]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨ix,hix⟩
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    step as ⟨out,hout⟩
    have current := inv.2 (2*it.start.val) (by change it.start.val < 5 at hlt; omega)
      (by intro k _ hk; dsimp [addr]; omega)
    have ls : s.v.val.length = 12 := s.v.property
    have lh : h.v.val.length = 12 := h.v.property
    have lp : p.v.val.length = 12 := p.v.property
    refine ⟨it',⟨out⟩,rfl,hnext,hen.trans hend,?_⟩
    rw [hout,Std.Array.set_val_eq]
    change it.start.val < 5 at hlt
    simp only [value,addr,word,Fin.val_zero, Nat.add_zero,hx,hy,hix]
    have hs0 : 2*it.start.val < s.v.val.length := by omega
    have hh0 : 2*it.start.val < h.v.val.length := by omega
    rw [getElem!_pos s.v.val _ hs0, getElem!_pos h.v.val _ hh0] at current
    have hp0 : 2*it.start.val < p.v.val.length := by omega
    rw [getElem!_pos h.v.val _ hh0, getElem!_pos p.v.val _ hp0, current]
  · rintro it s heq hend
    unfold add_pad_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

/-- Combining the accumulators adds each odd limb to its even neighbor. -/
theorem combine_spec (h : Fe1305x2) (hh : ∀ i, (lane h i).Bounded 28) :
    Poly1305Neon.finish_loop0 ⟨0#usize,5#usize⟩ h ⦃ out => lane out 0 = (lane h 0).plus (lane h 1) ⦄ := by
  unfold Poly1305Neon.finish_loop0
  let addr : Nat → Nat := fun j => 2*j
  let value : Nat → U32 := fun j => core.num.U32.wrapping_add (word h 0 j) (word h 1 j)
  apply WP.spec_mono (range_writes Fe1305x2.v id Poly1305Neon.finish_loop0.body
    0#usize 5#usize (by decide) h addr value (by intro a b eq; dsimp [addr] at eq; omega)
    (by intro j hj; change j < 5 at hj; dsimp [addr]; omega) ?_ ?_)
  · rintro out ⟨a,eq,update,frame⟩
    subst out
    apply lane_add_words (hh 0) (hh 1)
    intro j hj
    simpa [word,addr,value] using update j (by simp) hj
  · rintro it s hlo hlt hend inv
    unfold Poly1305Neon.finish_loop0.body
    simp only [lift, bind_ok]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨ix,hix⟩
    step as ⟨x,hx⟩
    step as ⟨iy,hiy⟩
    step as ⟨y,hy⟩
    step as ⟨out,hout⟩
    have current := inv.2 (2*it.start.val) (by change it.start.val < 5 at hlt; omega)
      (by intro k _ hk; dsimp [addr]; omega)
    have ls : s.v.val.length = 12 := s.v.property
    have lh : h.v.val.length = 12 := h.v.property
    have neighbor := inv.2 (2*it.start.val+1) (by change it.start.val < 5 at hlt; omega)
      (by intro k _ _; dsimp [addr]; omega)
    refine ⟨it',⟨out⟩,rfl,hnext,hen.trans hend,?_⟩
    rw [hout,Std.Array.set_val_eq]
    change it.start.val < 5 at hlt
    simp only [value,addr,word,Fin.val_zero, Nat.add_zero, Fin.val_one,hx,hy,hix,hiy]
    have hs0 : 2*it.start.val < s.v.val.length := by omega
    have hh0 : 2*it.start.val < h.v.val.length := by omega
    rw [getElem!_pos s.v.val _ hs0, getElem!_pos h.v.val _ hh0] at current
    have hs1 : 2*it.start.val+1 < s.v.val.length := by omega
    have hh1 : 2*it.start.val+1 < h.v.val.length := by omega
    rw [getElem!_pos s.v.val _ hs1, getElem!_pos h.v.val _ hh1] at neighbor
    rw [getElem!_pos h.v.val _ hh0,getElem!_pos h.v.val _ hh1,current,neighbor]
  · rintro it s heq hend
    unfold Poly1305Neon.finish_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

/-- Completing a carried pair adds the ten decoded digits to the products. -/
theorem add_pair_spec (h p : Fe1305x2) (hh : ∀ i, (lane h i).Bounded 28) (hp : ∀ i, (lane p i).Bounded 28) :
    Poly1305Neon.add_bytes_loop ⟨0#usize,10#usize⟩ h p ⦃ a _ =>
      ∀ i, lane a i = (lane h i).plus (lane p i) ⦄ := by
  unfold Poly1305Neon.add_bytes_loop
  let addr : Nat → Nat := id
  let value : Nat → U32 := fun j => core.num.U32.wrapping_add h.v.val[j]! p.v.val[j]!
  apply WP.spec_mono (range_writes Fe1305x2.v (fun a => (a,p)) (Poly1305Neon.add_bytes_loop.body p)
    0#usize 10#usize (by decide) h addr value (by intro a b eq; dsimp [addr] at eq; omega)
    (by intro j hj; change j < 10 at hj; dsimp [addr]; omega) ?_ ?_)
  · rintro out ⟨a,eq,update,frame⟩
    subst out
    intro i
    apply lane_add_words (hh i) (hp i)
    intro j hj
    exact update (2*j+i.val) (by simp) (by have := i.isLt; change _ < 10; omega)
  · rintro it s hlo hlt hend inv
    unfold Poly1305Neon.add_bytes_loop.body
    simp only [lift, bind_ok]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    step as ⟨out,hout⟩
    have current := inv.2 (it.start.val) (by change it.start.val < 10 at hlt; omega)
      (by intro k _ hk; dsimp [addr]; omega)
    have ls : s.v.val.length = 12 := s.v.property
    have lh : h.v.val.length = 12 := h.v.property
    have lp : p.v.val.length = 12 := p.v.property
    refine ⟨it',⟨out⟩,rfl,hnext,hen.trans hend,?_⟩
    rw [hout,Std.Array.set_val_eq]
    change it.start.val < 10 at hlt
    simp only [value,addr,id_eq,hx,hy]
    have hs0 : it.start.val < s.v.val.length := by omega
    have hh0 : it.start.val < h.v.val.length := by omega
    rw [getElem!_pos s.v.val _ hs0, getElem!_pos h.v.val _ hh0] at current
    have hp0 : it.start.val < p.v.val.length := by omega
    rw [getElem!_pos h.v.val _ hh0, getElem!_pos p.v.val _ hp0, current]
  · rintro it s heq hend
    unfold Poly1305Neon.add_bytes_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

/-- For a single final block, the odd lane multiplies by one. -/
theorem odd_one (r : Fe1305x2) :
    Poly1305Neon.finish_loop1 ⟨1#usize,5#usize⟩ (r.v.set 1#usize 1#u32) ⦃ v =>
      lane ⟨v⟩ 0 = lane r 0 ∧ lane ⟨v⟩ 1 = ⟨1,0,0,0,0⟩ ⦄ := by
  unfold Poly1305Neon.finish_loop1
  apply WP.spec_mono (range_writes id id Poly1305Neon.finish_loop1.body 1#usize 5#usize (by decide)
    (r.v.set 1#usize 1#u32) oddAddr (fun _ => 0#u32) odd_inj odd_fit ?_ ?_)
  · rintro out ⟨a,eq,updated,frame⟩
    subst out
    have len : r.v.val.length = 12 := r.v.property
    constructor
    · apply lane_same
      intro j hj
      have he := frame (2*j) (by omega) (by intro k _ _; unfold oddAddr; omega)
      change a.val[2*j]! = (r.v.set 1#usize 1#u32).val[2*j]! at he
      simp only [word,Fin.val_zero,Nat.add_zero,id_eq]
      rw [he,Std.Array.set_val_eq, getElem!_pos _ (2*j) (by simp; omega),
        List.getElem_set, ite_eq_right (by change 1 ≠ 2*j; omega), getElem!_pos r.v.val (2*j) (by omega)]
    · have first := frame 1 (by decide) (by intro k lo _; change 1 ≤ k at lo; unfold oddAddr; omega)
      have h1 : a.val[1]! = 1#u32 := by simpa [Std.Array.set_val_eq, len] using first
      change lane ⟨a⟩ 1 = _
      rw [lane_five]
      apply five_congr _ (fun j => if j = 0 then 1 else 0)
      intro j hj
      by_cases zero : j = 0
      · subst j; exact congrArg (fun w : U32 => w.val) h1
      · rw [ite_eq_right zero]
        exact congrArg (fun w : U32 => w.val) (updated j (by change 1 ≤ j; omega) hj)
  · rintro it s hlo hlt hend inv
    unfold Poly1305Neon.finish_loop1.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hnext,hen⟩
    subst ho
    step as ⟨index,hi⟩
    step as ⟨dest,hd⟩
    step as ⟨out,hout⟩
    exact ⟨it',out,rfl,hnext,hen.trans hend,by simp only [id_eq,hout,Std.Array.set_val_eq,hd,hi]; rfl⟩
  · rintro it s heq hend
    unfold Poly1305Neon.finish_loop1.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
    subst ho
    simp [WP.spec_ok]

end rind.armv7.poly1305
