module
public import Rind.Mcu.Poly1305Tag
public import Rind.VgChaCha20Glue
public import Rind.Iter
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Both block loads

Express each input of the two loops as the sixteen bytes it occupies.
The same induction over a slice iterator then works for both. Flattening
the aligned words back to bytes recovers the original input independently
of the address chosen by the alignment model.
-/

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)
open rind.armv7.hacl (accumulate accumulate_append)
open rind.spec.vg (wordBytes length_wordBytes)

abbrev WordBlock := Std.Array U32 4#usize
abbrev ByteBlock := Std.Array U8 16#usize

theorem wordBlock_eq (b : WordBlock) : ∃ a c d e, b = four a c d e := by
  obtain ⟨a,c,d,e,h⟩ := vg.list4 b.val b.property
  exact ⟨a,c,d,e,Std.Array.ext _ _ h⟩

theorem wordBlock_val (a b c d : U32) :
    poly1305.leNum (wordBytes (four a b c d).val) = (d.bv ++ c.bv ++ b.bv ++ a.bv).toNat := by
  simp only [wordBytes, four, Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, wordBytes_join]
  exact ofDigits_toLEBytes _

theorem load_spec (b : ByteBlock) :
    le_words b ⦃ w => wordBytes w.val = bvs b.val ⦄ := by
  unfold le_words
  step*
  change i.bv.toLEBytes ++ (i1.bv.toLEBytes ++ (i2.bv.toLEBytes ++ (i3.bv.toLEBytes ++ []))) = _
  rw [i_post,i1_post,i2_post,i3_post]
  iterate 4 rw [rind.vale.toLEBytes_cast, rind.vale.toLEBytes_fromLEBytes]
  change [b0.bv,b1.bv,b2.bv,b3.bv,b4.bv,b5.bv,b6.bv,b7.bv,b8.bv,b9.bv,b10.bv,b11.bv,
    b12.bv,b13.bv,b14.bv,b15.bv] = b.val.map (·.bv)
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  apply List.ext_getElem (by simp)
  intro k _ hk
  simp at hk
  interval_cases k <;> simp

/-- The high bit is supplied by the flag for whole blocks. For a short
final block, the caller has already put the one in its 16-byte buffer. -/
def Encoded (flag : U32) (raw msg : List (BitVec 8)) : Prop :=
  (flag = 16777216#u32 ∧ msg = raw) ∨
  (flag = 0#u32 ∧ raw.length = 16 ∧ msg ≠ [] ∧ msg.length < 16 ∧
    poly1305.leNum raw = poly1305.leNum msg + 2^(8*msg.length))

/-- One iteration consumes sixteen input bytes, but only as many message
bytes as remain. The short case has exactly one iteration. -/
theorem advance (st : Blocks) (w : WordBlock) (r : Limbs) (acc : Nat)
    (flag : U32) (msg pre rest : List (BitVec 8)) (hp : pre.length % 16 = 0)
    (input : Encoded flag (pre ++ wordBytes w.val ++ rest) msg)
    (hs : Working st r flag (accumulate r.value acc (msg.take pre.length))) (hr : Tight r) :
    st.block w ⦃ out => Working out r flag
      (accumulate r.value acc (msg.take (pre.length + 16))) ⦄ := by
  have hl : (wordBytes w.val).length = 16 := by simp [length_wordBytes]
  obtain ⟨a,b,c,d,rfl⟩ := wordBlock_eq w
  rcases input with ⟨rfl,rfl⟩ | ⟨rfl,h16,hne,hlt,hnum⟩
  · rw [List.append_assoc,List.take_left] at hs
    rw [← show (pre ++ wordBytes (four a b c d).val).length = pre.length + 16 by
      rw [List.length_append,hl], List.take_left, accumulate_append _ _ _ _ hp]
    apply block_spec _ _ _ _ _ _ _ _ _ hs hr (Or.inr rfl) _ _ hl.le
    · rw [wordBlock_val, hl]; rfl
    · exact List.ne_nil_of_length_pos (by omega)
  · rw [List.length_append,List.length_append,hl] at h16
    have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hpre,hrest,List.nil_append,List.append_nil,wordBlock_val] at hnum
    simp only [hpre,List.length_nil,List.take_zero,rind.armv7.hacl.accumulate_nil] at hs
    rw [hpre,List.length_nil,Nat.zero_add,List.take_of_length_le hlt.le]
    apply block_spec _ _ _ _ _ _ _ _ _ hs hr (Or.inl rfl) _ hne hlt.le
    simpa using hnum

def run {T : Type} (f : T → Blocks → Result Blocks) (input : Slice T) (s : Blocks) : Result Blocks :=
  loop (fun (it, st) => do
    let (o, it') ← core.slice.iter.IteratorSliceIter.next it
    match o with
    | none => ok (.done st)
    | some b =>
      let st' ← f b st
      ok (.cont (it', st'))) ((⟨input, 0⟩ : core.slice.iter.Iter T), s)

theorem flat_length {T : Type} {n : Nat} (g : T → List (BitVec 8))
    (hg : ∀ t, (g t).length = n) (l : List T) : (l.flatMap g).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [hg, ih, Nat.add_mul, Nat.add_comm]

theorem run_spec {T : Type} (f : T → Blocks → Result Blocks) (g : T → List (BitVec 8))
    (input : Slice T) (st : Blocks) (r : Limbs) (acc : Nat) (flag : U32) (msg : List (BitVec 8))
    (hs : Working st r flag acc) (enc : Encoded flag (input.val.flatMap g) msg)
    (hg : ∀ t, (g t).length = 16)
    (hf : ∀ b s (pre rest : List (BitVec 8)), pre.length % 16 = 0 → Encoded flag (pre ++ g b ++ rest) msg →
      Working s r flag (accumulate r.value acc (msg.take pre.length)) →
      f b s ⦃ out => Working out r flag (accumulate r.value acc (msg.take (pre.length + 16))) ⦄) :
    run f input st ⦃ out => Working out r flag (accumulate r.value acc msg) ⦄ := by
  unfold run
  apply loop.spec_decr_nat (fun x => input.length - x.1.i)
    (fun x => x.1.slice = input ∧ x.1.i ≤ input.length ∧ Working x.2 r flag
      (accumulate r.value acc (msg.take (x.1.i * 16))))
  · rintro ⟨⟨sl, j⟩, s⟩ ⟨hsl,hj,hst⟩
    simp only at hsl hj hst ⊢
    subst hsl
    simp only [core.slice.iter.IteratorSliceIter.next]
    by_cases hlt : j < sl.length
    · rw [dite_eq_left (by simpa [Slice.len] using hlt)]
      simp only [bind_ok]
      have ht : sl.val.take (j+1) = sl.val.take j ++ [sl[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt)]
        rfl
      have decomp := congrArg (List.flatMap g) (List.take_append_drop (j+1) sl.val)
      simp only [ht, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at decomp
      rw [← decomp] at enc
      have size : ((sl.val.take j).flatMap g).length = j * 16 := by
        rw [flat_length _ hg,List.length_take,min_eq_left hlt.le]
      have step' := hf sl[j] s ((sl.val.take j).flatMap g) ((sl.val.drop (j+1)).flatMap g) (by rw [size]; omega) enc (by rw [size]; exact hst)
      apply WP.spec_bind step'
      intro s' hs'
      apply (WP.spec_ok _).2
      refine ⟨⟨rfl, hlt, ?_⟩,by simp only; omega⟩
      rw [size, ← Nat.succ_mul] at hs'
      exact hs'
    · rw [dite_eq_right (by simpa [Slice.len] using hlt)]
      have hlen : msg.length ≤ j * 16 := by
        have hj' : j = sl.val.length := by unfold Slice.length at *; omega
        rw [hj', ← flat_length g hg]
        rcases enc with ⟨_,rfl⟩ | ⟨_,hl,_,hm,_⟩ <;> omega
      rw [List.take_of_length_le hlen] at hst
      simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact hst
  · simpa [rind.armv7.hacl.accumulate_nil] using hs

theorem byte_loop (input : Slice ByteBlock) (st : Blocks) (r : Limbs) (acc : Nat)
    (flag : U32) (msg : List (BitVec 8)) (hs : Working st r flag acc) (hr : Tight r)
    (enc : Encoded flag (input.val.flatMap fun b => bvs b.val) msg) :
    Poly1305.blocks_loop0 ⟨input,0⟩ st ⦃ out => Working out r flag (accumulate r.value acc msg) ⦄ := by
  let f (b : ByteBlock) (s : Blocks) : Result Blocks := do
    let w ← le_words b
    s.block w
  have eq : Poly1305.blocks_loop0 ⟨input,0⟩ st = run f input st := by
    simp only [Poly1305.blocks_loop0, Poly1305.blocks_loop0.body, run, f, Aeneas.Std.bind_assoc]
    congr 1
    funext x
    apply congrArg (Aeneas.Std.bind _)
    funext ⟨o,it⟩
    cases o <;> rfl
  rw [eq]
  apply run_spec f (fun b : ByteBlock => bvs b.val) input st r acc flag msg hs enc (fun b => by simp [bvs])
  intro b s pre rest hp hi h
  unfold f
  apply WP.spec_bind (load_spec b)
  intro w hw
  rw [← hw] at hi
  exact advance _ _ _ _ _ _ _ _ hp hi h hr

theorem word_loop (input : Slice WordBlock) (st : Blocks) (r : Limbs) (acc : Nat)
    (flag : U32) (msg : List (BitVec 8)) (hs : Working st r flag acc) (hr : Tight r)
    (enc : Encoded flag (input.val.flatMap fun b => wordBytes b.val) msg) :
    Poly1305.blocks_loop1 ⟨input,0⟩ st ⦃ out => Working out r flag (accumulate r.value acc msg) ⦄ := by
  have eq : Poly1305.blocks_loop1 ⟨input,0⟩ st = run (fun b s => s.block b) input st := by
    unfold Poly1305.blocks_loop1 run
    congr 1
    funext x
    unfold Poly1305.blocks_loop1.body
    apply congrArg (Aeneas.Std.bind _)
    funext ⟨o,it⟩
    cases o <;> rfl
  rw [eq]
  exact run_spec (fun b s => s.block b) (fun b => wordBytes b.val) input st r acc flag msg hs enc
    (fun b => by simp [length_wordBytes]) (fun _ _ _ _ hp hi h => advance _ _ _ _ _ _ _ _ hp hi h hr)

theorem aligned_spec (s : Slice U8) :
    words.aligned s ⦃ out => ∀ w, out = some w → wordBytes w.val = bvs s.val ⦄ := by
  unfold words.aligned
  split
  · rename_i h
    have h4 : s.length % 4 = 0 := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    apply WP.spec_bind (as_chunks_whole 4#usize (by decide) s h4)
    rintro ⟨bs,_⟩ hb
    simp only [uncurry_apply_pair, WP.spec_ok, Option.some.injEq]
    rintro _ rfl
    rw [Slice.from_val, ← hb]
    have conv (a : Std.Array U8 4#usize) :
        (core.num.U32.from_le_bytes a).bv.toLEBytes = a.val.map (·.bv) := by
      change ((BitVec.fromLEBytes (a.val.map U8.bv)).cast (by simp : 8 * (a.val.map U8.bv).length = 32)).toLEBytes = _
      rw [rind.vale.toLEBytes_cast, rind.vale.toLEBytes_fromLEBytes]
    simp only [wordBytes, bvs, List.map_map, List.flatMap_map, Function.comp_def, List.map_flatMap, conv]
  · simp

/-- Key digits and accumulator invariant shared between calls to `blocks`. -/
def Hash (p : Poly1305) (r : Limbs) (acc : Nat) : Prop :=
  represents p.r r ∧ Tight r ∧ ∃ h, represents p.h h ∧ Acc h ∧ h.value ≡ acc [MOD poly1305.p]

theorem start_spec (flag : U32) (p : Poly1305) (r : Limbs) (a : Nat) (h : Hash p r a) :
    Blocks.new p flag ⦃ st => Working st r flag a ⦄ := by
  obtain ⟨⟨v,w,x,y,z,hr,rfl⟩,_,_,⟨b,c,d,e,f,hh,rfl⟩,hb,hv⟩ := h
  simp only [Blocks.new, hr, five_1, five_2, five_3, five_4, times5, bind_ok, WP.spec_ok, hh]
  exact ⟨b,c,d,e,f,v,w,x,y,z,rfl,rfl,hb,hv⟩

theorem stop_spec (p : Poly1305) (r : Limbs) (a a' : Nat) (h : Hash p r a)
    (flag : U32) (st : Blocks) (hs : Working st r flag a') :
    Hash {p with h := st.h} r a' := by
  obtain ⟨b,c,d,e,f,v,w,x,y,z,rfl,rfl,hh,hv⟩ := hs
  exact ⟨h.1,h.2.1,_,⟨b,c,d,e,f,rfl,rfl⟩,hh,hv⟩

theorem encoded_spec (flag : U32) (msg : List (BitVec 8)) (p : Poly1305) (input : Slice ByteBlock) (r : Limbs) (a : Nat)
    (h : Hash p r a) (hl : (input.val.flatMap (·.val)).length ≤ Usize.max)
    (enc : Encoded flag (bvs (input.val.flatMap (·.val))) msg) :
    p.blocks input flag ⦃ out =>
      out.bw = p.bw ∧ out.s = p.s ∧ Hash out r (accumulate r.value a msg) ⦄ := by
  unfold Poly1305.blocks
  apply WP.spec_bind (start_spec flag p r a h)
  intro st hs
  simp only [core.slice.SliceArray.as_flattened, hl, ↓reduceDIte, bind_ok]
  apply WP.spec_bind (aligned_spec _)
  intro o ho
  cases o with
  | none =>
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    apply WP.spec_bind (byte_loop input st r a flag msg hs h.2.1 (by
      simpa [bvs, List.map_flatMap, Function.comp_def] using enc))
    intro st' hs'
    exact (WP.spec_ok _).2 ⟨rfl,rfl,stop_spec p _ _ _ h _ st' hs'⟩
  | some words =>
    have hw := ho words rfl
    rw [Slice.from_val] at hw
    have hl16 := flat_length (fun b : ByteBlock => bvs b.val) (n := 16) (by intro b; simp [bvs]) input.val
    have len := congrArg List.length hw
    rw [length_wordBytes] at len
    have hf : bvs (input.val.flatMap (·.val)) = input.val.flatMap (fun b => bvs b.val) := by
      simp [bvs, List.map_flatMap]
    rw [hf,hl16] at len
    have h4 : words.length % 4 = 0 := by unfold Slice.length; omega
    apply WP.spec_bind (as_chunks_whole 4#usize (by decide) words h4)
    rintro ⟨bs,_⟩ hb
    simp only [uncurry_apply_pair, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    rw [← hw, ← hb] at enc
    apply WP.spec_bind (word_loop bs st r a flag msg hs h.2.1 (by
      simpa [wordBytes, List.map_flatMap, List.flatMap_assoc, Function.comp_def] using enc))
    intro st' hs'
    exact (WP.spec_ok _).2 ⟨rfl,rfl,stop_spec p _ _ _ h _ st' hs'⟩

theorem blocks_spec (p : Poly1305) (input : Slice ByteBlock) (r : Limbs) (a : Nat)
    (h : Hash p r a) (hl : (input.val.flatMap (·.val)).length ≤ Usize.max) :
    p.blocks input 16777216#u32 ⦃ out =>
      out.bw = p.bw ∧ out.s = p.s ∧ Hash out r (accumulate r.value a (bvs (input.val.flatMap (·.val)))) ⦄ :=
  encoded_spec _ _ _ _ _ _ h hl (Or.inl ⟨rfl,rfl⟩)

end rind.mcu.poly
