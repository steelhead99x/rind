module
public import Rind.Mcu.Poly1305Split
public import Rind.Mcu.Poly1305Words
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Decoding and absorbing a block

The input number is the concatenation of the four little-endian words.
The top limb has room for the bit after a full 16-byte block. A short
block arrives with that bit already set in the byte buffer.
-/

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)

def decoded (a b c d : U32) : Std.Array U32 5#usize :=
  let (v,w,x,y,z) := digits a.bv b.bv c.bv d.bv
  five ⟨v⟩ ⟨w⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩

theorem limbs_eq (a b c d : U32) : limbs (four a b c d) = ok (decoded a b c d) := by
  have shr26 (u : U32) : (u >>> 26#i32) = ok (⟨u.bv >>> (26 : Nat)⟩ : U32) := rfl
  have shr20 (u : U32) : (u >>> 20#i32) = ok (⟨u.bv >>> (20 : Nat)⟩ : U32) := rfl
  have shr14 (u : U32) : (u >>> 14#i32) = ok (⟨u.bv >>> (14 : Nat)⟩ : U32) := rfl
  have shr8 (u : U32) : (u >>> 8#i32) = ok (⟨u.bv >>> (8 : Nat)⟩ : U32) := rfl
  have shl6 (u : U32) : (u <<< 6#i32) = ok (⟨u.bv <<< (6 : Nat)⟩ : U32) := rfl
  have shl12 (u : U32) : (u <<< 12#i32) = ok (⟨u.bv <<< (12 : Nat)⟩ : U32) := rfl
  have shl18 (u : U32) : (u <<< 18#i32) = ok (⟨u.bv <<< (18 : Nat)⟩ : U32) := rfl
  simp only [limbs, four_0, four_1, four_2, four_3, shr26, shr20, shr14, shr8, shl6, shl12, shl18,
    lift, bind_ok, MASK]
  rfl

theorem limbs_spec (a b c d : U32) :
    limbs (four a b c d) ⦃ l => ∃ v w x y z, l = five v w x y z ∧
      v.val < radix ∧ w.val < radix ∧ x.val < radix ∧ y.val < radix ∧ z.val < 2^24 ∧
      (nums v w x y z).value = (d.bv ++ c.bv ++ b.bv ++ a.bv).toNat ⦄ := by
  rw [limbs_eq, WP.spec_ok]
  have h := unpack a.bv b.bv c.bv d.bv
  unfold decoded
  generalize digits a.bv b.bv c.bv d.bv = ds at h ⊢
  obtain ⟨v,w,x,y,z⟩ := ds
  obtain ⟨hv,hw,hx,hy,hz,eq⟩ := h
  refine ⟨⟨v⟩,⟨w⟩,⟨x⟩,⟨y⟩,⟨z⟩,rfl,hv,hw,hx,hy,hz,?_⟩
  rw [← eq]
  change v.toNat < 2^26 at hv
  change w.toNat < 2^26 at hw
  change x.toNat < 2^26 at hx
  change y.toNat < 2^26 at hy
  change z.toNat < 2^24 at hz
  simp only [nums, UScalar.val, Limbs.value,
    BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth]
  omega

/-- The high bit is disjoint from the top limb. -/
theorem high_val (z flag : U32) (hz : z.val < 2^24) (hf : flag.val = 0 ∨ flag.val = 2^24) :
    (z ||| flag).val = z.val + flag.val := by
  rw [UScalar.val_or]
  rcases hf with h | h
  · simp [h]
  · rw [h, Nat.lor_comm, Nat.add_comm]
    simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_add_eq_or_of_lt hz 1).symm

theorem or_lt (a b c d : U32) (ha : a.val < 2^27) (hb : b.val < 2^27)
    (hc : c.val < 2^27) (hd : d.val < 2^27) :
    (a ||| b ||| c ||| d) < 134217728#u32 := by
  have h (x y z w : BitVec 32) (hx : x < 134217728) (hy : y < 134217728)
      (hz : z < 134217728) (hw : w < 134217728) : x ||| y ||| z ||| w < 134217728 := by
    bv_decide
  exact h a.bv b.bv c.bv d.bv ha hb hc hd

def state (h : Std.Array U32 5#usize) (v w x y z flag : U32) : Blocks :=
  ⟨h, five v w x y z, four (fiveTimes w) (fiveTimes x) (fiveTimes y) (fiveTimes z), flag⟩

/-- The translated addition, including both debug assertions. -/
theorem add_reduce (a b c d e m n o p q v w x y z flag : U32)
    (hh : Acc (nums a b c d e)) (hr : Tight (nums v w x y z))
    (hm : m.val < radix ∧ n.val < radix ∧ o.val < radix ∧ p.val < radix ∧ q.val < 2^24)
    (hf : flag.val = 0 ∨ flag.val = 2^24) :
    let sum := core.num.U32.wrapping_add
    let i := sum a m
    let j := sum b n
    let k := sum c o
    let l := sum d p
    let t := sum e (q ||| flag)
    (i ||| k ||| l ||| t) < 134217728#u32 ∧ j < 134217792#u32 ∧
      reduce (five i j k l t) (five v w x y z)
        (four (fiveTimes w) (fiveTimes x) (fiveTimes y) (fiveTimes z)) ⦃ r =>
        represents r (carry (columns (add (nums a b c d e) (nums m n o p (q ||| flag)))
          (nums v w x y z))) ⦄ := by
  intro sum i j k l t
  have hq := high_val _ _ hm.2.2.2.2 hf
  simp only [Acc, nums, radix] at hh hm
  have fits (u s : U32) (hu : u.val + s.val < inputBound) : (sum u s).val = u.val + s.val := by
    rw [show sum = core.num.U32.wrapping_add from rfl, core.num.U32.wrapping_add_val_eq]
    apply Nat.mod_eq_of_lt
    simp only [inputBound, UScalar.size, UScalarTy.numBits] at hu ⊢
    omega
  have hi : i.val = a.val + m.val := fits a m (by unfold inputBound; omega)
  have hj : j.val = b.val + n.val := fits b n (by unfold inputBound; omega)
  have hk : k.val = c.val + o.val := fits c o (by unfold inputBound; omega)
  have hl : l.val = d.val + p.val := fits d p (by unfold inputBound; omega)
  have ht : t.val = e.val + (q ||| flag).val := fits e _ (by unfold inputBound; omega)
  refine ⟨or_lt _ _ _ _ (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
  · change j.val < 134217792
    omega
  · have hsum : add (nums a b c d e) (nums m n o p (q ||| flag)) = nums i j k l t := by
      simp only [add, nums, hi,hj,hk,hl,ht]
    rw [hsum]
    apply reduce_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr <;> unfold inputBound <;> omega

/-- A working state represents the current RFC accumulator modulo the prime.
The extra room in the second digit is restored at every iteration. -/
def Working (st : Blocks) (r : Limbs) (flag : U32) (acc : Nat) : Prop :=
  ∃ a b c d e v w x y z,
    st = state (five a b c d e) v w x y z flag ∧ nums v w x y z = r ∧
    Acc (nums a b c d e) ∧ (nums a b c d e).value ≡ acc [MOD poly1305.p]

set_option maxHeartbeats 1200000 in
/-- One call to the Rust block function advances the RFC accumulator. -/
theorem block_spec (st : Blocks) (u₀ u₁ u₂ u₃ flag : U32) (r : Limbs) (acc : Nat) (bs : List (BitVec 8))
    (hst : Working st r flag acc) (hr : Tight r) (hf : flag.val = 0 ∨ flag.val = 2^24)
    (hv : (u₃.bv ++ u₂.bv ++ u₁.bv ++ u₀.bv).toNat + 2^104*flag.val =
        poly1305.leNum bs + 2^(8*bs.length)) (hne : bs ≠ []) (hlen : bs.length ≤ 16) :
    st.block (four u₀ u₁ u₂ u₃) ⦃ out =>
      Working out r flag (rind.armv7.hacl.accumulate r.value acc bs) ⦄ := by
  obtain ⟨a,b,c,d,e,v,w,x,y,z,rfl,rfl,hh,ha⟩ := hst
  simp only [Blocks.block, state, five_0, five_1, five_2, five_3, five_4, bind_ok]
  apply WP.spec_bind (limbs_spec u₀ u₁ u₂ u₃)
  rintro _ ⟨m,n,o,p,q,rfl,hm,hn,ho,hp,hq,hval⟩
  have htop := high_val q flag hq hf
  have ht : Tight (nums m n o p (q ||| flag)) := by
    refine ⟨hm,hn,ho,hp,?_⟩
    change (q ||| flag).val < 2^26
    omega
  have hnum : (nums m n o p (q ||| flag)).value = poly1305.leNum bs + 2^(8*bs.length) := by
    rw [← hv, ← hval]
    simp only [nums, Limbs.value, htop]
    ring
  obtain ⟨hinv,heq⟩ := absorb _ _ _ acc bs hh ht hr ha hnum hne hlen
  obtain ⟨hassert,hassert',hred⟩ :=
    add_reduce a b c d e m n o p q v w x y z flag hh hr ⟨hm,hn,ho,hp,hq⟩ hf
  have shift27 : (1#u32 <<< 27#i32) = ok 134217728#u32 := rfl
  have shift6 : (1#u32 <<< 6#i32) = ok 64#u32 := rfl
  simp only [five_0, five_1, five_2, five_3, five_4, lift, bind_ok, low.ct.into_public, shift27,
    shift6, (massert_ok _).2 hassert]
  step as ⟨limit,hlimit⟩
  have hlim : limit = 134217792#u32 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [hlim, (massert_ok _).2 hassert', bind_ok]
  apply WP.spec_bind hred
  rintro _ ⟨a',b',c',d',e',rfl,hout⟩
  simp only [five_0, five_1, five_2, five_3, five_4, bind_ok, WP.spec_ok]
  refine ⟨a',b',c',d',e',v,w,x,y,z,rfl,rfl,?_,?_⟩
  · rw [hout]; exact hinv
  · rw [hout]; exact heq

end rind.mcu.poly
