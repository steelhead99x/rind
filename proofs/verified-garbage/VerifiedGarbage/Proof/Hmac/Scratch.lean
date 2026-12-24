module

public import VerifiedGarbage.Spec.Hmac.Generic
import VerifiedGarbage.Proof.Sha1.Stream
import VerifiedGarbage.Spec.Sha256.Contract
import VerifiedGarbage.Proof.Sha512.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Framework.InstancePriority
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# HMAC's postconditions read memory only within the buffers

`init` and `finalize` keep their working space in a frame of their own
(`Verified.stackScratch`); on x86 and ARMv7, where the frame also holds a
copy of the arguments passed on the stack, that needs their pre- and
postconditions to read the memory on entry only within the function's
buffers: the key (`initPost_local`), and the two streaming states, through
the hash function's `Repr` (`finalizePost_local`, for a hash function whose
`Repr` depends only on its state's bytes: `ReprLocal`, which each instance's
hash function has).
-/

@[expose] public section

namespace VG.Proof.Hmac

open VG.Spec.Hmac

/-- The streaming states of `S` represent a message by their bytes alone. -/
def ReprLocal (S : StreamingHash) : Prop :=
  ∀ {m₁ m₂ : Mem} {p : Addr} {msg : List Byte},
    (∀ i < S.stateBytes, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i)) →
    S.Repr m₁ p msg → S.Repr m₂ p msg

theorem sha1_local : ReprLocal sha1S := fun h hr => Sha1.Stream.repr_congr h hr
theorem sha256_local : ReprLocal sha256S := fun h hr => Sha256.Stream.repr_congr h hr
theorem sha384_local : ReprLocal sha384S := fun h hr => Sha512.Stream.repr_congr h hr
theorem sha512_local : ReprLocal sha512S := fun h hr => Sha512.Stream.repr_congr h hr
theorem sha512_224_local : ReprLocal sha512_224S := fun h hr => Sha512.Stream.repr_congr h hr
theorem sha512_256_local : ReprLocal sha512_256S := fun h hr => Sha512.Stream.repr_congr h hr

variable (S : StreamingHash) (pb : Nat)

theorem initPre_local : ∀ vs m₁ m₂, vs.length = ((initSig S).words pb).length →
    (∀ b ∈ Sig.bufs (initSig S).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply ((initSig S).words pb) (initPre S pb) vs m₁ →
      Curry.apply ((initSig S).words pb) (initPre S pb) vs m₂ := by
  intro vs _ _ hlen _ h
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
  replace hlen := Nat.succ.inj hlen
  iterate 3
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  exact h

theorem initPost_local : ∀ vs m₁ m₂ m' r, vs.length = ((initSig S).words pb).length →
    (∀ b ∈ Sig.bufs (initSig S).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply ((initSig S).words pb) (initPost S pb) vs m₁ m' r →
      Curry.apply ((initSig S).words pb) (initPost S pb) vs m₂ m' r := by
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨key, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨kl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [initSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hb
  have hk : ∀ i < (kl.setWidth pb).toNat, m₂ (key + BitVec.ofNat 64 i) = m₁ (key + BitVec.ofNat 64 i) :=
    fun i hi => by
      have := Nat.mod_le kl.toNat (2 ^ pb)
      have := kl.isLt
      rw [BitVec.toNat_setWidth] at hi
      exact (hb.2.2 _ (Offset.contains_base _ (by simp only [Elem.size]; omega_arith) (by omega_arith))).symm
  change Curry.apply [ArgWord.addr, ArgWord.addr, ArgWord.addr, ArgWord.int pb] (initPost S pb) _ m₁ m' r
    at h
  change Curry.apply [ArgWord.addr, ArgWord.addr, ArgWord.addr, ArgWord.int pb] (initPost S pb) _ m₂ m' r
  dsimp only [Curry.apply, initPost] at h ⊢
  rw [show Spec.Sha256.bytesAt m₂ (ArgWord.addr.ofRaw key) ((ArgWord.int pb).ofRaw kl).toNat =
    Spec.Sha256.bytesAt m₁ key (kl.setWidth pb).toNat from Sha256.Stream.bytesAt_congr hk]
  exact h

theorem finalizePost_local (hR : ReprLocal S) (hS : S.stateBytes < 2 ^ 64) : ∀ vs m₁ m₂ m' r,
    vs.length = ((finalizeSig S).words pb).length →
    (∀ b ∈ Sig.bufs (finalizeSig S).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply ((finalizeSig S).words pb) (finalizePost S pb) vs m₁ m' r →
      Curry.apply ((finalizeSig S).words pb) (finalizePost S pb) vs m₂ m' r := by
  intro vs m₁ m₂ m' r hlen hb h
  obtain ⟨inn, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  iterate 2
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [finalizeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Elem.size, Nat.mul_one] at hb
  have hs : ∀ (p : Addr), (∀ a, Region.Contains ⟨p, S.stateBytes⟩ a 1 → m₁ a = m₂ a) →
      ∀ i < S.stateBytes, m₁ (p + BitVec.ofNat 64 i) = m₂ (p + BitVec.ofNat 64 i) :=
    fun p hp i hi => hp _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hS, hi]))
  intro k0 text h1 h2 hri hc hro
  exact h k0 text h1 h2 (hR (hs _ hb.1) hri) hc (hR (hs _ hb.2.1) hro)


/-- `finalizePost` reads the memory on return only within the digest. -/
theorem finalizePostOut_local : ∀ vs m m₁ m₂ r, vs.length = ((finalizeSig S).words pb).length →
    (∀ b ∈ Sig.bufs (finalizeSig S).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply ((finalizeSig S).words pb) (finalizePost S pb) vs m m₁ r →
      Curry.apply ((finalizeSig S).words pb) (finalizePost S pb) vs m m₂ r := by
  intro vs m m₁ m₂ r hlen hb h
  obtain ⟨inn, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain ⟨ot, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [finalizeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Elem.size, Nat.mul_one] at hb
  have ho : ∀ i < S.digestBytes, m₂ (ot + BitVec.ofNat 64 i) = m₁ (ot + BitVec.ofNat 64 i) :=
    fun i hi => (hb.2.2 _ (by
      simp only [Region.Contains]
      rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
      have := Nat.mod_le i (2 ^ 64)
      omega_using [hi, this])).symm
  intro k0 text h1 h2 hri hc hro
  rw [show Spec.Sha256.bytesAt m₂ (ArgWord.addr.ofRaw ot) S.digestBytes =
    Spec.Sha256.bytesAt m₁ ot S.digestBytes from Sha256.Stream.bytesAt_congr ho]
  exact h k0 text h1 h2 hri hc hro

end VG.Proof.Hmac
