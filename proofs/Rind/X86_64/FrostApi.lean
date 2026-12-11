module
public import Rind.X86_64.FrostGroup
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.CtEqual
import all Aeneas.Std.Core.Cmp -- Unfold PartialEq.ne.default in the suite and key comparisons and ne_of_eq.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.frost

/-!
# FROST's public API over any group

The public functions check that their arguments share a suite and a group
key, then run the generic code on their suite's group. Each theorem here
proves one from `Rind.X86_64.FrostGroup`'s contract for the group the suite
`sid` dispatches to, given as the hypothesis `hdisp`, which each suite's
proof discharges by `rfl`.
-/

namespace rind.x86_64.Frost

deriving instance DecidableEq for high.frost.SuiteId

variable {G Sc E H : Type} {inst : high.frost.Group G Sc E H} {S : Suite} {sid : high.frost.SuiteId}

theorem suite_id (sid : high.frost.SuiteId) : high.frost.SuiteId.suite sid = ok { id := sid } := by
  cases sid <;> simp [high.frost.SuiteId.suite, high.frost.ED25519_SHA512, high.frost.RISTRETTO255_SHA512,
    high.frost.P256_SHA256]

theorem suiteId_ne (a b : high.frost.SuiteId) :
    core.cmp.PartialEq.ne.trait_default high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId a b =
      ok (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId.eq] <;> decide

theorem suite_ne (a b : high.frost.SuiteId) :
    core.cmp.impls.PartialEqShared.ne high.frost.Suite.Insts.CoreCmpPartialEqSuite { id := a } { id := b } =
      ok (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq,
    high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId.eq] <;> decide

theorem suite_ne_default (a b : high.frost.SuiteId) :
    core.cmp.PartialEq.ne.default high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq { id := a } { id := b } =
      ok (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.default, high.frost.Suite.Insts.CoreCmpPartialEqSuite.eq,
    high.frost.SuiteId.Insts.CoreCmpPartialEqSuiteId.eq] <;> decide

theorem pk_eq_spec (L : Lawful inst S sid) {P Q : S.E} {a b : high.frost.PublicKey} (ha : PkRep S sid P a)
    (hb : PkRep S sid Q b) :
    core.cmp.PartialEq.ne.trait_default high.frost.PublicKey.Insts.CoreCmpPartialEqPublicKey a b ⦃ r =>
      (r = true ↔ P ≠ Q) ⦄ := by
  have hle := L.elementLen_le
  obtain ⟨s, hs, hss⟩ := suite_eq_self sid
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
  unfold high.frost.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq high.frost.PublicKey.impl.suite
  rw [ha.1, hb.1, hs]
  simp only [bind_ok, hss, ↓reduceIte]
  unfold high.frost.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  apply WP.spec_bind (Pₘ := fun r : Bool => r = true ↔ P = Q)
  · step with as_ref_spec a.bytes _ (padded_holds ha.2.1 (by rw [L.serialize_len]; simpa using hle))
      as ⟨s2, hs2⟩
    step with as_ref_spec b.bytes _ (padded_holds hb.2.1 (by rw [L.serialize_len]; simpa using hle))
      as ⟨s3, hs3⟩
    apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s2 s3 (fun x y => by simp [liftFun2]))
    intro r hr
    rw [hr, Slice.eq_iff, hs2, hs3]
    exact ⟨serialize_inj L.toDecodeLawful ha.2.2 hb.2.2, fun h => by rw [h]⟩
  · intro r hr
    simp only [WP.spec_ok]
    cases r <;> simp_all

theorem slice_next_some {T : Type} (s : Slice T) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some (s.val[i]), ⟨s, i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rfl
  · rename_i hn
    exact absurd (by simpa [Slice.len_val, Slice.length] using h) hn

/-- `any` over a slice whose items all make the closure answer `false`. -/
theorem any_false {T F : Type} (ci : core.ops.function.FnMut F T Bool) (f : F) (P : T → Prop)
    (hf : ∀ x, P x → ci.call_mut f x = ok (false, f)) (s : Slice T) (hs : ∀ x ∈ s.val, P x) :
    ∀ n i, s.val.length - i = n →
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any ci ⟨s, i⟩ f ⦃ r => r.1 = false ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
    have : ¬i < s.val.length := by omega
    simp [core.slice.iter.IteratorSliceIter.next, this]
  | succ n ih =>
    intro i hi
    rw [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
    have hil : i < s.val.length := by omega
    have hn : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ ⦃ o it => o = some (s.val[i]) ∧ it = ⟨s, i + 1⟩ ⦄ := by
      rw [slice_next_some s i hil]; simp
    step with hn as ⟨o, it, ho, hit⟩
    subst ho hit
    simp only [hf _ (hs _ (List.getElem_mem hil)), bind_ok]
    exact ih (i + 1) (by omega)

/-! ## Verification and aggregation -/

/-- `SigningPackage::verify_share`: section 5.4's `verify_signature_share`
of participant `i`'s share `z`, whose public key share the VSS commitment
`Cs` of the package's group key gives. -/
theorem verify_share_spec (h : Runs) (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (i z : Nat) (share : high.frost.SignatureShare) (hs : SigShareRep S sid i z share)
    (Cs : List S.E) (v : high.frost.VssCommitment) (hv : VssRep S sid Cs v)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.SigningPackage.verify_share_with
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context p share v
      | .Ristretto255Sha512 => high.frost.SigningPackage.verify_share_with
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context p share v
      | .P256Sha256 => high.frost.SigningPackage.verify_share_with
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context p share v) =
      high.frost.SigningPackage.verify_share_with inst p share v) :
    high.frost.SigningPackage.verify_share p share v ⦃ r =>
      (Cs.headD 0 ≠ P → r = .Err (.KeyRejected .MismatchedPublicKey)) ∧
      (Cs.headD 0 = P →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (∀ c ∈ l, c.1 = i →
          (S.publicShare Cs i ≠ 0 ∧ c.2.1 + ((S.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              S.verifyShare i (S.publicShare Cs i) c.2.1 c.2.2 z P l msg → r = .Ok ()) ∧
          (¬ (S.publicShare Cs i ≠ 0 ∧ c.2.1 + ((S.bindingFactors P l msg).lookup i).getD 0 • c.2.2 ≠ 0 ∧
              S.verifyShare i (S.publicShare Cs i) c.2.1 c.2.2 z P l msg) → r = .Err .BadSignature))) ⦄ := by
  unfold high.frost.SigningPackage.verify_share
  step with new_public_spec h
  rw [hs.1, hp.1, suiteId_ne]
  simp only [ne_eq, not_true_eq_false, decide_false]
  rw [hv.1, suiteId_ne]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
    high.frost.VssCommitment.impl.public_key, bind_ok]
  step with pk_eq_spec L hv.2.2.2.2.2.2 hp.2.1 as ⟨b, hb⟩
  by_cases hP : Cs.headD 0 = P
  · have hb' : b = false := by cases b <;> simp_all
    subst hb'
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold high.frost.SigningPackage.impl.suite
    rw [hp.1, suite_id]
    simp only [bind_ok]
    have hw := verify_share_with_spec L P l msg p hp hsort i z share hs Cs v hv
    rw [← hdisp] at hw
    cases sid <;> exact WP.spec_mono hw (fun r hr => ⟨fun h => absurd hP h, fun _ =>
      ⟨hr.1, fun c hc hci => ⟨fun a b d => (hr.2 c hc hci).1 ⟨a, b, d⟩, (hr.2 c hc hci).2⟩⟩⟩)
  · have hb' : b = true := by cases b <;> simp_all
    subst hb'
    simp only [↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from,
      bind_ok, WP.spec_ok]
    exact ⟨fun _ => by first | trivial | rfl, fun h => absurd h hP⟩

/-- `SigningPackage::aggregate`: section 5.3's `aggregate` of the shares
`zs`, `(identifier, z)` pairs, if they name the package's signers. Each share
is taken as `SigShareRep`, which `sign_spec` gives a share it returns and
`share_new_spec` a peer's that `SignatureShare::new` decodes. -/
theorem aggregate_spec (h : Runs) (L : Lawful inst S sid) (P : S.E) (l : List (Nat × S.E × S.E))
    (msg : List U8) (p : high.frost.SigningPackage) (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (zs : List (Nat × Nat)) (shares : Slice high.frost.SignatureShare)
    (hsh : List.Forall₂ (fun iz s => SigShareRep S sid iz.1 iz.2 s) zs shares.val)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.SigningPackage.aggregate_with
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context p shares
      | .Ristretto255Sha512 => high.frost.SigningPackage.aggregate_with
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context p shares
      | .P256Sha256 => high.frost.SigningPackage.aggregate_with
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context p shares) =
      high.frost.SigningPackage.aggregate_with inst p shares) :
    high.frost.SigningPackage.aggregate p shares ⦃ r =>
      (zs.length ≠ l.length → r = .Err .WrongLength) ∧ (zs.length = l.length → AggPost S P l msg zs r) ⦄ := by
  have hlen := hsh.length_eq
  have hcl := hp.2.2.1.length_eq
  unfold high.frost.SigningPackage.aggregate
  step with new_public_spec h
  simp only [core.slice.Slice.iter, bind_ok]
  step with any_false
      high.frost.SigningPackage.aggregate.closure.Insts.CoreOpsFunctionFnMutTupleShared2SignatureShareBool p
      (fun s => s.suite = sid)
      (fun x hx => by
        simp [high.frost.SigningPackage.aggregate.closure.Insts.CoreOpsFunctionFnMutTupleShared2SignatureShareBool.call_mut,
          hx, hp.1, suiteId_ne])
      shares (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact (hsh.get (by omega) hk).1) _ 0 rfl as ⟨r, it, hr⟩
  subst hr
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hz : zs.length = l.length
  · have hne : (shares.len != p.commitments.len) = false := by
      simp [Slice.len, alloc.vec.Vec.len]
      apply UScalar.eq_of_val_eq
      simp; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    unfold high.frost.SigningPackage.impl.suite
    rw [hp.1, suite_id]
    simp only [bind_ok]
    have hw := aggregate_with_spec L P l msg p hp hsort zs shares hsh hz
    rw [← hdisp] at hw
    cases sid <;> exact WP.spec_mono hw (fun r hr => ⟨fun h => absurd hz h, fun _ => hr⟩)
  · have hne : (shares.len != p.commitments.len) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro he
      have := congrArg UScalar.val he
      simp [Slice.len, alloc.vec.Vec.len] at this
      omega
    simp [hne, hz]

theorem ne_of_eq {A : Type} (pe : core.cmp.PartialEq A A) (a b : A) (Q : Prop)
    (h : pe.eq a b ⦃ r => (r = true ↔ Q) ⦄) :
    core.cmp.PartialEq.ne.trait_default pe a b ⦃ r => (r = true ↔ ¬Q) ⦄ := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
  apply WP.spec_bind h
  intro r hr
  simp only [WP.spec_ok]
  cases r <;> simp_all

/-! ## Signing -/

/-- `SigningNonces::sign`: section 5.2's `sign` with participant `i`'s
share `sk` and the nonces `d` and `e` it committed to, if the package has at
least the threshold `t` of signers. The nonces and the share hold the same
`sk`; nonces drawn for another share, which `sign` refuses as
`MismatchedCommitments`, are outside this theorem. -/
theorem sign_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (L : Lawful inst S sid)
    (i sk : Nat) (P : S.E) (t d e : Nat) (n : high.frost.SigningNonces) (hn : NoncesRep S sid i sk P d e n)
    (share : high.frost.SigningShare) (hs : ShareRep S sid i sk P t share)
    (l : List (Nat × S.E × S.E)) (msg : List U8) (p : high.frost.SigningPackage)
    (hp : PackRep S sid P l msg p) (hsort : Sorted S l)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.SigningNonces.sign_with
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context n share p
      | .Ristretto255Sha512 => high.frost.SigningNonces.sign_with
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context n share p
      | .P256Sha256 => high.frost.SigningNonces.sign_with
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context n share p) =
      high.frost.SigningNonces.sign_with inst n share p) :
    high.frost.SigningNonces.sign n share p ⦃ r =>
      (l.length < t → r = .Err .WrongLength) ∧
      (t ≤ l.length →
        (i ∉ l.map (·.1) → r = .Err (.KeyRejected .UnknownIdentifier)) ∧
        (i ∈ l.map (·.1) → (i, d • S.generator, e • S.generator) ∉ l →
          r = .Err (.KeyRejected .MismatchedCommitments)) ∧
        ((i, d • S.generator, e • S.generator) ∈ l →
          ∃ z s, S.sign i sk P d e msg l = some z ∧ r = .Ok s ∧ SigShareRep S sid i z s)) ⦄ := by
  have hlen := hp.2.2.1.length_eq
  unfold high.frost.SigningNonces.sign
  step with new_secret_spec h
  simp only [high.frost.SigningNonces.impl.suite, high.frost.SigningShare.impl.suite,
    high.frost.SigningPackage.impl.suite, hn.1, hs.1, hp.1, suite_id, bind_ok, suite_ne, ne_eq,
    not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with pk_eq_spec L hs.2.2.2.2.1 hp.2.1 as ⟨b2, hb2⟩
  obtain rfl : b2 = false := by cases b2 <;> simp_all
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with commitments_identifier_spec L _ _ hn.2.2.2.2.2.2.2 as ⟨id, hid, _⟩
  step with ne_of_eq high.frost.Identifier.Insts.CoreCmpPartialEqIdentifier id share.identifier (i = i) (by
    apply WP.spec_mono (identifier_eq_spec i i id share.identifier hid hs.2.1 L.order_le)
    intro r hr; simp [hr]) as ⟨b3, hb3⟩
  obtain rfl : b3 = false := by cases b3 <;> simp_all
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with pk_eq_spec L hn.2.2.1 hs.2.2.2.2.1 as ⟨b4, hb4⟩
  obtain rfl : b4 = false := by cases b4 <;> simp_all
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  step with ct_equal_spec held _ _ as ⟨b5, hb5⟩
  rw [Array.val_to_slice, Array.val_to_slice, hn.2.1, hs.2.2.1] at hb5
  simp only [decide_true] at hb5
  subst hb5
  simp only [low.ct.into_public, bind_ok, ↓reduceIte]
  have hc : (core.convert.num.FromUsizeU16.from share.min_signers).val = t := by
    rw [core.convert.num.FromUsizeU16.from_val_eq, hs.2.2.2.2.2]
  have hv : (alloc.vec.Vec.len p.commitments).val = l.length := by simp [alloc.vec.Vec.len, hlen]
  by_cases hlt : l.length < t
  · have : alloc.vec.Vec.len p.commitments < core.convert.num.FromUsizeU16.from share.min_signers := by
      rw [UScalar.lt_equiv, hc, hv]; exact hlt
    simp [this, hlt]
  · have : ¬alloc.vec.Vec.len p.commitments < core.convert.num.FromUsizeU16.from share.min_signers := by
      rw [UScalar.lt_equiv, hc, hv]; exact hlt
    simp only [this, ↓reduceIte]
    have hw := sign_with_spec L i sk P t d e n hn share hs l msg p hp hsort
    rw [← hdisp] at hw
    cases sid <;> exact WP.spec_mono hw (fun r hr => ⟨fun h => absurd h hlt, fun _ => hr⟩)

/-! ## Signing packages -/

theorem littleEndian_map (l : List U8) : rind.frostSort.littleEndian (l.map (·.val)) = leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, rind.frostSort.littleEndian, List.foldr_cons] at ih ⊢
    rw [ih, leNat, leNat, List.map_cons, Nat.ofDigits_cons]

/-- Where `Identifier`'s order puts a suite's identifiers. -/
def suiteOffset : high.frost.SuiteId → Nat
  | .Ed25519Sha512 => 0
  | .Ristretto255Sha512 => 2 ^ 256
  | .P256Sha256 => 2 * 2 ^ 256

theorem identifierKey_eq (L : Lawful inst S sid) (hle : S.littleEndian = decide (sid ≠ .P256Sha256))
    {c : Nat × S.E × S.E} {x : high.frost.Commitments} (hx : ComRep S sid c x) :
    high.frost.Commitments.identifierKey x = suiteOffset sid + c.1 := by
  have ho := L.order_le
  have hlt : c.1 < 2 ^ 256 := by have := hx.2.2.2.1; omega
  have ht : x.bytes.bytes.val.take 32 = S.serializeScalar c.1 := by
    rw [hx.2.1.2, List.append_assoc, List.append_assoc, List.take_left' (serializeScalar_len S c.1)]
  unfold high.frost.Commitments.identifierKey
  rw [hx.1, ht]
  have hk : leNat (leBytesOf 32 c.1) = c.1 := by
    rw [leNat_leBytesOf']; exact Nat.mod_eq_of_lt (by simpa using hlt)
  cases sid <;> simp only [Suite.serializeScalar, hle, decide_true, decide_false, ne_eq, not_true_eq_false,
      reduceCtorEq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, suiteOffset] <;>
    simp only [List.map_reverse, List.reverse_reverse, littleEndian_map, hk, zero_add]

theorem forall₂_mergeSort {α β : Type _} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m)
    (r : α → α → Bool) (s : β → β → Bool) (hrs : ∀ a b x y, R a x → R b y → r a b = s x y) :
    List.Forall₂ R (l.mergeSort r) (m.mergeSort s) := by
  have hl := h.length_eq
  have hR : ∀ p ∈ l.zip m, R p.1 p.2 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip]
    exact h.get (by simp at hk; omega) (by simp at hk; omega)
  let rr : α × β → α × β → Bool := fun p q => r p.1 q.1
  have h1 : ((l.zip m).mergeSort rr).map Prod.fst = l.mergeSort r := by
    rw [List.map_mergeSort (s := r) (fun a _ b _ => rfl), List.map_fst_zip (by omega)]
  have h2 : ((l.zip m).mergeSort rr).map Prod.snd = m.mergeSort s := by
    rw [List.map_mergeSort (s := s) (fun a ha b hb => hrs _ _ _ _ (hR a ha) (hR b hb)),
      List.map_snd_zip (by omega)]
  rw [← h1, ← h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro p hp
  exact hR p ((List.mergeSort_perm _ _).subset hp)

theorem forall₂_mem_right {α β : Type _} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : ∀ y ∈ m, ∃ x, R x y := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, hr⟩
    · exact ih y hy

theorem sorted_mergeSort (l : List (Nat × S.E × S.E)) (hn : (l.map (·.1)).Nodup) :
    Sorted S (l.mergeSort fun a b => decide (a.1 ≤ b.1)) := by
  have hp := List.mergeSort_perm l fun a b => decide (a.1 ≤ b.1)
  have hle := List.pairwise_mergeSort (le := fun a b : Nat × S.E × S.E => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) l
  have hne : (List.map (·.1) (l.mergeSort fun a b => decide (a.1 ≤ b.1))).Nodup :=
    ((hp.map _).nodup_iff).2 hn
  rw [List.Nodup, List.pairwise_map] at hne
  unfold Sorted
  exact (hle.and hne).imp fun h => by simp at h; omega

/-- `SigningPackage::new`: the package of section 5.2's signers for the
group key `P`, sorting their commitments `l` by identifier, the order of
section 4.3's commitment list. -/
theorem new_spec (h : Runs) (L : Lawful inst S sid) (hle : S.littleEndian = decide (sid ≠ .P256Sha256))
    (P : S.E) (pk : high.frost.PublicKey) (hpk : PkRep S sid P pk)
    (l : List (Nat × S.E × S.E)) (cs : Slice high.frost.Commitments)
    (hcs : List.Forall₂ (ComRep S sid) l cs.val) (msg : Slice U8) (hm : msg.length ≤ 2 ^ 33)
    (hdisp : ∀ cv, (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.SigningPackage.new_with
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context pk cv msg
      | .Ristretto255Sha512 => high.frost.SigningPackage.new_with
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context pk cv msg
      | .P256Sha256 => high.frost.SigningPackage.new_with
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context pk cv msg) =
      high.frost.SigningPackage.new_with inst pk cv msg) :
    high.frost.SigningPackage.new pk cs msg ⦃ r =>
      (l.length = 0 ∨ 65535 < l.length → r = .Err .WrongLength) ∧
      (0 < l.length → l.length ≤ 65535 → ¬(l.map (·.1)).Nodup →
        r = .Err (.KeyRejected .DuplicateIdentifier)) ∧
      (0 < l.length → l.length ≤ 65535 → (l.map (·.1)).Nodup →
        Sorted S (l.mergeSort fun a b => decide (a.1 ≤ b.1)) ∧
        (S.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val = 0 →
          r = .Err (.KeyRejected high.frost.IDENTITY_ERROR)) ∧
        (S.groupCommitment P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val ≠ 0 →
          ∃ p, r = .Ok p ∧ PackRep S sid P (l.mergeSort fun a b => decide (a.1 ≤ b.1)) msg.val p)) ⦄ := by
  have hlen := hcs.length_eq
  have hel := L.elementLen_le
  have hep := L.elementLen_pos
  unfold high.frost.SigningPackage.new
  step with new_public_spec h
  simp only [core.slice.Slice.iter, bind_ok]
  step with any_false
      high.frost.SigningPackage.new.closure.Insts.CoreOpsFunctionFnMutTupleShared3CommitmentsBool pk
      (fun x => x.suite = sid)
      (fun x hx => by
        simp [high.frost.SigningPackage.new.closure.Insts.CoreOpsFunctionFnMutTupleShared3CommitmentsBool.call_mut,
          high.frost.Commitments.impl.suite, high.frost.PublicKey.impl.suite, hx, hpk.1, suite_id,
          suite_ne_default])
      cs (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact (hcs.get (by omega) hk).1) _ 0 rfl as ⟨r, it, hr⟩
  subst hr
  have hmax : core.convert.num.FromUsizeU16.from core.num.U16.MAX = 65535#usize :=
    UScalar.eq_of_val_eq (by rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, lift, hmax, bind_ok, core.ops.range.RangeInclusive.new,
    contains_usize, Slice.len_val, show (1#usize).val = 1 from rfl, show (65535#usize).val = 65535 from rfl]
  have hcl : cs.length = l.length := by simp [Slice.length, hlen]
  rw [hcl]
  by_cases hr : 1 ≤ l.length ∧ l.length ≤ 65535
  swap
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun _ => by first | trivial | rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hr,
      fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  simp only [hr]
  have hvalid : ∀ x ∈ cs.val, high.frost.Commitments.holdsIdentifier x = true := by
    intro x hx
    obtain ⟨c, hc⟩ := forall₂_mem_right hcs x hx
    have hl := hc.2.1.1
    simp only [List.length_append, serializeScalar_len, L.serialize_len] at hl
    simp [high.frost.Commitments.holdsIdentifier, hl]; omega
  have hkey : ∀ (a b : Nat × S.E × S.E) (x y : high.frost.Commitments), ComRep S sid a x → ComRep S sid b y →
      decide (a.1 ≤ b.1) = decide (high.frost.Commitments.identifierKey x ≤ high.frost.Commitments.identifierKey y) := by
    intro a b x y ha hb
    rw [identifierKey_eq L hle ha, identifierKey_eq L hle hb]
    simp
  have hnd : (cs.val.map high.frost.Commitments.identifierKey).Nodup ↔ (l.map (·.1)).Nodup := by
    have key : ∀ {l : List (Nat × S.E × S.E)} {m}, List.Forall₂ (ComRep S sid) l m →
        m.map high.frost.Commitments.identifierKey = (l.map (·.1)).map (suiteOffset sid + ·) := by
      intro l m hlm
      induction hlm with
      | nil => rfl
      | cons ha _ ih => simp [ih, identifierKey_eq L hle ha]
    rw [key hcs]
    exact List.nodup_map_iff (fun a b h => by simpa using h)
  unfold high.frost.sorted rind.frostSort.sorted
  have hall : cs.val.all high.frost.Commitments.holdsIdentifier = true := List.all_eq_true.2 hvalid
  simp only [hall, not_true_eq_false, and_false, ↓reduceIte]
  by_cases hn : (l.map (·.1)).Nodup
  swap
  · simp only [mt hnd.1 hn, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      hn]
    refine ⟨?_, hr.2⟩
    rintro rfl
    simp at hr
  simp only [hnd.2 hn, ↓reduceIte, bind_ok]
  have hms := forall₂_mergeSort hcs (fun a b => decide (a.1 ≤ b.1))
    (fun x y => decide (high.frost.Commitments.identifierKey x ≤ high.frost.Commitments.identifierKey y)) hkey
  have hml := hms.length_eq
  have hsl : (cs.val.mergeSort fun x y =>
      decide (high.frost.Commitments.identifierKey x ≤ high.frost.Commitments.identifierKey y)).length ≤ Usize.max := by
    rw [← hml, (List.mergeSort_perm _ _).length_eq]; scalar_tac
  simp only [hsl, ↓reduceDIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    high.frost.PublicKey.impl.suite, hpk.1, suite_id]
  have hw := new_with_spec L P pk hpk (l.mergeSort fun a b => decide (a.1 ≤ b.1)) (alloc.vec.Vec.from _ hsl)
    (by simpa using hms) (by rw [(List.mergeSort_perm _ _).length_eq]; omega) msg hm
  rw [← hdisp] at hw
  cases sid <;> exact WP.spec_mono hw (fun r hr' => ⟨fun h => by omega, fun _ _ h => absurd hn h,
    fun _ _ _ => ⟨sorted_mergeSort l hn, hr'⟩⟩)

/-! ## Keys, VSS commitments and signatures -/

theorem from_slice_self {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α) (hs : s.val = a.val) :
    Std.Array.from_slice a s = a :=
  Std.Array.ext _ _ ((Std.Array.from_slice_val _ _ (by rw [hs]; exact a.property)).trans hs)

/-- `PublicKey::new`: section 6's `DeserializeElement` of the bytes. -/
theorem public_key_new_spec (h : Runs) (L : DecodeLawful inst S sid) (bytes : Slice U8)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.decode_element
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context bytes
      | .Ristretto255Sha512 => high.frost.decode_element
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context bytes
      | .P256Sha256 => high.frost.decode_element
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context bytes) =
      high.frost.decode_element inst bytes) :
    high.frost.PublicKey.new { id := sid } bytes ⦃ r =>
      (∀ P, S.deserialize bytes.val = some P → ∃ pk, r = .Ok pk ∧ PkRep S sid P pk) ∧
      (S.deserialize bytes.val = none → ∃ e, r = .Err e) ⦄ := by
  unfold high.frost.PublicKey.new
  step with new_public_spec h
  cases sid <;> simp only at hdisp <;> simp only [hdisp] <;>
  · apply WP.spec_bind (decode_element_spec L bytes)
    intro r hr
    by_cases hl : bytes.length = L.elementLen.val
    · rw [if_pos hl] at hr
      cases hd : S.deserialize bytes.val with
      | none =>
        rw [hd] at hr
        subst hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      | some P =>
        rw [hd] at hr
        obtain ⟨b, rfl, hb, hP⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply (WP.spec_ok _).2
        exact ⟨fun Q hQ => ⟨_, rfl, rfl, by rw [Option.some.inj hQ.symm]; exact hb,
          by rw [Option.some.inj hQ.symm]; exact hP⟩, fun h => by simp at h⟩
    · rw [if_neg hl] at hr
      subst hr
      have hn : S.deserialize bytes.val = none := by
        cases hd : S.deserialize bytes.val with
        | none => rfl
        | some P =>
          have := congrArg List.length (L.deserialize_serialize _ _ hd).1
          rw [L.serialize_len] at this
          exact absurd (by simpa [Slice.length] using this.symm) hl
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, hn]

/-- `VssCommitment::new`: the VSS commitment the bytes encode, as Appendix
C.2's `vss_verify` takes it. -/
theorem vss_new_spec (h : Runs) (L : DecodeLawful inst S sid) (bytes : Slice U8)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.VssCommitment.load
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context bytes
      | .Ristretto255Sha512 => high.frost.VssCommitment.load
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context bytes
      | .P256Sha256 => high.frost.VssCommitment.load
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context bytes) =
      high.frost.VssCommitment.load inst bytes) :
    high.frost.VssCommitment.new { id := sid } bytes ⦃ r =>
      (VssOk S bytes.val → ∃ v Cs, r = .Ok v ∧ VssRep S sid Cs v ∧ v.bytes.val = bytes.val) ∧
      (¬ VssOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  unfold high.frost.VssCommitment.new
  step with new_public_spec h
  cases sid <;> simp only at hdisp <;> simp only [hdisp] <;> exact load_spec L bytes

/-- `SigningShare::from_scalar`: participant `i`'s signing share, if the
scalar passes Appendix C.2's `vss_verify` against the VSS commitment. -/
theorem from_scalar_spec (h : Runs) (L : VssLawful inst S sid) (Cs : List S.E) (v : high.frost.VssCommitment)
    (hv : VssRep S sid Cs v) (i : Nat) (id : high.frost.Identifier) (hid : IdRep S sid i id) (scalar : Slice U8)
    (hdisp : ∀ secret, (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.SigningShare.check
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context id secret v
      | .Ristretto255Sha512 => high.frost.SigningShare.check
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context id secret v
      | .P256Sha256 => high.frost.SigningShare.check
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context id secret v) =
      high.frost.SigningShare.check inst id secret v) :
    high.frost.SigningShare.from_scalar id scalar v ⦃ r =>
      (∀ sk, S.deserializeScalar scalar.val = some sk → sk ≠ 0 → S.vssVerify i sk Cs →
        ∃ share, r = .Ok share ∧ ShareRep S sid i sk (Cs.headD 0) Cs.length share) ∧
      ((¬ ∃ sk, S.deserializeScalar scalar.val = some sk ∧ sk ≠ 0 ∧ S.vssVerify i sk Cs) → ∃ e, r = .Err e) ⦄ := by
  unfold high.frost.SigningShare.from_scalar
  step with new_secret_spec h
  simp only [high.frost.Identifier.impl.suite, high.frost.VssCommitment.impl.suite, hid.1, hv.1, suite_id,
    bind_ok, suite_ne, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with try_from_shared_spec' 32#usize scalar as ⟨r2, hr2⟩
  by_cases hl : scalar.length = 32
  · rw [if_pos hl] at hr2
    obtain ⟨a, rfl, ha⟩ := hr2
    step as ⟨s2, back, hs2, hback⟩
    subst hback
    simp only [low.ct.secret_slice, bind_ok, from_slice_self a s2 hs2]
    have hd : S.deserializeScalar scalar.val = S.deserializeScalar a.val := by rw [ha]
    rw [hd]
    cases sid <;> simp only at hdisp <;> simp only [hdisp] <;>
    · step with check_spec L Cs v hv i id hid a as ⟨r, hr⟩
      by_cases hok : ∃ sk, S.deserializeScalar a.val = some sk ∧ sk ≠ 0 ∧ S.vssVerify i sk Cs
      · obtain ⟨sk, hsk, hsk0, hvv⟩ := hok
        have hr' := hr.2 ⟨sk, hsk, hsk0, hvv⟩
        subst hr'
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.frost.VssCommitment.impl.public_key,
          high.frost.VssCommitment.impl.min_signers]
        apply (WP.spec_ok _).2
        refine ⟨fun sk' hsk' _ _ => ?_, fun hn => absurd ⟨sk, hsk, hsk0, hvv⟩ hn⟩
        rw [hsk] at hsk'
        cases hsk'
        exact ⟨_, rfl, rfl, hid, (serialize_of_deserializeScalar hsk).1.symm, (serialize_of_deserializeScalar hsk).2,
          hv.2.2.2.2.2.2, hv.2.2.2.2.2.1⟩
      · cases r with
        | Ok u =>
          exact absurd (hr.1 (by cases u; rfl)) hok
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          exact fun sk hsk hsk0 hvv => hok ⟨sk, hsk, hsk0, hvv⟩
  · rw [if_neg hl] at hr2
    obtain ⟨e, rfl⟩ := hr2
    have hn : ∀ sk, S.deserializeScalar scalar.val ≠ some sk := by
      intro sk hsk
      unfold Suite.deserializeScalar at hsk
      split_ifs at hsk with hc
      exact hl (by simpa [Slice.length] using hc.1)
    simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨fun sk hsk => absurd hsk (hn sk), fun _ => ⟨_, rfl⟩⟩

/-! ## A peer's commitments and signature shares -/

/-- `Commitments::new`: participant `c.1`'s commitments `c`, if the bytes
encode them, in `ComRep`'s form, which `SigningPackage::new` takes. -/
theorem commitments_new_spec (h : Runs) (L : DecodeLawful inst S sid) (bytes : Slice U8)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.Commitments.check
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context bytes
      | .Ristretto255Sha512 => high.frost.Commitments.check
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context bytes
      | .P256Sha256 => high.frost.Commitments.check
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context bytes) =
      high.frost.Commitments.check inst bytes) :
    high.frost.Commitments.new { id := sid } bytes ⦃ r =>
      (∀ c, bytes.val = comBytes S c → 0 < c.1 → c.1 < S.order → c.2.1 ≠ 0 → c.2.2 ≠ 0 →
        ∃ x, r = .Ok x ∧ ComRep S sid c x) ∧
      (¬ ComOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  have hle := L.elementLen_le
  unfold high.frost.Commitments.new
  step with new_public_spec h
  cases sid <;> simp only at hdisp <;> simp only [hdisp] <;>
  · step with commitments_check_spec L bytes as ⟨r, hr1, hr2⟩
    by_cases hok : ComOk S bytes.val
    · rw [hr1 hok]
      have ⟨c0, hc0, _⟩ := hok
      have hbl : bytes.length = 32 + 2 * L.elementLen.val := by
        rw [Slice.length, hc0]; exact (comBytes_parts L c0).1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.frost.Bytes.zeroed]
      step with as_mut_spec { bytes := Std.Array.repeat 98#usize 0#u8, len := bytes.len }
        (by simp [hbl]; omega) as ⟨s, back, hs, hback⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s bytes
        (by simp only [Slice.length] at hs ⊢; rw [hs, Slice.len_val, Slice.length]) as ⟨s1, hs1⟩
      obtain ⟨hb1, hb2⟩ := hback s1 (by rw [Slice.length, hs1, ← Slice.length, Slice.len_val])
      refine ⟨fun c hc h0 h1 h2 h3 => ⟨_, rfl, rfl, ⟨?_, ?_⟩, h0, h1, h2, h3⟩, fun hn => absurd hok hn⟩
      · rw [hb1, Slice.len_val, Slice.length, hc]; rfl
      · rw [hb2, hs1, repeat_drop, Slice.len_val, Slice.length, hc]; rfl
    · obtain ⟨e, rfl⟩ := hr2 hok
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      exact fun a P Q hc h0 h1 h2 => by_contra fun h3 => hok ⟨(a, P, Q), hc, h0, h1, h2, h3⟩

/-- Bytes that encode a signature share: a nonzero identifier and a scalar
below the order. -/
def SigShareOk (S : Suite) (b : List U8) : Prop :=
  ∃ i z, b = S.serializeScalar i ++ S.serializeScalar z ∧ 0 < i ∧ i < S.order ∧ z < S.order

/-- Whether the suite's group decodes the scalar, which each suite's proof
discharges with `scalar_from_bytes_isSome`. -/
def ScalarDecodes (S : Suite) {Sc : Type} (f : Std.Array U8 32#usize → Result (Option Sc)) : Prop :=
  ∀ z, f z ⦃ o => o.isSome = (S.deserializeScalar z.val).isSome ⦄

theorem scalar_from_bytes_isSome (L : DecodeLawful inst S sid) : ScalarDecodes S inst.scalar_from_bytes := by
  intro z
  apply WP.spec_mono (L.scalar_from_bytes z)
  intro o ho
  split at ho
  · rename_i hd; obtain ⟨s, rfl, -⟩ := ho; simp [hd]
  · rename_i hd; subst ho; simp [hd]

/-- `SignatureShare::new`: participant `i`'s share `z`, if the bytes encode
it, in `SigShareRep`'s form, which `verify_share_spec` and `aggregate_spec`
take. -/
theorem share_new_spec (h : Runs) (L : DecodeLawful inst S sid) (bytes : Slice U8)
    (hdisp : match (generalizing := false) sid with
      | .Ed25519Sha512 => ScalarDecodes S
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context.scalar_from_bytes
      | .Ristretto255Sha512 => ScalarDecodes S
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context.scalar_from_bytes
      | .P256Sha256 => ScalarDecodes S
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context.scalar_from_bytes) :
    high.frost.SignatureShare.new { id := sid } bytes ⦃ r =>
      (∀ i z, bytes.val = S.serializeScalar i ++ S.serializeScalar z → 0 < i → i < S.order → z < S.order →
        ∃ s, r = .Ok s ∧ SigShareRep S sid i z s) ∧
      (¬ SigShareOk S bytes.val → ∃ e, r = .Err e) ⦄ := by
  have ho := L.order_le
  have hlen : ∀ i z, (S.serializeScalar i ++ S.serializeScalar z).length = 64 := fun i z => by
    simp [serializeScalar_len]
  have htake : ∀ i z, (S.serializeScalar i ++ S.serializeScalar z).take 32 = S.serializeScalar i := fun i z => by
    rw [← serializeScalar_len S i, List.take_left]
  have hdrop : ∀ i z, (S.serializeScalar i ++ S.serializeScalar z).drop 32 = S.serializeScalar z := fun i z => by
    rw [← serializeScalar_len S i, List.drop_left]
  unfold high.frost.SignatureShare.new
  step with new_public_spec h
  rw [scalar_len_eq]
  step as ⟨i1, hi1⟩
  by_cases hl : bytes.length = 64
  · have hne : (Slice.len bytes != i1) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [Slice.len_val, hl, hi1])
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    step with core.slice.Slice.split_at.spec bytes 32#usize (by simp only [Slice.length] at hl ⊢; simp; omega)
      as ⟨idb, zb, hidl, hzl, hidv, hzv⟩
    step as ⟨s, back, hs, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s idb (by simp_all [Slice.length]) as ⟨s1, hs1⟩
    step as ⟨s2, back1, hs2, hback1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s2 zb (by simp_all [Slice.length]) as ⟨s3, hs3⟩
    step as ⟨s4, hs4⟩
    have hid4 : s4.val = bytes.val.take 32 := by simp_all
    step with L.identifier_new s4 as ⟨r, hr1, hr2⟩
    rw [hid4] at hr1 hr2
    by_cases hid : ∃ i, S.deserializeScalar (bytes.val.take 32) = some i ∧ i ≠ 0
    · obtain ⟨i, hdi, hi0⟩ := hid
      obtain ⟨id, rfl, -⟩ := hr1 i hdi hi0
      have hz2 : (back1 s3).val = bytes.val.drop 32 := by simp_all
      have hid1 : (back s1).val = bytes.val.take 32 := by simp_all
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases sid <;> simp only at hdisp <;>
      · step with hdisp (back1 s3) as ⟨o, hoz⟩
        rw [hz2] at hoz
        cases o with
        | none =>
          simp [error.Error.Insts.CoreConvertFromKeyFormatError.from,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          intro i' z' hb _ _
          by_contra hz'
          rw [hb, hdrop, deserialize_serializeScalar S _ (by omega) ho] at hoz
          simp at hoz
        | some _ =>
          simp only [bind_ok, WP.spec_ok]
          refine ⟨fun i' z' hb h0 h1 h2 => ⟨_, rfl, rfl, ?_, h0, h1, h2⟩, fun hn => absurd ?_ hn⟩
          · simp [hid1, hz2, hb, htake, hdrop]
          · obtain ⟨z, hdz⟩ := Option.isSome_iff_exists.1 hoz.symm
            refine ⟨i, z, ?_, Nat.pos_of_ne_zero hi0, (serialize_of_deserializeScalar hdi).2,
              (serialize_of_deserializeScalar hdz).2⟩
            rw [(serialize_of_deserializeScalar hdi).1, (serialize_of_deserializeScalar hdz).1, List.take_append_drop]
    · simp only [not_exists, not_and, not_not] at hid
      obtain ⟨e, rfl⟩ := hr2 hid
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      intro i z hb h0 h1
      have := hid i (by rw [hb, htake]; exact deserialize_serializeScalar S _ h1 ho)
      omega
  · have hne : (Slice.len bytes != i1) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hl; rw [← Slice.len_val, he, hi1]
    simp only [hne, ↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
    refine ⟨fun i z hb => absurd (by rw [Slice.length, hb, hlen]) hl, fun _ => ⟨_, rfl⟩⟩

/-- `PublicKey::verify` on a prime-order suite: Appendix B's
`prime_order_verify` of the signature's encoding. -/
theorem verify_spec (h : Runs) (L : Lawful inst S sid) (hne : sid ≠ .Ed25519Sha512) (P : S.E)
    (pk : high.frost.PublicKey) (hpk : PkRep S sid P pk) (msg sig : Slice U8) (hm : msg.length ≤ 2 ^ 33)
    (hdisp : (match (generalizing := false) sid with
      | .Ed25519Sha512 => high.frost.PublicKey.verify_prime_order
          high.frost.Ed25519.Insts.RindHighFrostGroupScalarPointSha512Context pk msg sig
      | .Ristretto255Sha512 => high.frost.PublicKey.verify_prime_order
          high.frost.Ristretto255.Insts.RindHighFrostGroupScalarElementSha512Context pk msg sig
      | .P256Sha256 => high.frost.PublicKey.verify_prime_order
          high.frost.P256.Insts.RindHighFrostGroupScalarPointSha256Context pk msg sig) =
      high.frost.PublicKey.verify_prime_order inst pk msg sig) :
    high.frost.PublicKey.verify pk msg sig ⦃ r =>
      (SigOk S msg.val sig.val P → r = .Ok ()) ∧ (¬ SigOk S msg.val sig.val P → r = .Err .BadSignature) ⦄ := by
  unfold high.frost.PublicKey.verify
  step with new_public_spec h
  simp only [high.frost.PublicKey.impl.suite, hpk.1, suite_id, bind_ok]
  cases sid
  · exact absurd rfl hne
  all_goals simp only at hdisp; simp only [hdisp]; exact verify_prime_order_spec L P pk hpk.2.1 hpk.2.2 msg sig hm

end rind.x86_64.Frost
