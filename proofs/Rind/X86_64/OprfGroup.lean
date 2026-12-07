module
public import Rind.X86_64.Funs
public import Rind.Oprf
public import Rind.Core
public import Rind.Bytes
public import Rind.SumPasses
public import Rind.AesKw
public import Rind.Iter
import all Aeneas.Std.Core.Cmp -- Unfold PartialEq.ne.default in finalize_batch_spec and its helper.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.oprf

/-!
# RFC 9497 over any group rind's OPRF runs

`Lawful inst S` is what the OPRF and VOPRF need of the `high::oprf::Group`
implementation `inst`: its constants, and each operation's contract against
the suite `S`, with `Rep` relating `S`'s elements to the implementation's and
`ScRep` its scalars. The theorems here prove the generic protocol code against
`Rind.Oprf` from those contracts alone, so each suite's proof is its
instance's.
-/

namespace rind.x86_64.Oprf

/-- The byte of a mode in `contextString`. -/
def modeByte : high.oprf.Mode → U8
  | .Oprf => 0#u8
  | .Voprf => 1#u8

/-- What the OPRF and VOPRF need of the group implementation `inst` against
the suite `S`. -/
structure Lawful {G H Sc E : Type} (inst : high.oprf.Group G H Sc E) (S : Suite) where
  /-- An implementation element represents a suite element. -/
  Rep : S.E → E → Prop
  /-- An implementation scalar represents a number below the order. -/
  ScRep : Nat → Sc → Prop
  nameBytes : Slice U8
  name_ok : inst.NAME = ok nameBytes
  name_val : nameBytes.val = S.identifier
  name_len : nameBytes.length ≤ 19
  elementLen : Usize
  elementLen_ok : inst.ELEMENT_LEN = ok elementLen
  elementLen_le : elementLen.val ≤ 67
  elementLen_pos : 0 < elementLen.val
  zerosAreIdentity : Bool
  zeros_ok : inst.ZEROS_ARE_IDENTITY = ok zerosAreIdentity
  scalarLen : Usize
  scalarLen_ok : inst.SCALAR_LEN = ok scalarLen
  scalarLen_le : scalarLen.val ≤ 66
  serialize_len : ∀ P, (S.serialize P).length = elementLen.val
  serializeScalar_len : ∀ n, (S.serializeScalar n).length = scalarLen.val
  deserialize_serialize : ∀ b P, S.deserialize b = some P → S.serialize P = b ∧ ¬S.isIdentity P
  deserializeScalar_serialize : ∀ b n, S.deserializeScalar b = some n → S.serializeScalar n = b
  serializeScalar_inj : ∀ a b, a < S.order → b < S.order → S.serializeScalar a = S.serializeScalar b → a = b
  outputLen : Usize
  output_ok : inst.midhash_to_curveXmdInst.OUTPUT = ok outputLen
  output_le : outputLen.val ≤ 64
  hash_len : ∀ m, (S.hash m).length = outputLen.val
  /-- A hash context has absorbed the bytes. -/
  Absorbed : List U8 → H → Prop
  new : inst.midhash_to_curveXmdInst.new ⦃ c => Absorbed [] c ⦄
  update : ∀ m c (b : Slice U8), Absorbed m c → m.length + b.length ≤ 2 ^ 32 →
    inst.midhash_to_curveXmdInst.update c b ⦃ c' => Absorbed (m ++ b.val) c' ⦄
  finish_into : ∀ m c (buf : Std.Array U8 64#usize), Absorbed m c → m.length ≤ 2 ^ 32 →
    inst.midhash_to_curveXmdInst.finish_into c buf ⦃ out => out.val.take outputLen.val = S.hash m ⦄
  clone : ∀ c, inst.corecloneCloneInst.clone c = ok c
  hash_to_group : ∀ msg dst : Slice U8, msg.length ≤ 65535 → 0 < dst.length → dst.length ≤ 48 →
    inst.hash_to_group msg dst ⦃ r =>
      (S.isIdentity (S.hashToGroup msg.val dst.val) → r = .Err (.KeyRejected .SmallOrder)) ∧
      (¬S.isIdentity (S.hashToGroup msg.val dst.val) →
        ∃ e, r = .Ok e ∧ Rep (S.hashToGroup msg.val dst.val) e) ⦄
  hash_to_scalar : ∀ (msg : Slice (Slice U8)) (dst : Slice U8),
    (msg.val.map (·.val)).flatten.length ≤ 2 ^ 20 → 0 < dst.length → dst.length ≤ 48 →
    inst.hash_to_scalar msg dst ⦃ r =>
      ∃ s, r = .Ok s ∧ ScRep (S.hashToScalar (msg.val.map (·.val)).flatten dst.val) s ⦄
  scRep_lt : ∀ n s, ScRep n s → n < S.order
  /-- The group has prime order: a multiple of a hashed element or of the
  generator is the identity only for a multiple of the order. -/
  hashToGroup_nsmul : ∀ n msg dst, ¬S.isIdentity (S.hashToGroup msg dst) → n % S.order ≠ 0 →
    ¬S.isIdentity (n • S.hashToGroup msg dst)
  generator_nsmul : ∀ n, n % S.order ≠ 0 → ¬S.isIdentity (n • S.generator)
  is_zero : ∀ n s, ScRep n s → inst.is_zero s ⦃ b => b = decide (n = 0) ⦄
  invert : ∀ n s, ScRep n s → n ≠ 0 → inst.invert s ⦃ t => ScRep (S.inverse n) t ⦄
  neg : ∀ n s, ScRep n s → inst.neg s ⦃ t => ScRep ((S.order - n) % S.order) t ⦄
  mul_add : ∀ a b c sa sb sc, ScRep a sa → ScRep b sb → ScRep c sc →
    inst.mul_add sa sb sc ⦃ t => ScRep ((a * b + c) % S.order) t ⦄
  scalar_from_bytes : ∀ b : Slice U8, inst.scalar_from_bytes b ⦃ o =>
    match S.deserializeScalar b.val with
    | some n => ∃ s, o = some s ∧ ScRep n s
    | none => o = none ⦄
  scalar_to_bytes : ∀ n s (out : Slice U8), ScRep n s → out.length = scalarLen.val →
    inst.scalar_to_bytes s out ⦃ o => o.val = S.serializeScalar n ⦄
  element_from_bytes : ∀ b : Slice U8, b.length = elementLen.val → inst.element_from_bytes b ⦃ o =>
    match S.deserialize b.val with
    | some P => ∃ e, o = some e ∧ Rep P e
    | none => o = none ⦄
  element_to_bytes : ∀ P e (out : Slice U8), Rep P e → out.length = elementLen.val →
    inst.element_to_bytes e out ⦃ o => o.val = S.serialize P ⦄
  public_representative : ∀ P e (enc : Slice U8), Rep P e → enc.val = S.serialize P →
    ¬S.isIdentity P → inst.public_representative e enc ⦃ r => ∃ e', r = .Ok e' ∧ Rep P e' ⦄
  mul : ∀ P e n s, Rep P e → ¬S.isIdentity P → ScRep n s → inst.mul e s ⦃ e' => Rep (n • P) e' ⦄
  mul_base : ∀ n s, ScRep n s → inst.mul_base s ⦃ e => Rep (n • S.generator) e ⦄
  public_mul_base_add : ∀ g P e p sg sp, Rep P e → ¬S.isIdentity P → ScRep g sg → ScRep p sp →
    inst.public_mul_base_add sg e sp ⦃ o =>
      (S.isIdentity (g • S.generator + p • P) → o = none) ∧
      (¬S.isIdentity (g • S.generator + p • P) → ∃ e', o = some e' ∧ Rep (g • S.generator + p • P) e') ⦄
  public_mul_sum : ∀ {T I : Type} (ii : core.iter.traits.collect.IntoIterator T (E × Sc) I) (t : T) (it : I),
    ii.into_iter t = ok it → ∀ xs, rind.publicSum.Yields ii.iteratorInst.next it xs →
    ∀ terms : List (S.E × Nat),
      List.Forall₂ (fun (pn : S.E × Nat) (es : E × Sc) => Rep pn.1 es.1 ∧ ScRep pn.2 es.2) terms xs →
      (∀ pn ∈ terms, ¬S.isIdentity pn.1) →
      inst.public_mul_sum ii t ⦃ o =>
        (S.isIdentity (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) → o = none) ∧
        (¬S.isIdentity (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) →
          ∃ e, o = some e ∧ Rep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄

/-! ## Random draws -/

/-- What a call that draws its scalar from a random source returns, where
`post b` is what it returns once it holds the scalar `b`: `RngFailed`, or
`post b` for some `b` that `valid` accepts. Which scalar the source's draws
give, the functional spec leaves out. -/
def Sampled {α : Type} (valid : Nat → Prop) (post : Nat → core.result.Result α error.Error → Prop)
    (res : core.result.Result α error.Error) : Prop :=
  res = .Err .RngFailed ∨ ∃ b, valid b ∧ post b res

/-- What a sampler returns from a random source in state `rng` with `n` draws
left, where `draw rng` is the source's fill of the sampler's zeroed buffer:
the fill's error if one fails first, `RngFailed` if no draw's bytes, read as
`pick`, are `valid`, and otherwise `post` of the first draw's that are. -/
def FirstDraw {T α : Type} (draw : T → core.result.Result Unit error.Error × T × Slice U8)
    (pick : Slice U8 → Nat) (valid : Nat → Prop) [DecidablePred valid]
    (post : Nat → core.result.Result α error.Error → Prop) :
    Nat → T → core.result.Result α error.Error → Prop
  | 0, _, res => res = .Err .RngFailed
  | n + 1, rng, res =>
    match draw rng with
    | (.Err e, _, _) => res = .Err e
    | (.Ok _, rng1, out) =>
      if valid (pick out) then post (pick out) res else FirstDraw draw pick valid post n rng1 res

/-- A sampler's first valid draw is a sample, from a source that fails only
with `RngFailed`. -/
theorem FirstDraw.sampled {T α : Type} {draw : T → core.result.Result Unit error.Error × T × Slice U8}
    {pick : Slice U8 → Nat} {valid : Nat → Prop} [DecidablePred valid]
    {post : Nat → core.result.Result α error.Error → Prop}
    (hd : ∀ rng e, (draw rng).1 = .Err e → e = .RngFailed) :
    ∀ n rng res, FirstDraw draw pick valid post n rng res → Sampled valid post res
  | 0, _, _, h => Or.inl h
  | n + 1, rng, res, h => by
    unfold FirstDraw at h
    rcases hdr : draw rng with ⟨r, rng1, out⟩
    rw [hdr] at h
    rcases r with _ | e
    · dsimp only at h
      split_ifs at h with hv
      · exact Or.inr ⟨_, hv, h⟩
      · exact FirstDraw.sampled hd n rng1 res h
    · dsimp only at h
      subst h
      rw [hd rng e (by rw [hdr])]
      exact Or.inl rfl

/-- A call that continues from a sampled scalar `s` returns what `post` says of
the scalar `s` represents. -/
theorem Sampled.ok_spec {α β : Type} {valid : Nat → Prop} {Rep : Nat → β → Prop} {s : β}
    {post : Nat → core.result.Result α error.Error → Prop} {m : Std.Result (core.result.Result α error.Error)}
    (h : Sampled valid (fun b res => ∃ s', res = .Ok s' ∧ Rep b s') (.Ok s))
    (hm : ∀ b, valid b → Rep b s → m ⦃ res => post b res ⦄) :
    m ⦃ res => Sampled valid post res ⦄ := by
  rcases h with h | ⟨b, hb, s', hs', hrep⟩
  · cases h
  · cases hs'
    exact WP.spec_mono (hm b hb hrep) fun res hp => Or.inr ⟨b, hb, hp⟩

/-- A failed sample is `RngFailed`. -/
theorem Sampled.err_eq {β : Type} {valid : Nat → Prop} {Rep : Nat → β → Prop} {e : error.Error}
    (h : Sampled valid (fun b res => ∃ s', res = .Ok s' ∧ Rep b s') (.Err e)) :
    e = .RngFailed := by
  rcases h with h | ⟨b, -, s', hs', -⟩
  · cases h; rfl
  · cases hs'

/-- `SystemRandom`'s fill of `s`, when the system source, `getrandom::fill`,
returns: the same draw from every state, failing only with `RngFailed`. -/
theorem system_random_draw (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) (s : Slice U8) :
    ∃ d, (∀ rng, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill rng s = ok d) ∧
      ∀ e, d.1 = .Err e → e = .RngFailed := by
  obtain ⟨⟨r, out⟩, hf⟩ := hfill s
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rcases r with _ | e
  · exact ⟨(.Ok (), (), out), fun _ => by simp [hf, core.result.Result.map_err], by simp⟩
  · exact ⟨(.Err .RngFailed, (), out), fun _ => by
      simp [hf, core.result.Result.map_err,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once],
      by simp⟩

/-- An array refilled from a slice holding its own bytes is itself. -/
theorem from_slice_self {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α) (h : s.val = a.val) :
    a.from_slice s = a := by
  apply Std.Array.ext
  rw [Std.Array.from_slice_val a s (by rw [h]; exact a.property)]
  exact h

/-! ## Byte buffers -/

/-- An OPRF byte buffer holds `l`: its first `len` bytes. -/
def Holds {N : Usize} (b : high.oprf.Bytes N) (l : List U8) : Prop :=
  b.len.val ≤ N.val ∧ b.bytes.val.take b.len.val = l ∧ l.length = b.len.val

theorem zeroed_holds (N : Usize) :
    high.oprf.Bytes.zeroed N 0#usize ⦃ b => Holds b [] ⦄ := by
  simp [high.oprf.Bytes.zeroed, Holds]

theorem zeroed_spec (N len : Usize) :
    high.oprf.Bytes.zeroed N len ⦃ b => b.len = len ⦄ := by
  simp [high.oprf.Bytes.zeroed]

theorem as_mut_spec {N : Usize} (b : high.oprf.Bytes N) (hb : b.len.val ≤ N.val) :
    high.oprf.Bytes.as_mut b ⦃ s back => s.length = b.len.val ∧
      ∀ s' : Slice U8, s'.length = b.len.val → Holds (back s') s'.val ⦄ := by
  have hN := b.bytes.property
  unfold high.oprf.Bytes.as_mut
  step as ⟨s, back, hs, hsl, hback⟩
  refine ⟨hsl, fun s' hs' => ⟨hb, ?_, by simpa [Slice.length] using hs'⟩⟩
  have h := take_setSlice! b.bytes.val s'.val 0 (by simp [Slice.length] at hs'; omega)
  simp only [Slice.length] at hs'
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hs'] at h
  simp only [hback, h]

theorem push_spec {N : Usize} (b : high.oprf.Bytes N) (l : List U8) (hb : Holds b l) (part : Slice U8)
    (hn : l.length + part.length ≤ N.val) :
    high.oprf.Bytes.push b part ⦃ b' => Holds b' (l ++ part.val) ⦄ := by
  obtain ⟨hle, htake, hlen⟩ := hb
  have hN := b.bytes.property
  simp only [Slice.length] at hn
  unfold high.oprf.Bytes.push
  step as ⟨e, he⟩
  step as ⟨s, back, hs, hsl, hback⟩
  have hel : e.val = b.len.val + part.val.length := by simpa [Slice.len] using he
  have hsp : s.length = part.length := by simp only [Slice.length] at hsl ⊢; omega
  step with core.slice.Slice.copy_from_slice.step_spec _ s part hsp as ⟨s1, hs1⟩
  subst hs1
  refine ⟨by simp only; omega, ?_, by simp only [List.length_append]; omega⟩
  simp only
  rw [hback, hel, ← hlen, take_setSlice! _ _ _ (by omega), hlen, htake]

/-- `[u8] == [u8]`. -/
theorem bytes_eq_spec (s t : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t ⦃ b => b ↔ s.val = t.val ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s t (fun x y => by simp [liftFun2]))
  intro b hb
  rw [hb, Slice.eq_iff]

theorem as_ref_spec {N : Usize} (b : high.oprf.Bytes N) (l : List U8) (hb : Holds b l) :
    high.oprf.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ s => s.val = l ⦄ := by
  obtain ⟨hle, htake, hlen⟩ := hb
  unfold high.oprf.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨s, hs⟩
  rw [hs, ← htake]
  simp [List.slice, Array.val_to_slice]

/-- A count below `2^16` as two big-endian bytes. -/
theorem be16 (x : Usize) (hx : x.val < 65536) :
    (core.num.U16.to_be_bytes (UScalar.cast .U16 x)).val = i2osp2 x.val := by
  have hb := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 x)
  simp only [lift, WP.spec_ok] at hb
  rw [hb, rind.vale.toBEBytes_eq 2 rfl]
  have hv : (UScalar.cast UScalarTy.U16 x).bv.toNat = x.val := by
    rw [UScalar.bv_toNat, UScalar.cast_val_eq]; simp only [UScalarTy.U16_numBits_eq]
    apply Nat.mod_eq_of_lt; omega
  simp only [hv]
  generalize x.val = v at hx ⊢
  simp [i2osp2, byte, List.range_succ]

/-- `I2OSP(len(x), 2)`. -/
theorem len_prefix_spec (x : Slice U8) (hx : x.length ≤ 65535) :
    high.oprf.len_prefix x ⦃ a => a.val = i2osp2 x.length ⦄ := by
  unfold high.oprf.len_prefix
  have hm : core.convert.num.FromUsizeU16.from core.num.U16.MAX = 65535#usize :=
    UScalar.eq_of_val_eq (by rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl)
  have hle : x.len ≤ 65535#usize := by scalar_tac
  have hb := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 x.len)
  simp only [lift, WP.spec_ok] at hb
  simp only [lift, hm, massert, hle, ↓reduceIte, bind_ok, WP.spec_ok, hb]
  rw [rind.vale.toBEBytes_eq 2 rfl]
  have hv : (UScalar.cast UScalarTy.U16 x.len).bv.toNat = x.length := by
    rw [UScalar.bv_toNat, UScalar.cast_val_eq]; simp only [UScalarTy.U16_numBits_eq, Slice.len_val]
    apply Nat.mod_eq_of_lt; omega
  have hmod : x.val.length % 65536 = x.val.length := Nat.mod_eq_of_lt (by simp [Slice.length] at hx; omega)
  simp [hv, hmod, i2osp2, byte, List.range_succ]

theorem check_len_spec (input : Slice U8) :
    high.oprf.check_len input ⦃ r => r = if input.length ≤ 65534 then .Ok () else .Err .WrongLength ⦄ := by
  unfold high.oprf.check_len high.oprf.MAX_INPUT
  have hc : UScalar.cast UScalarTy.Usize core.num.U16.MAX = 65535#usize :=
    UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_eq]
      rcases System.Platform.numBits_eq with h | h <;> simp [h, U16.rMax])
  simp only [lift, hc, bind_ok]
  step as ⟨i1, hi1⟩
  have hl : input.len ≤ i1 ↔ input.length ≤ 65534 := by scalar_tac
  by_cases h : input.length ≤ 65534
  · simp [hl.mpr h, h]
  · simp [mt hl.mp h, h]

theorem check_len_eq (input : Slice U8) :
    high.oprf.check_len input =
      ok (if input.length ≤ 65534 then .Ok () else .Err .WrongLength) := by
  have h := check_len_spec input
  revert h
  cases high.oprf.check_len input <;> simp

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

theorem mode_byte (mode : high.oprf.Mode) :
    lift (IScalar.hcast .U8 (read_discriminant mode)) = ok (modeByte mode) := by
  cases mode <;> simp only [lift, modeByte, read_discriminant, high.oprf.Mode.read_discriminant, ok.injEq] <;>
    exact UScalar.eq_of_val_eq (by simp)

/-- `prefix || contextString`. -/
theorem dst_new_spec (L : Lawful inst S) (pre : Slice U8) (hp : pre.length ≤ 13) (mode : high.oprf.Mode) :
    high.oprf.Dst.new inst pre mode ⦃ d => Holds d (pre.val ++ S.contextString (modeByte mode)) ⦄ := by
  have hn := L.name_len
  unfold high.oprf.Dst.new
  step with zeroed_holds 48#usize as ⟨d0, h0⟩
  step with push_spec d0 [] h0 pre (by simp [Slice.length] at hp ⊢; omega) as ⟨d1, h1⟩
  step as ⟨s, hs⟩
  step with push_spec d1 _ h1 s (by simp [Slice.length, hs] at hp ⊢; omega) as ⟨d2, h2⟩
  simp only [mode_byte, bind_ok]
  step as ⟨s1, hs1⟩
  step with push_spec d2 _ h2 s1 (by simp [Slice.length, hs, hs1] at hp ⊢; omega) as ⟨d3, h3⟩
  step as ⟨s2, hs2⟩
  step with push_spec d3 _ h3 s2 (by simp [Slice.length, hs, hs1, hs2] at hp ⊢; omega) as ⟨d4, h4⟩
  simp only [L.name_ok, bind_ok]
  step with push_spec d4 _ h4 L.nameBytes (by simp [Slice.length, hs, hs1, hs2] at hp hn ⊢; omega)
    as ⟨d5, h5⟩
  convert h5 using 1
  simp [Suite.contextString, hs, hs1, hs2, L.name_val]

end

theorem byte_val (u : U8) : byte u.val = u :=
  UScalar.eq_of_val_eq (by simp [byte])

/-- What `DeriveKeyPair`'s first `k` counters find. -/
def found (S : Suite) (dst seed info : List U8) (k : Nat) : Option Nat :=
  (List.range k).findSome? fun counter =>
    let skS := S.hashToScalar (seed ++ framed info ++ [byte counter]) dst
    if skS = 0 then none else some skS

theorem deriveKeyPair_found (S : Suite) (mode : U8) (seed info : List U8) :
    S.deriveKeyPair mode seed info = found S (S.deriveKeyPairDst mode) seed info 256 := rfl

/-- The derivation loop's state holds what its counters so far found. -/
def DerivedRel {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite} (L : Lawful inst S) :
    Option Nat → core.result.Result (Option Sc) error.Error → Prop
  | some n, d => ∃ s, d = .Ok (some s) ∧ L.ScRep n s
  | none, d => d = .Ok none

theorem found_succ (S : Suite) (dst seed info : List U8) (k : Nat) :
    found S dst seed info (k + 1) =
      (found S dst seed info k).or
        (let skS := S.hashToScalar (seed ++ framed info ++ [byte k]) dst
         if skS = 0 then none else some skS) := by
  unfold found
  rw [List.range_succ, List.findSome?_append]
  cases (List.range k).findSome? _ <;> simp

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

theorem derive_loop_spec (L : Lawful inst S) (seed info : Slice U8) (dst : high.oprf.Dst) (dl : List U8)
    (hd : Holds dst dl) (hdl0 : 0 < dl.length) (hdl : dl.length ≤ 48) (hinfo : info.length ≤ 65534)
    (hseed : seed.length ≤ 2 ^ 19) (it : core.ops.range.RangeInclusive U8)
    (d : core.result.Result (Option Sc) error.Error) (hend : it.«end».val = 255)
    (hrel : DerivedRel L (found S dl seed.val info.val (if it.exhausted then 256 else it.start.val)) d) :
    high.oprf.derive_scalar_loop inst it seed info dst d ⦃ r =>
      DerivedRel L (found S dl seed.val info.val 256) r ⦄ := by
  unfold high.oprf.derive_scalar_loop
  apply loop.spec_decr_nat (fun x => if x.1.exhausted then 0 else x.1.«end».val + 1 - x.1.start.val)
    (fun x => x.1.«end».val = 255 ∧
      DerivedRel L (found S dl seed.val info.val (if x.1.exhausted then 256 else x.1.start.val)) x.2)
  · rintro ⟨it, d⟩ ⟨hend, hrel⟩
    simp only at hend hrel ⊢
    unfold high.oprf.derive_scalar_loop.body
    step as ⟨o, it1, ho⟩
    have hk : it.start.val ≤ 255 := by scalar_tac
    by_cases hex : it.exhausted = true ∨ it.«end».val < it.start.val
    · rw [if_pos hex] at ho
      obtain ⟨rfl, -⟩ := ho
      have hx : it.exhausted = true := by rcases hex with h | h; exact h; omega
      simpa [hx] using hrel
    · rw [if_neg hex] at ho
      have hne : it.exhausted = false := by simpa using (not_or.mp hex).1
      have hit : o = some it.start ∧ it1.«end» = it.«end» ∧
          (if it1.exhausted = true then 256 else it1.start.val) = it.start.val + 1 ∧
          (if it1.exhausted = true then 0 else it1.«end».val + 1 - it1.start.val) <
            it.«end».val + 1 - it.start.val := by
        split at ho
        · obtain ⟨h1, h2, h3, h4⟩ := ho
          refine ⟨h1, h3, ?_, ?_⟩ <;> simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte] <;> omega
        · obtain ⟨h1, h2, h3, h4⟩ := ho
          refine ⟨h1, h3, ?_, ?_⟩ <;> simp only [h2, h3, h4, ↓reduceIte] <;> omega
      obtain ⟨rfl, hend1, hidx, hmeas⟩ := hit
      have post : ∀ d', DerivedRel L (found S dl seed.val info.val (it.start.val + 1)) d' →
          it1.«end».val = 255 ∧
            DerivedRel L (found S dl seed.val info.val (if it1.exhausted = true then 256 else it1.start.val)) d' ∧
            (if it1.exhausted = true then 0 else it1.«end».val + 1 - it1.start.val) <
              if it.exhausted = true then 0 else it.«end».val + 1 - it.start.val := by
        intro d' hd'
        rw [hidx, hne]
        exact ⟨by rw [hend1]; exact hend, hd', by simpa using hmeas⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrel
      rcases hf : found S dl seed.val info.val it.start.val with _ | n
      · rw [hf] at hrel
        simp only [DerivedRel] at hrel
        subst hrel
        simp only
        step with len_prefix_spec info (by omega) as ⟨a, ha⟩
        step as ⟨s, hs⟩
        step as ⟨s1, hs1⟩
        step as ⟨s2, hs2⟩
        unfold high.oprf.Dst.Insts.CoreConvertAsRefSliceU8.as_ref
        step with as_ref_spec dst dl hd as ⟨s3, hs3⟩
        have hmsg : (s2.val.map (·.val)).flatten = seed.val ++ framed info.val ++ [byte it.start.val] := by
          simp [hs2, hs, hs1, ha, framed, byte_val]
        step with L.hash_to_scalar s2 s3 (by rw [hmsg]; simp [framed, i2osp2, Slice.length] at hseed hinfo ⊢; omega)
          (by simp [Slice.length, hs3]; omega) (by simp [Slice.length, hs3]; omega) as ⟨r, sc, hr, hsc⟩
        subst hr
        step with L.is_zero _ _ hsc as ⟨b, hb⟩
        simp only [low.ct.into_public, bind_ok]
        rw [hmsg, hs3] at hsc hb
        have hf1 := found_succ S dl seed.val info.val it.start.val
        rw [hf, Option.none_or] at hf1
        split
        · simp only [WP.spec_ok]; apply post; rw [hf1]
          have : S.hashToScalar (seed.val ++ framed info.val ++ [byte it.start.val]) dl = 0 := by
            simpa [hb] using ‹b = true›
          simp only [this, ↓reduceIte, DerivedRel]
        · simp only [WP.spec_ok]; apply post; rw [hf1]
          have : S.hashToScalar (seed.val ++ framed info.val ++ [byte it.start.val]) dl ≠ 0 := by
            simpa [hb] using ‹¬b = true›
          simp only [this, ↓reduceIte, DerivedRel]
          exact ⟨sc, rfl, hsc⟩
      · rw [hf] at hrel
        obtain ⟨sc, rfl, hsc⟩ := hrel
        simp only [WP.spec_ok]
        apply post
        rw [found_succ, hf]
        exact ⟨sc, rfl, hsc⟩
  · exact ⟨hend, hrel⟩

/-- `DeriveKeyPair`'s private key, for an `info` of at most 65534 bytes. -/
theorem derive_scalar_spec (L : Lawful inst S) (mode : high.oprf.Mode) (seed info : Slice U8)
    (hseed : seed.length ≤ 2 ^ 19) :
    high.oprf.derive_scalar inst mode seed info ⦃ r =>
      if info.length ≤ 65534 then
        match S.deriveKeyPair (modeByte mode) seed.val info.val with
        | none => r = .Err (.KeyRejected .ScalarOutOfRange)
        | some n => ∃ s, r = .Ok s ∧ L.ScRep n s
      else r = .Err .WrongLength ⦄ := by
  have hn := L.name_len
  unfold high.oprf.derive_scalar
  rw [check_len_eq]
  by_cases hi : info.length ≤ 65534
  · simp only [hi, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, hs⟩
    step with dst_new_spec L s (by simp [Slice.length, hs]) mode as ⟨dst, hdst⟩
    have hdl : s.val ++ S.contextString (modeByte mode) = S.deriveKeyPairDst (modeByte mode) := by
      simp [hs, Suite.deriveKeyPairDst]
    rw [hdl] at hdst
    step with core.ops.range.RangeInclusive.new_spec as ⟨it, hs0, he0, hx0⟩
    step with derive_loop_spec L seed info dst _ hdst (by simp [Suite.deriveKeyPairDst])
      (by simp [Slice.length, Suite.deriveKeyPairDst, Suite.contextString, L.name_val.symm] at hn ⊢; omega)
      hi hseed it (.Ok none) (by simp [he0, core.num.U8.MAX, U8.rMax])
      (by simp [hx0, hs0, found, DerivedRel]) as ⟨d, hd⟩
    rw [← deriveKeyPair_found] at hd
    cases hk : S.deriveKeyPair (modeByte mode) seed.val info.val with
    | none =>
      rw [hk] at hd; simp only [DerivedRel] at hd; subst hd
      simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    | some n =>
      rw [hk] at hd; obtain ⟨sc, rfl, hsc⟩ := hd
      simp [hsc]
  · simp [hi, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
end

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

/-- `SerializeElement`, into a buffer of the element's length. -/
theorem encode_spec (L : Lawful inst S) (P : S.E) (e : E) (he : L.Rep P e) :
    high.oprf.encode inst e ⦃ b => Holds b (S.serialize P) ⦄ := by
  have hle := L.elementLen_le
  unfold high.oprf.encode
  simp only [L.elementLen_ok, bind_ok]
  step with zeroed_spec as ⟨b0, hb0⟩
  step with as_mut_spec b0 (by rw [hb0]; simp; omega) as ⟨s, back, hsl, hback⟩
  step with L.element_to_bytes P e s he (by rw [hsl, hb0]) as ⟨s1, hs1⟩
  have h := hback s1 (by simp [Slice.length, hs1, L.serialize_len, hb0])
  rwa [hs1] at h

/-- `DeserializeElement`, refusing a wrong length. -/
theorem decode_spec (L : Lawful inst S) (bytes : Slice U8) :
    high.oprf.decode inst bytes ⦃ r =>
      if bytes.length = L.elementLen.val then
        match S.deserialize bytes.val with
        | some P => ∃ e, r = .Ok e ∧ L.Rep P e
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.oprf.decode
  simp only [L.elementLen_ok, bind_ok]
  by_cases hl : bytes.length = L.elementLen.val
  · have hne : (bytes.len != L.elementLen) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hl)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hl]
    step with L.element_from_bytes bytes hl as ⟨o, ho⟩
    cases hd : S.deserialize bytes.val with
    | some P =>
      rw [hd] at ho; obtain ⟨e, rfl, he⟩ := ho
      simp only [core.option.Option.ok_or_else, WP.spec_ok]; exact ⟨e, rfl, he⟩
    | none =>
      rw [hd] at ho; subst ho
      simp only [core.option.Option.ok_or_else,
        high.oprf.decode.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once, L.zeros_ok, bind_ok]
      have hall := rind.slice_iter_all
        (high.oprf.decode.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool inst) ()
        (fun x => decide (x = 0#u8)) (fun x => rfl) ⟨bytes, 0⟩
      split
      · simp only [core.slice.Slice.iter, bind_ok]
        step with hall as ⟨b2, hb2⟩
        rcases b2 with ⟨c, it'⟩
        cases c <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
      · simp [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · have hne : (bytes.len != L.elementLen) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hl; rw [← Slice.len_val, h]
    simp [hne, hl, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `HashToScalar` of the concatenation of `msg` under the mode's default DST. -/
theorem hash_to_scalar_spec (L : Lawful inst S) (mode : high.oprf.Mode) (msg : Slice (Slice U8))
    (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 20) :
    high.oprf.hash_to_scalar inst mode msg ⦃ r => ∃ s, r = .Ok s ∧
      L.ScRep (S.hashToScalar (msg.val.map (·.val)).flatten (S.hashToScalarDst (modeByte mode))) s ⦄ := by
  have hnl := L.name_len
  unfold high.oprf.hash_to_scalar
  step as ⟨s, hs⟩
  step with dst_new_spec L s (by simp [Slice.length, hs]) mode as ⟨dst, hdst⟩
  unfold high.oprf.Dst.Insts.CoreConvertAsRefSliceU8.as_ref
  step with as_ref_spec _ _ hdst as ⟨s1, hs1⟩
  have hdstv : s1.val = S.hashToScalarDst (modeByte mode) := by rw [hs1]; simp [hs, Suite.hashToScalarDst]
  step with L.hash_to_scalar msg s1 hm (by simp [Slice.length, hdstv, Suite.hashToScalarDst])
    (by simp [Slice.length, hdstv, Suite.hashToScalarDst, Suite.contextString, L.name_val.symm] at hnl ⊢; omega)
    as ⟨r, sc, hr, hsc⟩
  rw [hdstv] at hsc
  exact ⟨sc, hr, hsc⟩

/-- `Hash(m || I2OSP(len(element), 2) || element || "Finalize")`, from a
context that absorbed `m`. -/
theorem finish_spec (L : Lawful inst S) (h : H) (m : List U8) (ha : L.Absorbed m h)
    (hm : m.length ≤ 2 ^ 31) (el : Slice U8) (hel : el.length ≤ 67) :
    high.oprf.finish inst h el ⦃ out => Holds out (S.hash (m ++ framed el.val ++
      [70#u8, 105#u8, 110#u8, 97#u8, 108#u8, 105#u8, 122#u8, 101#u8])) ⦄ := by
  have hol := L.output_le
  unfold high.oprf.finish
  step with len_prefix_spec el (by simp [Slice.length] at hel ⊢; omega) as ⟨a, hav⟩
  step as ⟨s, hs⟩
  have hsv : s.val = i2osp2 el.length := by simp [hs, hav]
  step with L.update m h s ha (by simp [Slice.length, hsv, i2osp2]; omega) as ⟨h1, ha1⟩
  step with L.update _ h1 el ha1 (by simp [Slice.length, hsv, i2osp2] at hel ⊢; omega) as ⟨h2, ha2⟩
  step as ⟨s1, hs1⟩
  step with L.update _ h2 s1 ha2 (by simp [Slice.length, hsv, hs1, i2osp2] at hel ⊢; omega) as ⟨h3, ha3⟩
  simp only [L.output_ok, bind_ok]
  step with zeroed_spec as ⟨b, hb⟩
  step with L.finish_into _ h3 _ ha3 (by simp [Slice.length, hsv, hs1, i2osp2] at hel ⊢; omega) as ⟨full1, hfull⟩
  step as ⟨full2, hf2, hf2l⟩
  step with as_mut_spec b (by rw [hb]; simp; omega) as ⟨s2, back, hs2l, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 full2 (by rw [hs2l, hf2l, hb]) as ⟨s3, hs3⟩
  subst s3
  have h := hback full2 (by rw [hf2l, hb])
  have hv : full2.val = S.hash (m ++ framed el.val ++
      [70#u8, 105#u8, 110#u8, 97#u8, 108#u8, 105#u8, 122#u8, 101#u8]) := by
    have ht : List.slice 0 L.outputLen.val full1.to_slice.val = List.take L.outputLen.val full1.val := by
      simp [List.slice, Array.val_to_slice]
    rw [hf2, ht, hfull, hsv, hs1]
    simp [framed]
  rw [hv] at h
  exact h

end

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

/-- `Blind(input)` with the scalar `blind`, representing `b`: the client's
state, which absorbed `I2OSP(len(input), 2) || input`, the blinded element,
and its encoding. -/
theorem blind_spec (L : Lawful inst S) (mode : high.oprf.Mode) (input : Slice U8) (blind : Sc) (b : Nat)
    (hb : L.ScRep b blind) :
    high.oprf.ClientState.impl.blind inst mode input blind ⦃ r =>
      if input.length ≤ 65534 then
        match S.blind (modeByte mode) input.val b with
        | some P => ∃ st e enc, r = .Ok (st, e, enc) ∧ L.Rep P e ∧ Holds enc (S.serialize P) ∧
            st.blind = blind ∧ L.Absorbed (framed input.val) st.hash
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.ClientState.impl.blind
  rw [check_len_eq]
  by_cases hlen : input.length ≤ 65534
  · have hnl := L.name_len
    simp only [hlen, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨s, hs⟩
    step with dst_new_spec L s (by simp [Slice.length, hs]) mode as ⟨dst, hdst⟩
    unfold high.oprf.Dst.Insts.CoreConvertAsRefSliceU8.as_ref
    step with as_ref_spec _ _ hdst as ⟨s1, hs1⟩
    have hdstv : s1.val = S.hashToGroupDst (modeByte mode) := by rw [hs1]; simp [hs, Suite.hashToGroupDst]
    step with L.hash_to_group input s1 (by omega) (by simp [Slice.length, hdstv, Suite.hashToGroupDst])
      (by simp [Slice.length, hdstv, Suite.hashToGroupDst, Suite.contextString, L.name_val.symm] at hnl ⊢; omega)
      as ⟨r1, hr1, hr2⟩
    rw [hdstv] at hr1 hr2
    by_cases hid : S.isIdentity (S.hashToGroup input.val (S.hashToGroupDst (modeByte mode)))
    · rw [hr1 hid]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        Suite.blind, hid]
    · obtain ⟨e, he1, he⟩ := hr2 hid
      rw [he1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with L.mul _ e b blind he hid hb as ⟨bl, hbl⟩
      step with encode_spec L _ bl hbl as ⟨enc, henc⟩
      simp only [low.ct.into_public, bind_ok]
      have hnew := L.new
      step with hnew as ⟨h0, h0a⟩
      step with len_prefix_spec input (by omega) as ⟨a, ha⟩
      step as ⟨s2, hs2⟩
      have hs2v : s2.val = i2osp2 input.length := by simp [hs2, ha]
      step with L.update [] h0 s2 h0a (by simp [Slice.length, hs2v, i2osp2]) as ⟨h1, h1a⟩
      step with L.update _ h1 input h1a (by simp [Slice.length, hs2v, i2osp2] at hlen ⊢; omega) as ⟨h2, h2a⟩
      simp only [WP.spec_ok, hlen, ↓reduceIte, Suite.blind, hid]
      exact ⟨⟨blind, h2⟩, bl, enc, rfl, hbl, henc, rfl, by simpa [framed, hs2v] using h2a⟩
  · simp [hlen, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Finalize(input, blind, evaluatedElement)`, from the state `Blind` left. -/
theorem finalize_spec (L : Lawful inst S) (st : high.oprf.ClientState G H Sc E) (input : List U8) (b : Nat)
    (hb : L.ScRep b st.blind) (hb0 : b ≠ 0) (ha : L.Absorbed (framed input) st.hash)
    (hin : input.length ≤ 65534) (P : S.E) (e : E) (he : L.Rep P e) (hP : ¬S.isIdentity P) :
    high.oprf.ClientState.finalize inst st e ⦃ out => Holds out (S.finalize input b P) ⦄ := by
  have hle := L.elementLen_le
  unfold high.oprf.ClientState.finalize
  step with L.invert b st.blind hb hb0 as ⟨t, ht⟩
  step with L.mul P e _ t he hP ht as ⟨u, hu⟩
  simp only [L.clone, bind_ok]
  step with encode_spec L _ u hu as ⟨eb, heb⟩
  step with as_ref_spec _ _ heb as ⟨s, hs⟩
  step with finish_spec L st.hash (framed input) ha (by simp [framed, i2osp2]; omega) s
    (by simp [Slice.length, hs, L.serialize_len]; omega) as ⟨out, hout⟩
  rw [hs] at hout
  exact hout

/-- `Evaluate(skS, input)` under the key `k`, representing `n`. -/
theorem evaluate_spec (L : Lawful inst S) (mode : high.oprf.Mode) (k : Sc) (n : Nat) (hk : L.ScRep n k)
    (input : Slice U8) :
    high.oprf.evaluate inst mode k input ⦃ r =>
      if input.length ≤ 65534 then
        match S.evaluate (modeByte mode) n input.val with
        | some out => ∃ o, r = .Ok o ∧ Holds o out
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.evaluate
  rw [check_len_eq]
  by_cases hlen : input.length ≤ 65534
  · have hnl := L.name_len
    have hle := L.elementLen_le
    simp only [hlen, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨s, hs⟩
    step with dst_new_spec L s (by simp [Slice.length, hs]) mode as ⟨dst, hdst⟩
    unfold high.oprf.Dst.Insts.CoreConvertAsRefSliceU8.as_ref
    step with as_ref_spec _ _ hdst as ⟨s1, hs1⟩
    have hdstv : s1.val = S.hashToGroupDst (modeByte mode) := by rw [hs1]; simp [hs, Suite.hashToGroupDst]
    step with L.hash_to_group input s1 (by omega) (by simp [Slice.length, hdstv, Suite.hashToGroupDst])
      (by simp [Slice.length, hdstv, Suite.hashToGroupDst, Suite.contextString, L.name_val.symm] at hnl ⊢; omega)
      as ⟨r1, hr1, hr2⟩
    rw [hdstv] at hr1 hr2
    by_cases hid : S.isIdentity (S.hashToGroup input.val (S.hashToGroupDst (modeByte mode)))
    · rw [hr1 hid]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        Suite.evaluate, hid]
    · obtain ⟨e, he1, he⟩ := hr2 hid
      rw [he1]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with L.mul _ e n k he hid hk as ⟨iss, hiss⟩
      step with encode_spec L _ iss hiss as ⟨enc, henc⟩
      have hnew := L.new
      step with hnew as ⟨h0, h0a⟩
      step with len_prefix_spec input (by omega) as ⟨a, ha⟩
      step as ⟨s2, hs2⟩
      have hs2v : s2.val = i2osp2 input.length := by simp [hs2, ha]
      step with L.update [] h0 s2 h0a (by simp [Slice.length, hs2v, i2osp2]) as ⟨h1, h1a⟩
      step with L.update _ h1 input h1a (by simp [Slice.length, hs2v, i2osp2] at hlen ⊢; omega) as ⟨h2, h2a⟩
      step with as_ref_spec _ _ henc as ⟨s3, hs3⟩
      have h2a' : L.Absorbed (framed input.val) h2 := by simpa [framed, hs2v] using h2a
      step with finish_spec L h2 (framed input.val) h2a' (by simp [framed, i2osp2, Slice.length] at hlen ⊢; omega)
        s3 (by simp [Slice.length, hs3, L.serialize_len]; omega) as ⟨out, hout⟩
      simp only [WP.spec_ok, hlen, ↓reduceIte, Suite.evaluate, hid]
      rw [hs3] at hout
      exact ⟨out, rfl, hout⟩
  · simp [hlen, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `BlindEvaluate(skS, blindedElement)`, of the encoded blinded element. -/
theorem evaluate_element_spec (L : Lawful inst S) (key : high.oprf.Key G H Sc E) (n : Nat)
    (hk : L.ScRep n key.k) (blinded : Slice U8) :
    high.oprf.Key.evaluate_element inst key blinded ⦃ r =>
      if blinded.length = L.elementLen.val then
        match S.blindEvaluate n blinded.val with
        | some Z => ∃ ev, r = .Ok ev ∧ Holds ev (S.serialize Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.oprf.Key.evaluate_element
  step with decode_spec L blinded as ⟨r, hr⟩
  by_cases hl : blinded.length = L.elementLen.val
  · simp only [hl, ↓reduceIte] at hr ⊢
    cases hd : S.deserialize blinded.val with
    | none =>
      simp only [hd] at hr
      obtain ⟨kfe, rfl⟩ := hr
      simp [Suite.blindEvaluate, hd, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some P =>
      simp only [hd] at hr
      obtain ⟨e, rfl, he⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.oprf.Key.mul]
      step with L.mul P e n key.k he (L.deserialize_serialize _ _ hd).2 hk as ⟨t, ht⟩
      step with encode_spec L _ t ht as ⟨b, hb⟩
      simp only [low.ct.into_public, bind_ok, WP.spec_ok, Suite.blindEvaluate, hd, Option.map_some]
      exact ⟨b, rfl, hb⟩
  · simp only [hl, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Finalize(input, blind, evaluatedElement)`, of the encoded evaluated
element. -/
theorem finalize_encoded_spec (L : Lawful inst S) (st : high.oprf.ClientState G H Sc E) (input : List U8)
    (b : Nat) (hb : L.ScRep b st.blind) (hb0 : b ≠ 0) (ha : L.Absorbed (framed input) st.hash)
    (hin : input.length ≤ 65534) (evaluated : Slice U8) :
    high.oprf.ClientState.finalize_encoded inst st evaluated ⦃ r =>
      if evaluated.length = L.elementLen.val then
        match S.deserialize evaluated.val with
        | some Z => ∃ o, r = .Ok o ∧ Holds o (S.finalize input b Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.oprf.ClientState.finalize_encoded
  step with decode_spec L evaluated as ⟨r, hr⟩
  by_cases hl : evaluated.length = L.elementLen.val
  · simp only [hl, ↓reduceIte] at hr ⊢
    cases hd : S.deserialize evaluated.val with
    | none =>
      simp only [hd] at hr
      obtain ⟨kfe, rfl⟩ := hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some Z =>
      simp only [hd] at hr
      obtain ⟨e, rfl, he⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with finalize_spec L st input b hb hb0 ha hin Z e he (L.deserialize_serialize _ _ hd).2 as ⟨o, ho⟩
      exact ⟨o, rfl, ho⟩
  · simp only [hl, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end

/-! ## The VOPRF's batches and proofs -/

/-- The first `k` chunks of `n` bytes of `l`. -/
def chunks (n : Nat) : Nat → List U8 → List (List U8)
  | 0, _ => []
  | k + 1, l => l.take n :: chunks n k (l.drop n)

theorem chunks_add (n a b : Nat) (l : List U8) :
    chunks n (a + b) l = chunks n a l ++ chunks n b (l.drop (a * n)) := by
  induction a generalizing l with
  | zero => simp [chunks]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, chunks, chunks, ih, List.drop_drop]
    simp [Nat.succ_mul, Nat.add_comm]

theorem chunks_succ (n k : Nat) (l : List U8) :
    chunks n (k + 1) l = chunks n k l ++ [(l.drop (k * n)).take n] := by
  rw [chunks_add]; rfl

theorem chunks_length (n : Nat) : ∀ k l, (chunks n k l).length = k
  | 0, _ => rfl
  | k + 1, l => by simp [chunks, chunks_length n k]

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

/-- `decode_batch`'s loop holds the elements decoded so far, with the bytes
past them, or the first error. -/
def BatchInv (L : Lawful inst S) (bytes : Slice U8) (count : Nat) :
    alloc.vec.Vec E × Slice U8 × core.result.Result Unit error.Error → Prop
  | (es, rest, dec) => es.val.length ≤ count ∧
    (dec = .Ok () → rest.val = bytes.val.drop (es.val.length * L.elementLen.val) ∧
      ∃ Ps, (chunks L.elementLen.val es.val.length bytes.val).mapM S.deserialize = some Ps ∧
        List.Forall₂ L.Rep Ps es.val) ∧
    (∀ e, dec = .Err e → (∃ kfe, e = .KeyRejected kfe) ∧
      (chunks L.elementLen.val count bytes.val).mapM S.deserialize = none)

theorem decode_batch_loop_spec (L : Lawful inst S) (bytes : Slice U8) (count : Usize)
    (hcount : bytes.length = count.val * L.elementLen.val) (hc : count.val ≤ 65536)
    (es : alloc.vec.Vec E) (rest : Slice U8) (dec : core.result.Result Unit error.Error)
    (hinv : BatchInv L bytes count.val (es, rest, dec)) :
    high.oprf.voprf.decode_batch_loop inst L.elementLen count es rest dec ⦃ r =>
      (r.2 = .Ok () → r.1.val.length = count.val ∧
        ∃ Ps, (chunks L.elementLen.val count.val bytes.val).mapM S.deserialize = some Ps ∧
          List.Forall₂ L.Rep Ps r.1.val) ∧
      (∀ e, r.2 = .Err e → (∃ kfe, e = .KeyRejected kfe) ∧
        (chunks L.elementLen.val count.val bytes.val).mapM S.deserialize = none) ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.oprf.voprf.decode_batch_loop
  apply loop.spec_decr_nat
    (fun x => match x.2.2 with | .Ok _ => count.val + 1 - x.1.val.length | .Err _ => 0)
    (BatchInv L bytes count.val)
  · rintro ⟨es, rest, dec⟩ ⟨hle, hok, herr⟩
    unfold high.oprf.voprf.decode_batch_loop.body
    cases dec with
    | Err e =>
      simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨by simp, herr⟩
    | Ok u =>
      cases u
      obtain ⟨hrest, Ps, hPs, hF⟩ := hok rfl
      simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte]
      by_cases hj : es.val.length < count.val
      · have hjl : alloc.vec.Vec.len es < count := by scalar_tac
        simp only [hjl, ↓reduceIte]
        have hrl : L.elementLen.val ≤ rest.length := by
          have : rest.length = (count.val - es.val.length) * L.elementLen.val := by
            simp only [Slice.length] at hcount ⊢; rw [hrest, List.length_drop, hcount, Nat.sub_mul]
          rw [this]; apply Nat.le_mul_of_pos_left; omega
        simp only [core.slice.Slice.split_at_checked, hrl, ↓reduceIte, bind_ok]
        have hel : (Slice.from (rest.val.take L.elementLen.val) (by have := rest.property; simp only [List.length_take]; omega)).length
            = L.elementLen.val := by simp [Slice.length]; omega
        step with decode_spec L _ as ⟨r, hr⟩
        rw [if_pos hel] at hr
        have hchunk : (Slice.from (rest.val.take L.elementLen.val) (by have := rest.property; simp only [List.length_take]; omega)).val =
            (bytes.val.drop (es.val.length * L.elementLen.val)).take L.elementLen.val := by simp [hrest]
        rw [hchunk] at hr
        cases hd : S.deserialize ((bytes.val.drop (es.val.length * L.elementLen.val)).take L.elementLen.val) with
        | some P =>
          rw [hd] at hr; obtain ⟨e, rfl, he⟩ := hr
          step as ⟨es1, hes1⟩
          refine ⟨⟨by simp [hes1]; omega, fun _ => ⟨?_, Ps ++ [P], ?_, ?_⟩, by simp⟩, by simp [hes1]; omega⟩
          · simp [hes1, hrest, List.drop_drop]; ring_nf
          · rw [hes1, List.length_append, List.length_singleton, chunks_succ, List.mapM_append, hPs]; simp [hd]
          · rw [hes1]; exact List.rel_append hF (List.Forall₂.cons he List.Forall₂.nil)
        | none =>
          rw [hd] at hr; obtain ⟨kfe, rfl⟩ := hr
          simp only [WP.spec_ok]
          refine ⟨⟨hle, by simp, fun e he => ⟨⟨kfe, by injection he with he; exact he.symm⟩, ?_⟩⟩, by simp; omega⟩
          rw [show count.val = es.val.length + ((count.val - es.val.length - 1) + 1) by omega, chunks_add,
            chunks, List.mapM_append, hPs]
          simp [List.mapM_cons, hd]
      · have hjl : ¬ alloc.vec.Vec.len es < count := by scalar_tac
        simp only [hjl, ↓reduceIte, WP.spec_ok]
        refine ⟨fun _ => ⟨by omega, Ps, by rw [show count.val = es.val.length by omega]; exact hPs, hF⟩, by simp⟩
  · exact hinv

/-- A batch of encoded elements: refused unless it is one to 65536 whole
elements, each of which decodes. -/
theorem decode_batch_spec (L : Lawful inst S) (bytes : Slice U8) :
    high.oprf.voprf.decode_batch inst bytes ⦃ r =>
      if bytes.length = 0 ∨ bytes.length % L.elementLen.val ≠ 0 ∨
          65536 < bytes.length / L.elementLen.val then r = .Err .WrongLength
      else match (chunks L.elementLen.val (bytes.length / L.elementLen.val) bytes.val).mapM S.deserialize with
        | some Ps => ∃ es : alloc.vec.Vec E, r = .Ok es ∧ List.Forall₂ L.Rep Ps es.val
        | none => ∃ kfe, r = .Err (.KeyRejected kfe) ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.oprf.voprf.decode_batch
  simp only [L.elementLen_ok, bind_ok]
  step as ⟨count, hcount⟩
  have hcv : count.val = bytes.length / L.elementLen.val := by simpa [Slice.len_val] using hcount
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases h0 : bytes.length = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨b1, hb1⟩
    by_cases hm : bytes.length % L.elementLen.val = 0
    · have hb1t : b1 = true := by simpa [Slice.len_val, hm] using hb1
      simp only [hb1t, ↓reduceIte]
      unfold high.oprf.voprf.MAX_BATCH
      step as ⟨mb, hmb⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hmbv : mb.val = 65536 := by
        rw [hmb, Usize.size_def, Usize.numBits_def]
        rcases System.Platform.numBits_eq with h | h <;> simp [h]
      by_cases hgt : 65536 < bytes.length / L.elementLen.val
      · have hcm : count > mb := by scalar_tac
        simp [hcm, hgt]
      · have hcm : ¬ count > mb := by scalar_tac
        simp only [hcm, ↓reduceIte]
        step with decode_batch_loop_spec L bytes count
          (by rw [hcv]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm) (by omega) (alloc.vec.Vec.with_capacity E count) bytes (.Ok ())
          ⟨by simp [alloc.vec.Vec.with_capacity], fun _ => ⟨by simp [alloc.vec.Vec.with_capacity], [],
            by simp [alloc.vec.Vec.with_capacity, chunks], by simp [alloc.vec.Vec.with_capacity]⟩,
            fun e he => by cases he⟩ as ⟨es1, dec, hok, herr⟩
        have hcond : ¬(False ∨ bytes.length % L.elementLen.val ≠ 0 ∨ 65536 < bytes.length / L.elementLen.val) := by
          simp [hm, hgt]
        simp only [hcond, ↓reduceIte]
        rw [← hcv]
        cases dec with
        | Ok u =>
          obtain ⟨-, Ps, hPs, hF⟩ := hok rfl
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hPs, WP.spec_ok]
          exact ⟨es1, rfl, hF⟩
        | Err e =>
          obtain ⟨⟨kfe, rfl⟩, hnone⟩ := herr e rfl
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hnone]
    · have hb1f : b1 = false := by simpa [Slice.len_val, hm] using hb1
      simp [hb1f, hm]

theorem chunks_flatten (n : Nat) : ∀ xs : List (List U8), (∀ x ∈ xs, x.length = n) →
    chunks n xs.length xs.flatten = xs
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    simp only [List.length_cons, List.flatten_cons, chunks]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      chunks_flatten n xs (fun y hy => h y (by simp [hy]))]

theorem flatten_length (n : Nat) : ∀ xs : List (List U8), (∀ x ∈ xs, x.length = n) →
    xs.flatten.length = xs.length * n
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      flatten_length n xs (fun y hy => h y (by simp [hy])), h x (by simp)]
    ring

theorem zip_nid {S : Suite} {Cs : List S.E} {ws : List Nat} (h : ∀ C ∈ Cs, ¬S.isIdentity C) :
    ∀ pn ∈ Cs.zip ws, ¬S.isIdentity pn.1 := fun pn hpn => h _ (List.of_mem_zip hpn).1

theorem forall_of_forall₂_left {α β : Type _} {R : α → β → Prop} {P : α → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) (hp : ∀ x y, R x y → P x) : ∀ x ∈ a, P x := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp _ _ hxy
    · exact ih x hx

theorem forall₂_zip_zip {α β γ δ : Type _} {R : α → β → Prop} {P : γ → δ → Prop} :
    ∀ {a b c d}, List.Forall₂ R a b → List.Forall₂ P c d →
      List.Forall₂ (fun x y => R x.1 y.1 ∧ P x.2 y.2) (a.zip c) (b.zip d)
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons _ _, .nil => by simp
  | _, _, _, _, .cons h1 h2, .cons h3 h4 => by
    rw [List.zip_cons_cons, List.zip_cons_cons]
    exact List.Forall₂.cons ⟨h1, h3⟩ (forall₂_zip_zip h2 h4)

theorem composite_eq (S : Suite) (w : List Nat) (X : List S.E) :
    S.composite w X = (X.zip w).foldl (fun M pn => pn.2 • pn.1 + M) 0 := by
  unfold Suite.composite
  rw [← List.zip_swap, List.foldl_map]
  rfl

theorem gen_s (o c k r : Nat) : ((o - c) % o * k + r) % o = (r + (o - c) * k) % o := by
  rw [Nat.add_comm r, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

theorem compositeWeights_succ (S : Suite) (Bm : List U8) (n j : Nat) (bl ev : List U8) :
    S.compositeWeights Bm (chunks n (j + 1) bl) (chunks n (j + 1) ev) =
      S.compositeWeights Bm (chunks n j bl) (chunks n j ev) ++
        [S.compositeWeight (S.compositeSeed Bm) j ((bl.drop (j * n)).take n) ((ev.drop (j * n)).take n)] := by
  unfold Suite.compositeWeights
  rw [chunks_succ, chunks_succ, List.zip_append (by simp [chunks_length])]
  simp only [List.length_append, chunks_length, List.length_singleton, List.range_succ]
  rw [List.zipWith_append (by simp [chunks_length])]
  simp

/-- `composite_weights`'s loop holds the weights of the pairs so far, with the
bytes past them. -/
def WeightsInv (L : Lawful inst S) (Bm : List U8) (bl ev : Slice U8) (count : Nat) :
    alloc.vec.Vec Sc × Slice U8 × Slice U8 × core.result.Result Unit error.Error → Prop
  | (ws, b, e, h) => h = .Ok () ∧ ws.val.length ≤ count ∧
    b.val = bl.val.drop (ws.val.length * L.elementLen.val) ∧
    e.val = ev.val.drop (ws.val.length * L.elementLen.val) ∧
    List.Forall₂ L.ScRep (S.compositeWeights Bm (chunks L.elementLen.val ws.val.length bl.val)
      (chunks L.elementLen.val ws.val.length ev.val)) ws.val

theorem composite_weights_loop_spec (L : Lawful inst S) (Bm : List U8) (seed : Slice U8)
    (hseed : seed.val = S.compositeSeed Bm) (bl ev : Slice U8) (count : Usize)
    (hbl : bl.length = count.val * L.elementLen.val) (hev : ev.length = count.val * L.elementLen.val)
    (hc : count.val ≤ 65536) (ws : alloc.vec.Vec Sc) (b e : Slice U8)
    (hinv : WeightsInv L Bm bl ev count.val (ws, b, e, .Ok ())) :
    high.oprf.voprf.composite_weights_loop inst L.elementLen seed count ws b e (.Ok ()) ⦃ r =>
      r.2 = .Ok () ∧ List.Forall₂ L.ScRep (S.compositeWeights Bm (chunks L.elementLen.val count.val bl.val)
        (chunks L.elementLen.val count.val ev.val)) r.1.val ⦄ := by
  have hn0 := L.elementLen_pos
  have hnle := L.elementLen_le
  have hsl : seed.length ≤ 64 := by
    simp only [Slice.length, hseed, Suite.compositeSeed, L.hash_len]; exact L.output_le
  unfold high.oprf.voprf.composite_weights_loop
  apply loop.spec_decr_nat (fun x => count.val - x.1.val.length) (WeightsInv L Bm bl ev count.val)
  · rintro ⟨ws, b, e, h⟩ ⟨rfl, hle, hb, he, hF⟩
    unfold high.oprf.voprf.composite_weights_loop.body
    simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte]
    by_cases hj : ws.val.length < count.val
    · have hjl : alloc.vec.Vec.len ws < count := by scalar_tac
      simp only [hjl, ↓reduceIte]
      have hrem : (count.val - ws.val.length) * L.elementLen.val ≥ L.elementLen.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hbl' : L.elementLen.val ≤ b.length := by
        simp only [Slice.length] at hbl ⊢; rw [hb, List.length_drop, hbl, ← Nat.sub_mul]; exact hrem
      have hel' : L.elementLen.val ≤ e.length := by
        simp only [Slice.length] at hev ⊢; rw [he, List.length_drop, hev, ← Nat.sub_mul]; exact hrem
      simp only [core.slice.Slice.split_at_checked, hbl', hel', ↓reduceIte, bind_ok]
      have hi := be16 (alloc.vec.Vec.len ws) (by scalar_tac)
      simp only [lift, bind_ok]
      have hlp := len_prefix_spec seed (by omega)
      step with hlp as ⟨a, hav⟩
      step with len_prefix_spec as ⟨a1, ha1⟩
      step with len_prefix_spec as ⟨a2, ha2⟩
      have hjv : (alloc.vec.Vec.len ws).val = ws.val.length := by simp
      have hmsg : ((Array.make 8#usize [a.to_slice, seed,
          (core.num.U16.to_be_bytes (UScalar.cast UScalarTy.U16 (alloc.vec.Vec.len ws))).to_slice, a1.to_slice,
          Slice.from (List.take L.elementLen.val b.val) (by have := b.property; simp only [List.length_take]; omega),
          a2.to_slice,
          Slice.from (List.take L.elementLen.val e.val) (by have := e.property; simp only [List.length_take]; omega),
          (Array.make 9#usize [67#u8, 111#u8, 109#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 101#u8]
            high.oprf.voprf.composite_weights_loop.body._proof_2).to_slice] (by simp)).to_slice.val.map
            (·.val)).flatten =
          framed (S.compositeSeed Bm) ++ i2osp2 ws.val.length ++
            framed ((bl.val.drop (ws.val.length * L.elementLen.val)).take L.elementLen.val) ++
            framed ((ev.val.drop (ws.val.length * L.elementLen.val)).take L.elementLen.val) ++
            [67#u8, 111#u8, 109#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 101#u8] := by
        simp [Array.val_to_slice, hav, ha1, ha2, hi, hjv, hseed, framed, hb, he, Slice.length]
      step with hash_to_scalar_spec L .Voprf _ (by
          rw [hmsg]; have := L.output_le; simp [framed, i2osp2, Suite.compositeSeed, L.hash_len]; omega)
        as ⟨r, w, hr, hw⟩
      rw [hmsg] at hw
      subst hr
      step as ⟨ws1, hws1⟩
      refine ⟨⟨by simp, by simp [hws1]; omega, ?_, ?_, ?_⟩, by simp [hws1]; omega⟩
      · simp [hb, List.drop_drop, hws1]; ring_nf
      · simp [he, List.drop_drop, hws1]; ring_nf
      · rw [hws1, List.length_append, List.length_singleton, compositeWeights_succ]
        exact List.rel_append hF (List.Forall₂.cons hw List.Forall₂.nil)
    · have hjl : ¬ alloc.vec.Vec.len ws < count := by scalar_tac
      simp only [hjl, ↓reduceIte, WP.spec_ok]
      refine ⟨by simp, ?_⟩
      rw [show count.val = ws.val.length by omega]; exact hF
  · exact hinv

/-- The composite weights of the encoded batches `blinded` and `evaluated`,
of one length, for the public key's encoding `Bm`. -/
theorem composite_weights_spec (L : Lawful inst S) (pub : high.oprf.voprf.Public G H Sc E) (Bm : List U8)
    (hB : Holds pub.bytes Bm) (blinded evaluated : Slice U8) (hl : blinded.length = evaluated.length)
    (hm : blinded.length % L.elementLen.val = 0) (hc : blinded.length / L.elementLen.val ≤ 65536) :
    high.oprf.voprf.composite_weights inst pub blinded evaluated ⦃ r =>
      ∃ ws : alloc.vec.Vec Sc, r = .Ok ws ∧
        List.Forall₂ L.ScRep
          (S.compositeWeights Bm (chunks L.elementLen.val (blinded.length / L.elementLen.val) blinded.val)
            (chunks L.elementLen.val (blinded.length / L.elementLen.val) evaluated.val)) ws.val ⦄ := by
  have hnl := L.name_len
  have hol := L.output_le
  have hn0 := L.elementLen_pos
  have hBl : Bm.length ≤ 67 := by have := hB.1; have := hB.2.2; simp at *; omega
  unfold high.oprf.voprf.composite_weights
  step as ⟨s, hs⟩
  step with dst_new_spec L s (by simp [Slice.length, hs]) .Voprf as ⟨dst, hdst⟩
  have hnew := L.new
  step with hnew as ⟨h0, h0a⟩
  step with as_ref_spec _ _ hB as ⟨p1, hp1⟩
  step with len_prefix_spec as ⟨a, hav⟩
  step as ⟨s1, hs1⟩
  step with L.update _ h0 s1 h0a (by simp [Slice.length, hs1, hav, i2osp2]) as ⟨h1, h1a⟩
  step with L.update _ h1 p1 h1a (by simp [Slice.length, hs1, hav, hp1, i2osp2]; omega) as ⟨h2, h2a⟩
  unfold high.oprf.Dst.Insts.CoreConvertAsRefSliceU8.as_ref
  step with as_ref_spec _ _ hdst as ⟨s2, hs2⟩
  have hs2v : s2.val = S.seedDst := by rw [hs2]; simp [hs, Suite.seedDst, modeByte]
  have hs2l : s2.length ≤ 48 := by
    simp [Slice.length, hs2v, Suite.seedDst, Suite.contextString, L.name_val.symm] at hnl ⊢; omega
  step with len_prefix_spec as ⟨a1, ha1⟩
  step as ⟨s3, hs3⟩
  step with L.update _ h2 s3 h2a (by simp [Slice.length, hs1, hav, hp1, hs3, ha1, i2osp2]; omega) as ⟨h3, h3a⟩
  step with L.update _ h3 s2 h3a (by simp [Slice.length, hs1, hav, hp1, hs3, ha1, i2osp2] at hs2l ⊢; omega)
    as ⟨h4, h4a⟩
  step with L.finish_into _ h4 _ h4a (by simp [Slice.length, hs1, hav, hp1, hs3, ha1, i2osp2] at hs2l ⊢; omega)
    as ⟨seed1, hseed1⟩
  simp only [L.output_ok, bind_ok]
  step as ⟨seed2, hseed2, hseed2l⟩
  have hsd : seed2.val = S.compositeSeed Bm := by
    have ht : List.slice 0 L.outputLen.val seed1.to_slice.val = List.take L.outputLen.val seed1.val := by
      simp [List.slice, Array.val_to_slice]
    rw [hseed2, ht, hseed1, Suite.compositeSeed]
    simp [framed, hs1, hav, hp1, hs3, ha1, Slice.length, hs2v, Array.val_to_slice]
  simp only [L.elementLen_ok, bind_ok]
  step as ⟨count, hcount⟩
  have hcv : count.val = blinded.length / L.elementLen.val := by simpa [Slice.len_val] using hcount
  have hbl : blinded.length = count.val * L.elementLen.val := by
    rw [hcv]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
  step with composite_weights_loop_spec L Bm seed2 hsd blinded evaluated count hbl (by rw [← hl, hbl])
    (by omega) (alloc.vec.Vec.with_capacity Sc count) blinded evaluated
    ⟨rfl, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity, chunks, Suite.compositeWeights]⟩ as ⟨ws, hashed, hh, hF⟩
  subst hh
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, ← hcv]
  exact ⟨ws, rfl, hF⟩

/-- `SerializeScalar`, into a buffer of the scalar's length. -/
theorem scalar_bytes_spec (L : Lawful inst S) (n : Nat) (sc : Sc) (hs : L.ScRep n sc) :
    high.oprf.scalar_bytes inst sc ⦃ b => Holds b (S.serializeScalar n) ⦄ := by
  have hle := L.scalarLen_le
  unfold high.oprf.scalar_bytes
  simp only [L.scalarLen_ok, bind_ok]
  step with zeroed_spec as ⟨b0, hb0⟩
  step with as_mut_spec b0 (by rw [hb0]; simp; omega) as ⟨s, back, hsl, hback⟩
  step with L.scalar_to_bytes n sc s hs (by rw [hsl, hb0]) as ⟨s1, hs1⟩
  have h := hback s1 (by simp [Slice.length, hs1, L.serializeScalar_len, hb0])
  rwa [hs1] at h

/-- The challenge of `M`, `Z`, `t2`, and `t3`. -/
theorem challenge_spec (L : Lawful inst S) (pub : high.oprf.voprf.Public G H Sc E) (Bm : List U8)
    (hB : Holds pub.bytes Bm) (hBl : Bm.length = L.elementLen.val) (M Z T2 T3 : S.E) (m z t2 t3 : E)
    (hM : L.Rep M m) (hZ : L.Rep Z z) (hT2 : L.Rep T2 t2) (hT3 : L.Rep T3 t3) :
    high.oprf.voprf.challenge inst pub (Array.make 4#usize [m, z, t2, t3]) ⦃ r =>
      ∃ c, r = .Ok c ∧ L.ScRep (S.challenge Bm (S.serialize M) (S.serialize Z) (S.serialize T2)
        (S.serialize T3)) c ⦄ := by
  have hnle := L.elementLen_le
  have hBl : Bm.length ≤ 67 := by have := hB.1; have := hB.2.2; simp at *; omega
  unfold high.oprf.voprf.challenge
  step as ⟨m', hm'⟩
  step as ⟨z', hz'⟩
  step as ⟨t2', ht2'⟩
  step as ⟨t3', ht3'⟩
  obtain rfl : m = m' := hm'.symm
  obtain rfl : z = z' := hz'.symm
  obtain rfl : t2 = t2' := ht2'.symm
  obtain rfl : t3 = t3' := ht3'.symm
  step with as_ref_spec _ _ hB as ⟨p1, hp1⟩
  step with encode_spec L M m hM as ⟨em, hem⟩
  step with encode_spec L Z z hZ as ⟨ez, hez⟩
  step with encode_spec L T2 t2 hT2 as ⟨et2, het2⟩
  step with encode_spec L T3 t3 hT3 as ⟨et3, het3⟩
  step with as_ref_spec _ _ hem as ⟨sm, hsm⟩
  step with as_ref_spec _ _ hez as ⟨sz, hsz⟩
  step with as_ref_spec _ _ het2 as ⟨st2, hst2⟩
  step with as_ref_spec _ _ het3 as ⟨st3, hst3⟩
  step as ⟨m2, hm2⟩
  step as ⟨z2, hz2⟩
  step as ⟨u2, hu2⟩
  step as ⟨v2, hv2⟩
  obtain rfl : sm = m2 := hm2.symm
  obtain rfl : sz = z2 := hz2.symm
  obtain rfl : st2 = u2 := hu2.symm
  obtain rfl : st3 = v2 := hv2.symm
  simp only [lift, bind_ok]
  step with len_prefix_spec as ⟨a1, ha1⟩
  step with len_prefix_spec as ⟨a2, ha2⟩
  step with len_prefix_spec as ⟨a3, ha3⟩
  step with len_prefix_spec as ⟨a4, ha4⟩
  step with len_prefix_spec as ⟨a5, ha5⟩
  have hlen : ∀ P, (S.serialize P).length = L.elementLen.val := L.serialize_len
  step with hash_to_scalar_spec L .Voprf as ⟨r, c, hr, hc⟩
  · simp [Array.val_to_slice, ha1, ha2, ha3, ha4, ha5, hp1, hsm, hsz, hst2, hst3, framed, Slice.length, hlen,
      i2osp2]
    omega
  refine ⟨c, hr, ?_⟩
  convert hc using 2
  simp [Array.val_to_slice, ha1, ha2, ha3, ha4, ha5, hp1, hsm, hsz, hst2, hst3, framed, Slice.length,
    Suite.challenge, modeByte]

end

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

/-- `GenerateProof` for the key `k`, representing `kn`, with public key `B`,
over the blinded elements `Cs`, sent and returned as their encodings, with
the nonce `r`: `[c, s]` encoded, unless `M` is the identity. -/
theorem prove_spec (L : Lawful inst S) (k : Sc) (kn : Nat) (hk : L.ScRep kn k)
    (pub : high.oprf.voprf.Public G H Sc E) (B : S.E) (hB : Holds pub.bytes (S.serialize B))
    (blinded : Slice E) (Cs : List S.E) (hC : List.Forall₂ L.Rep Cs blinded.val)
    (hCid : ∀ C ∈ Cs, ¬S.isIdentity C)
    (hcount : Cs.length ≤ 65536) (blindedBytes evaluatedBytes : Slice U8)
    (hbb : blindedBytes.val = (Cs.map S.serialize).flatten)
    (heb : evaluatedBytes.val = (Cs.map fun C => S.serialize (kn • C)).flatten)
    (r : Sc) (rn : Nat) (hr : L.ScRep rn r) :
    high.oprf.voprf.prove inst k pub blinded blindedBytes evaluatedBytes r ⦃ res =>
      let Css := Cs.map S.serialize
      let Dss := Cs.map fun C => S.serialize (kn • C)
      (S.isIdentity (S.composite (S.compositeWeights (S.serialize B) Css Dss) Cs) →
        res = .Err (.KeyRejected .SmallOrder)) ∧
      (¬S.isIdentity (S.composite (S.compositeWeights (S.serialize B) Css Dss) Cs) →
        ∃ proof, res = .Ok proof ∧
          Holds proof (S.serializeScalar (S.generateProof kn B Cs Css Dss rn).1 ++
            S.serializeScalar (S.generateProof kn B Cs Css Dss rn).2)) ⦄ := by
  have hn0 := L.elementLen_pos
  have hCl : Cs.length = blinded.val.length := hC.length_eq
  have hser : ∀ x ∈ Cs.map S.serialize, x.length = L.elementLen.val := by simp [L.serialize_len]
  have hser' : ∀ x ∈ Cs.map (fun C => S.serialize (kn • C)), x.length = L.elementLen.val := by
    simp [L.serialize_len]
  have hbbl : blindedBytes.length = Cs.length * L.elementLen.val := by
    simp only [Slice.length, hbb]; rw [flatten_length _ _ hser, List.length_map]
  have hebl : evaluatedBytes.length = Cs.length * L.elementLen.val := by
    simp only [Slice.length, heb]; rw [flatten_length _ _ hser', List.length_map]
  have hdiv : blindedBytes.length / L.elementLen.val = Cs.length := by
    rw [hbbl, Nat.mul_div_cancel _ hn0]
  unfold high.oprf.voprf.prove
  step with composite_weights_spec L pub (S.serialize B) hB blindedBytes evaluatedBytes (by rw [hbbl, hebl])
    (by rw [hbbl, Nat.mul_mod_left]) (by rw [hdiv]; exact hcount) as ⟨r1, ws, hr1, hF⟩
  subst hr1
  rw [hdiv, hbb, heb, ← List.length_map (f := S.serialize), chunks_flatten _ _ hser, List.length_map,
    ← List.length_map (f := fun C => S.serialize (kn • C)), chunks_flatten _ _ hser'] at hF
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref]
  have hwl : ws.val.length = blinded.val.length := by rw [← hF.length_eq, ← hCl]; simp [Suite.compositeWeights]
  have hy : publicSum.Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc))
      ⟨⟨blinded, 0⟩, ⟨Slice.from ws.val ws.property, 0⟩⟩ (blinded.val.zip ws.val) := by
    simpa using rind.yields_zip_slice blinded (Slice.from ws.val ws.property) (by simpa using hwl.symm) 0
  step with L.public_mul_sum (core.iter.traits.collect.IntoIterator.Blanket
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc)))
    _ _ rfl _ hy _ (forall₂_zip_zip hC hF) (zip_nid hCid) as ⟨o, ho1, ho2⟩
  rw [← composite_eq] at ho1 ho2
  by_cases hid : S.isIdentity (S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize)
      (Cs.map fun C => S.serialize (kn • C))) Cs)
  · rw [ho1 hid]
    simp [core.option.Option.ok_or, high.oprf.IDENTITY_ERROR,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, hid]
  · obtain ⟨m, rfl, hm⟩ := ho2 hid
    simp only [core.option.Option.ok_or, bind_ok]
    step with L.mul _ m kn k hm hid hk as ⟨z1, hz1⟩
    step with L.mul_base rn r hr as ⟨t2, ht2⟩
    step with L.mul _ m rn r hm hid hr as ⟨t3, ht3⟩
    step with challenge_spec L pub (S.serialize B) hB (L.serialize_len B) _ _ _ _ m z1 t2 t3 hm hz1 ht2 ht3
      as ⟨r3, c, hr3, hc⟩
    subst hr3
    simp only [bind_ok, low.ct.into_public]
    step with L.neg _ c hc as ⟨t, ht⟩
    step with L.mul_add _ _ _ t k r ht hk hr as ⟨sv, hsv⟩
    simp only [L.scalarLen_ok, bind_ok]
    have hsl := L.scalarLen_le
    step as ⟨i2, hi2⟩
    step with zeroed_spec as ⟨pf, hpf⟩
    step with as_mut_spec pf (by rw [hpf]; simp; omega) as ⟨s1, back, hs1l, hback⟩
    step as ⟨c0, s0, sback, h1, h2, _, _, hsback⟩
    step with L.scalar_to_bytes _ c c0 hc h1 as ⟨cb, hcb⟩
    step with L.scalar_to_bytes _ sv s0 hsv (by rw [h2, hs1l, hpf, hi2]; omega) as ⟨sb, hsb⟩
    refine ⟨fun h => absurd h hid, fun _ => ⟨_, rfl, ?_⟩⟩
    have hcbl : cb.length = L.scalarLen.val := by simp [Slice.length, hcb, L.serializeScalar_len]
    have hsbl : sb.length = L.scalarLen.val := by simp [Slice.length, hsb, L.serializeScalar_len]
    obtain ⟨hv, hl⟩ := hsback cb sb (by rw [hcbl]) (by rw [hsbl, hs1l, hpf, hi2]; omega)
    have h := hback (sback (cb, sb)) (by rw [hl, hs1l])
    rw [hv, hcb, hsb] at h
    simp only [Suite.generateProof]
    rw [← gen_s]
    exact h

/-- `VerifyProof` for the public key `B`, over the blinded elements `Cs` and
evaluated elements `Ds`, with their encodings, of the encoded proof:
whether it verifies, refusing a proof where `M`, `Z`, `t2`, or `t3` is the
identity, and one whose scalars do not decode. -/
theorem verify_spec (L : Lawful inst S) (pub : high.oprf.voprf.Public G H Sc E) (B : S.E)
    (hBe : L.Rep B pub.element) (hB : Holds pub.bytes (S.serialize B)) (hB0 : ¬S.isIdentity B)
    (blinded evaluated : Slice E) (Cs Ds : List S.E) (hC : List.Forall₂ L.Rep Cs blinded.val)
    (hD : List.Forall₂ L.Rep Ds evaluated.val) (hCid : ∀ C ∈ Cs, ¬S.isIdentity C)
    (hDid : ∀ D ∈ Ds, ¬S.isIdentity D) (hl : Cs.length = Ds.length) (hcount : Cs.length ≤ 65536)
    (blindedBytes evaluatedBytes : Slice U8)
    (hbb : blindedBytes.val = (Cs.map S.serialize).flatten)
    (heb : evaluatedBytes.val = (Ds.map S.serialize).flatten) (proof : Slice U8) :
    high.oprf.voprf.verify inst pub blinded blindedBytes evaluated evaluatedBytes proof ⦃ res =>
      let Css := Cs.map S.serialize
      let Dss := Ds.map S.serialize
      let w := S.compositeWeights (S.serialize B) Css Dss
      match (if proof.length = 2 * L.scalarLen.val then
          (S.deserializeScalar (proof.val.take L.scalarLen.val)).bind fun c =>
            (S.deserializeScalar (proof.val.drop L.scalarLen.val)).map fun s => (c, s)
        else none) with
      | none => res = .Err .BadSignature
      | some (c, s) =>
        (S.verifyProof B Cs Ds Css Dss c s ∧ ¬S.isIdentity (S.composite w Cs) ∧
          ¬S.isIdentity (S.composite w Ds) ∧ ¬S.isIdentity (s • S.generator + c • B) ∧
          ¬S.isIdentity (s • S.composite w Cs + c • S.composite w Ds) → res = .Ok ()) ∧
        (¬(S.verifyProof B Cs Ds Css Dss c s ∧ ¬S.isIdentity (S.composite w Cs) ∧
          ¬S.isIdentity (S.composite w Ds) ∧ ¬S.isIdentity (s • S.generator + c • B) ∧
          ¬S.isIdentity (s • S.composite w Cs + c • S.composite w Ds)) → res = .Err .BadSignature) ⦄ := by
  have hsl := L.scalarLen_le
  have hn0 := L.elementLen_pos
  have hCl : Cs.length = blinded.val.length := hC.length_eq
  have hDl : Ds.length = evaluated.val.length := hD.length_eq
  have hser : ∀ x ∈ Cs.map S.serialize, x.length = L.elementLen.val := by simp [L.serialize_len]
  have hser' : ∀ x ∈ Ds.map S.serialize, x.length = L.elementLen.val := by simp [L.serialize_len]
  have hbbl : blindedBytes.length = Cs.length * L.elementLen.val := by
    simp only [Slice.length, hbb]; rw [flatten_length _ _ hser, List.length_map]
  have hebl : evaluatedBytes.length = Cs.length * L.elementLen.val := by
    simp only [Slice.length, heb]; rw [flatten_length _ _ hser', List.length_map, hl]
  have hdiv : blindedBytes.length / L.elementLen.val = Cs.length := by
    rw [hbbl, Nat.mul_div_cancel _ hn0]
  unfold high.oprf.voprf.verify
  simp only [L.scalarLen_ok, bind_ok, core.slice.Slice.split_at_checked]
  by_cases hp1 : L.scalarLen.val ≤ proof.length
  · simp only [hp1, ↓reduceIte, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair]
    by_cases hp2 : proof.length = 2 * L.scalarLen.val
    · have hne : (Slice.len (Slice.from (proof.val.drop L.scalarLen.val)
          (by have := proof.property; simp only [List.length_drop]; omega)) != L.scalarLen) = false := by
        simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simp [Slice.length] at hp2 ⊢; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, if_pos hp2]
      step with L.scalar_from_bytes _ as ⟨oc, hoc⟩
      cases hdc : S.deserializeScalar (proof.val.take L.scalarLen.val) with
      | none =>
        simp [hdc] at hoc; subst hoc
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some c =>
        simp [hdc] at hoc; obtain ⟨cs, rfl, hcs⟩ := hoc
        simp only [bind_ok, Option.bind_some]
        step with L.scalar_from_bytes _ as ⟨os, hos⟩
        cases hds : S.deserializeScalar (proof.val.drop L.scalarLen.val) with
        | none =>
          simp [hds] at hos; subst hos
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | some sn =>
          simp [hds] at hos; obtain ⟨ss, rfl, hss⟩ := hos
          simp only [bind_ok, Option.map_some]
          step with composite_weights_spec L pub (S.serialize B) hB blindedBytes evaluatedBytes
            (by rw [hbbl, hebl]) (by rw [hbbl, Nat.mul_mod_left]) (by rw [hdiv]; exact hcount)
            as ⟨r3, ws, hr3, hF⟩
          subst hr3
          have hcw : chunks L.elementLen.val Cs.length (Cs.map S.serialize).flatten = Cs.map S.serialize := by
            simpa using chunks_flatten _ _ hser
          have hdw : chunks L.elementLen.val Cs.length (Ds.map S.serialize).flatten = Ds.map S.serialize := by
            rw [hl]; simpa using chunks_flatten _ _ hser'
          rw [hdiv, hbb, heb, hcw, hdw] at hF
          simp only [bind_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
            core.iter.traits.iterator.Iterator.zip.default,
            SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, alloc.vec.Vec.deref]
          have hwl : ws.val.length = Cs.length := by rw [← hF.length_eq]; simp [Suite.compositeWeights, hl]
          have hy1 : publicSum.Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
              (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc))
              ⟨⟨blinded, 0⟩, ⟨Slice.from ws.val ws.property, 0⟩⟩ (blinded.val.zip ws.val) := by
            simpa using rind.yields_zip_slice blinded (Slice.from ws.val ws.property) (by simp; omega) 0
          step with L.public_mul_sum (core.iter.traits.collect.IntoIterator.Blanket
            (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
              (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc)))
            _ _ rfl _ hy1 _ (forall₂_zip_zip hC hF) (zip_nid hCid) as ⟨o3, ho3a, ho3b⟩
          rw [← composite_eq] at ho3a ho3b
          by_cases hM : S.isIdentity (S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize)
              (Ds.map S.serialize)) Cs)
          · rw [ho3a hM]; simp [hM, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          · obtain ⟨m, rfl, hm⟩ := ho3b hM
            simp only [bind_ok]
            have hy2 : publicSum.Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
                (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc))
                ⟨⟨evaluated, 0⟩, ⟨Slice.from ws.val ws.property, 0⟩⟩ (evaluated.val.zip ws.val) := by
              simpa using rind.yields_zip_slice evaluated (Slice.from ws.val ws.property) (by simp; omega) 0
            step with L.public_mul_sum (core.iter.traits.collect.IntoIterator.Blanket
              (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
                (core.iter.traits.iterator.IteratorSliceIter E) (core.iter.traits.iterator.IteratorSliceIter Sc)))
              _ _ rfl _ hy2 _ (forall₂_zip_zip hD hF) (zip_nid hDid) as ⟨o4, ho4a, ho4b⟩
            rw [← composite_eq] at ho4a ho4b
            by_cases hZ : S.isIdentity (S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize)
                (Ds.map S.serialize)) Ds)
            · rw [ho4a hZ]; simp [hM, hZ, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            · obtain ⟨z, rfl, hz⟩ := ho4b hZ
              simp only [bind_ok]
              step with L.public_mul_base_add sn B pub.element c ss cs hBe hB0 hss hcs as ⟨o5, ho5a, ho5b⟩
              by_cases hT2 : S.isIdentity (sn • S.generator + c • B)
              · rw [ho5a hT2]; simp [hM, hZ, hT2, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              · obtain ⟨t2, rfl, ht2⟩ := ho5b hT2
                simp only [bind_ok]
                step with L.public_mul_sum (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (E × Sc) 2#usize)
                  (Array.make 2#usize [(m, ss), (z, cs)] (by simp)) _ (rind.array_into_iter _) _ (rind.yields_array _)
                  [(S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize) (Ds.map S.serialize)) Cs, sn),
                   (S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize) (Ds.map S.serialize)) Ds, c)]
                  (by exact List.Forall₂.cons ⟨hm, hss⟩ (List.Forall₂.cons ⟨hz, hcs⟩ List.Forall₂.nil))
                  (by
                    intro pn hpn
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpn
                    rcases hpn with rfl | rfl
                    · exact hM
                    · exact hZ)
                  as ⟨o6, ho6a, ho6b⟩
                simp only [List.foldl_cons, List.foldl_nil, add_zero] at ho6a ho6b
                rw [add_comm] at ho6a ho6b
                by_cases hT3 : S.isIdentity
                    (sn • S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize) (Ds.map S.serialize)) Cs +
                      c • S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize) (Ds.map S.serialize)) Ds)
                · rw [ho6a hT3]; simp [hM, hZ, hT2, hT3, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                · obtain ⟨t3, rfl, ht3⟩ := ho6b hT3
                  simp only [bind_ok]
                  step with challenge_spec L pub (S.serialize B) hB (L.serialize_len B) _ _ _ _ m z t2 t3 hm hz ht2 ht3
                    as ⟨r8, ex, hr8, hex⟩
                  subst hr8
                  simp only [bind_ok]
                  step with scalar_bytes_spec L _ ex hex as ⟨sbb, hsbb⟩
                  step with as_ref_spec _ _ hsbb as ⟨sv, hsv⟩
                  step with bytes_eq_spec as ⟨b1, hb1⟩
                  have hcser := L.deserializeScalar_serialize _ _ hdc
                  have key : b1 = true ↔ S.verifyProof B Cs Ds (Cs.map S.serialize) (Ds.map S.serialize) c sn := by
                    rw [hb1, hsv]
                    simp only [Suite.verifyProof, Slice.from_val]
                    rw [← hcser]
                    exact ⟨fun h => L.serializeScalar_inj _ _ (L.scRep_lt _ _ hex) (L.scRep_lt _ _ hcs) h,
                      fun h => by rw [h]⟩
                  by_cases hv : S.verifyProof B Cs Ds (Cs.map S.serialize) (Ds.map S.serialize) c sn
                  · simp only [key.mpr hv, ↓reduceIte, WP.spec_ok]
                    exact ⟨fun _ _ _ _ _ => trivial, fun hn => absurd ⟨hv, hM, hZ, hT2, hT3⟩ hn⟩
                  · have hb1f : b1 = false := by cases b1; rfl; exact absurd (key.mp rfl) hv
                    simp only [hb1f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    exact ⟨fun h => absurd h hv, fun _ => trivial⟩
    · have hne : (Slice.len (Slice.from (proof.val.drop L.scalarLen.val)
          (by have := proof.property; simp only [List.length_drop]; omega)) != L.scalarLen) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; apply hp2
        have := congrArg UScalar.val h; simp [Slice.length] at this hp1 ⊢; omega
      simp [hne, hp2]
  · have hp2 : ¬ proof.length = 2 * L.scalarLen.val := by omega
    simp [hp1, hp2, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end

section
variable {G H Sc E : Type} {inst : high.oprf.Group G H Sc E} {S : Suite}

/-! ## The VOPRF's server and client -/

theorem flatten_chunks (n : Nat) : ∀ k (l : List U8), l.length = k * n → (chunks n k l).flatten = l
  | 0, l, h => by simp only [Nat.zero_mul, List.length_eq_zero_iff] at h; subst h; rfl
  | k + 1, l, h => by
    simp only [chunks, List.flatten_cons]
    rw [flatten_chunks n k (l.drop n) (by simp only [List.length_drop, h, Nat.succ_mul]; omega),
      List.take_append_drop]

theorem mapM_serialize (L : Lawful inst S) : ∀ (l : List (List U8)) (Ps : List S.E),
    l.mapM S.deserialize = some Ps → Ps.map S.serialize = l
  | [], Ps, h => by simp at h; subst h; rfl
  | b :: l, Ps, h => by
    rw [List.mapM_cons] at h
    rcases hb : S.deserialize b with _ | P
    · simp [hb] at h
    · rcases hl : l.mapM S.deserialize with _ | Qs
      · simp [hb, hl] at h
      · simp only [hb, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        rw [List.map_cons, (L.deserialize_serialize b P hb).1, mapM_serialize L l Qs hl]

theorem mapM_nid (L : Lawful inst S) : ∀ (l : List (List U8)) (Ps : List S.E),
    l.mapM S.deserialize = some Ps → ∀ P ∈ Ps, ¬S.isIdentity P
  | [], Ps, h => by simp at h; subst h; simp
  | b :: l, Ps, h => by
    rw [List.mapM_cons] at h
    rcases hb : S.deserialize b with _ | P
    · simp [hb] at h
    · rcases hl : l.mapM S.deserialize with _ | Qs
      · simp [hb, hl] at h
      · simp only [hb, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact (L.deserialize_serialize b Q hb).2
        · exact mapM_nid L l Qs hl Q hQ

theorem mapM_length {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    rcases hfa : f a with _ | b
    · simp [hfa] at h
    · rcases hl : l.mapM f with _ | r'
      · simp [hfa, hl] at h
      · simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_length f l r' hl]

theorem extend_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply WP.spec_bind (List.clone_spec (clone := core.clone.Clone.clone core.clone.CloneU8) fun _ _ => rfl)
  rintro s' ⟨hs', -⟩
  exact (WP.spec_ok _).2 (by rw [alloc.vec.Vec.from_val, hs'])

theorem bytes_clone_spec {N : Usize} (b : high.oprf.Bytes N) :
    high.oprf.Bytes.Insts.CoreCloneClone.clone b ⦃ b' => b' = b ⦄ := by
  unfold high.oprf.Bytes.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU8 b.bytes (fun _ _ => rfl) as ⟨a, ha⟩
  subst ha
  simp [lift, core.clone.impls.CloneUsize.clone]

/-- `Public::of`: the public key `n G`, as an element and encoded, for a
private key `n` other than zero. -/
theorem public_of_spec (L : Lawful inst S) (k : Sc) (n : Nat) (hk : L.ScRep n k) (hn : n ≠ 0) :
    high.oprf.voprf.Public.of inst k ⦃ r => ∃ pub, r = .Ok pub ∧ L.Rep (n • S.generator) pub.element ∧
      Holds pub.bytes (S.serialize (n • S.generator)) ⦄ := by
  have hid := L.generator_nsmul n (by rw [Nat.mod_eq_of_lt (L.scRep_lt n k hk)]; exact hn)
  unfold high.oprf.voprf.Public.of
  step with L.mul_base n k hk as ⟨e, he⟩
  step with encode_spec L _ e he as ⟨b, hb⟩
  simp only [low.ct.into_public, bind_ok]
  step with as_ref_spec b _ hb as ⟨s, hs⟩
  step with L.public_representative _ e s he hs hid as ⟨r, e', hr, he'⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  exact ⟨_, rfl, he', hb⟩

/-- `blind_evaluate_with`'s loop: the encodings of the key's multiple of
each blinded element, appended to those before. -/
theorem blind_evaluate_with_loop_spec (L : Lawful inst S) (key : high.oprf.Key G H Sc E) (kn : Nat)
    (hk : L.ScRep kn key.k) (blinded : Slice E) (Cs : List S.E) (hC : List.Forall₂ L.Rep Cs blinded.val)
    (hCid : ∀ C ∈ Cs, ¬S.isIdentity C)
    (hcap : blinded.val.length * L.elementLen.val ≤ Usize.max) (i : Nat) (hi : i ≤ blinded.val.length)
    (encoded : alloc.vec.Vec U8) (he : encoded.val = ((Cs.take i).map fun C => S.serialize (kn • C)).flatten) :
    high.oprf.voprf.Key.blind_evaluate_with_loop inst ⟨blinded, i⟩ key encoded ⦃ r =>
      r.1 = key ∧ r.2.val = (Cs.map fun C => S.serialize (kn • C)).flatten ⦄ := by
  have hCl : Cs.length = blinded.val.length := hC.length_eq
  unfold high.oprf.voprf.Key.blind_evaluate_with_loop
  apply loop.spec_decr_nat (fun x => blinded.val.length - x.1.i)
    (fun x => x.1.slice = blinded ∧ x.1.i ≤ blinded.val.length ∧
      x.2.val = ((Cs.take x.1.i).map fun C => S.serialize (kn • C)).flatten)
  · rintro ⟨it, enc⟩ ⟨hsl, hil, henc⟩
    simp only at hsl hil henc ⊢
    subst hsl
    unfold high.oprf.voprf.Key.blind_evaluate_with_loop.body
    by_cases hlt : it.i < it.slice.val.length
    · rw [slice_next_some it hlt]
      simp only [bind_ok]
      have hrep := (List.forall₂_iff_get.mp hC).2 it.i (by omega) hlt
      simp only [List.get_eq_getElem] at hrep
      step with L.mul _ _ kn key.k hrep (hCid _ (List.getElem_mem ..)) hk as ⟨e', he'⟩
      step with encode_spec L _ e' he' as ⟨b, hb⟩
      simp only [low.ct.into_public, bind_ok]
      step with as_ref_spec b _ hb as ⟨s, hs⟩
      have hser : ∀ x ∈ (Cs.take it.i).map (fun C => S.serialize (kn • C)), x.length = L.elementLen.val := by
        intro x hx
        obtain ⟨C, -, rfl⟩ := List.mem_map.mp hx
        exact L.serialize_len _
      have hencl : enc.val.length = it.i * L.elementLen.val := by
        rw [henc, flatten_length _ _ hser, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
      have hsl : s.val.length = L.elementLen.val := by rw [hs, L.serialize_len]
      have hroom : enc.length + s.length ≤ Usize.max := by
        have : (it.i + 1) * L.elementLen.val ≤ it.slice.val.length * L.elementLen.val :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [alloc.vec.Vec.length, Slice.length, hencl, hsl]
        rw [Nat.succ_mul] at this
        omega
      step with extend_u8_spec enc s hroom as ⟨enc', henc'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [henc', henc, hs, List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatten_append]
      simp
    · rw [slice_next_none it (by omega)]
      simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
      refine ⟨trivial, ?_⟩
      rw [henc, show it.i = Cs.length by omega, List.take_length]
  · exact ⟨rfl, hi, he⟩

/-- `blind_evaluate_with`: `BlindEvaluate` over the batch of encoded blinded
elements, with the nonce `rn`. -/
theorem blind_evaluate_with_spec (L : Lawful inst S) (key : high.oprf.Key G H Sc E) (kn : Nat)
    (hk : L.ScRep kn key.k) (pub : high.oprf.voprf.Public G H Sc E) (B : S.E)
    (hB : Holds pub.bytes (S.serialize B)) (bytes : Slice U8) (r : Sc) (rn : Nat) (hr : L.ScRep rn r) :
    high.oprf.voprf.Key.blind_evaluate_with inst key pub bytes r ⦃ res =>
      if bytes.length = 0 ∨ bytes.length % L.elementLen.val ≠ 0 ∨
          65536 < bytes.length / L.elementLen.val then res = .Err .WrongLength
      else match S.blindEvaluateBatch kn B (chunks L.elementLen.val (bytes.length / L.elementLen.val) bytes.val)
          rn with
        | some (ev, proof) => ∃ e p, res = .Ok (e, p) ∧ e.val = ev.flatten ∧ Holds p proof
        | none => ∃ e, res = .Err e ⦄ := by
  have hn0 := L.elementLen_pos
  unfold high.oprf.voprf.Key.blind_evaluate_with
  step with decode_batch_spec L bytes as ⟨r1, hr1⟩
  by_cases hbad : bytes.length = 0 ∨ bytes.length % L.elementLen.val ≠ 0 ∨
      65536 < bytes.length / L.elementLen.val
  · simp only [if_pos hbad] at hr1 ⊢
    subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [if_neg hbad] at hr1 ⊢
    simp only [not_or, not_lt, ne_eq, not_not] at hbad
    obtain ⟨h0, hmod, hcnt⟩ := hbad
    unfold Suite.blindEvaluateBatch
    revert hr1
    rcases hd : (chunks L.elementLen.val (bytes.length / L.elementLen.val) bytes.val).mapM S.deserialize
      with _ | Cs
    · rintro ⟨kfe, rfl⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rintro ⟨es, rfl, hes⟩
      have hCl : Cs.length = bytes.length / L.elementLen.val := by
        rw [← chunks_length L.elementLen.val (bytes.length / L.elementLen.val) bytes.val]
        exact mapM_length _ _ _ hd
      have hbl : bytes.length = Cs.length * L.elementLen.val := by
        rw [hCl]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
      have hbb : bytes.val = (Cs.map S.serialize).flatten := by
        rw [mapM_serialize L _ _ hd, flatten_chunks _ _ _ (by rw [← hCl]; exact hbl)]
      have hesl : es.val.length = Cs.length := hes.length_eq.symm
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some,
        SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
      step with blind_evaluate_with_loop_spec L key kn hk (alloc.vec.Vec.deref es) Cs
        (by simpa [alloc.vec.Vec.deref] using hes) (mapM_nid L _ _ hd)
        (by have := bytes.property; simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hesl]
            simp only [Slice.length] at hbl; omega)
        0 (by omega) (alloc.vec.Vec.with_capacity U8 (Slice.len bytes))
        (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) as ⟨self1, enc1, hp1, hp2⟩
      subst self1
      step with prove_spec L key.k kn hk pub B hB (alloc.vec.Vec.deref es) Cs
        (by simpa [alloc.vec.Vec.deref] using hes) (mapM_nid L _ _ hd) (by omega) bytes
        (alloc.vec.Vec.deref enc1) hbb (by simpa [alloc.vec.Vec.deref] using hp2) r rn hr as ⟨res, hres1, hres2⟩
      by_cases hM : S.isIdentity (S.composite (S.compositeWeights (S.serialize B) (Cs.map S.serialize)
          (Cs.map fun C => S.serialize (kn • C))) Cs)
      · rw [hres1 hM]
        simp [hM, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · obtain ⟨proof, rfl, hproof⟩ := hres2 hM
        simp only [hM, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        exact ⟨enc1, proof, rfl, hp2, hproof⟩

/-- A VOPRF client's state holds the blind `b`, not zero, and has hashed the
input's length and the input; it keeps the blinded element `C` as an element
and encoded. -/
def VHolds (L : Lawful inst S) (vs : high.oprf.voprf.VerifiableState G H Sc E) (input : List U8) (b : Nat)
    (C : S.E) : Prop :=
  L.ScRep b vs.state.blind ∧ b ≠ 0 ∧ L.Absorbed (framed input) vs.state.hash ∧ input.length ≤ 65534 ∧
    L.Rep C vs.blinded ∧ Holds vs.encoded (S.serialize C) ∧ ¬S.isIdentity C

/-- `VerifiableState::new`: `Blind(input)` in the VOPRF mode, with the
blind `b`. -/
theorem verifiable_state_new_spec (L : Lawful inst S) (input : Slice U8) (blind : Sc) (b : Nat)
    (hb : L.ScRep b blind) (hb0 : b ≠ 0) :
    high.oprf.voprf.VerifiableState.new inst input blind ⦃ r =>
      if input.length ≤ 65534 then
        match S.blind (modeByte .Voprf) input.val b with
        | some P => ∃ vs enc, r = .Ok (vs, enc) ∧ VHolds L vs input.val b P ∧ Holds enc (S.serialize P)
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.voprf.VerifiableState.new
  step with blind_spec L .Voprf input blind b hb as ⟨r1, hr1⟩
  by_cases hi : input.length ≤ 65534
  · simp only [hi, ↓reduceIte] at hr1 ⊢
    revert hr1
    unfold Suite.blind
    by_cases hX : S.isIdentity (S.hashToGroup input.val (S.hashToGroupDst (modeByte .Voprf)))
    · simp only [hX, ↓reduceIte]
      intro hr1
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only [hX, ↓reduceIte]
      rintro ⟨st, e, enc, rfl, he, henc, hbl, hab⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
      step with as_ref_spec enc _ henc as ⟨s, hs⟩
      have hnid := L.hashToGroup_nsmul b _ _ hX (by rw [Nat.mod_eq_of_lt (L.scRep_lt b blind hb)]; exact hb0)
      step with L.public_representative _ e s he hs hnid as ⟨r, e', hr, he'⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with bytes_clone_spec enc as ⟨enc', henc'⟩
      subst henc'
      exact ⟨_, enc', rfl, ⟨hbl ▸ hb, hb0, hab, hi, he', henc, hnid⟩, henc⟩
  · simp only [hi, ↓reduceIte] at hr1 ⊢
    subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `of_suite`, for blinds all of the suite. -/
theorem of_suite_spec
    (pk : high.oprf.Pick high.oprf.voprf.BlindInner (high.oprf.voprf.VerifiableState G H Sc E))
    (blinds : Slice high.oprf.voprf.Blind) (states : List (high.oprf.voprf.VerifiableState G H Sc E))
    (hpick : List.Forall₂ (fun bl st => pk.pick bl = ok (some st)) blinds.val states) :
    high.oprf.voprf.of_suite inst pk blinds ⦃ b => b = true ⦄ := by
  unfold high.oprf.voprf.of_suite
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  unfold high.oprf.voprf.of_suite_loop
  apply loop.spec_decr_nat (fun it => blinds.val.length - it.i)
    (fun it => it.slice = blinds ∧ it.i ≤ blinds.val.length)
  · rintro it ⟨hs, hil⟩
    subst hs
    unfold high.oprf.voprf.of_suite_loop.body
    by_cases hlt : it.i < it.slice.val.length
    · rw [slice_next_some it hlt]
      simp only [bind_ok]
      have hp := (List.forall₂_iff_get.mp hpick).2 it.i hlt (by have := hpick.length_eq; omega)
      simp only [List.get_eq_getElem] at hp
      simp only [uncurry_apply_pair]
      rw [hp]
      have hsi : it.i < states.length := by have := hpick.length_eq; omega
      have hn : core.option.Option.is_none (some states[it.i]) = false := rfl
      simp only [bind_ok, hn, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨⟨trivial, by omega⟩, by omega⟩
    · rw [slice_next_none it (by omega)]
      simp
  · exact ⟨rfl, Nat.zero_le _⟩

/-- `finalize_batch`'s first loop: each blind's blinded element and its
encoding, for blinds all of the suite. -/
theorem finalize_batch_loop0_spec (L : Lawful inst S)
    (pk : high.oprf.Pick high.oprf.voprf.BlindInner (high.oprf.voprf.VerifiableState G H Sc E))
    (blinds : Slice high.oprf.voprf.Blind) (states : List (high.oprf.voprf.VerifiableState G H Sc E))
    (hpick : List.Forall₂ (fun bl st => pk.pick bl = ok (some st)) blinds.val states) (C : List S.E)
    (hC : List.Forall₂ (fun st P => L.Rep P st.blinded ∧ Holds st.encoded (S.serialize P)) states C)
    (hcap : blinds.val.length * L.elementLen.val ≤ Usize.max) (i : Nat) (hi : i ≤ blinds.val.length)
    (bl : alloc.vec.Vec E) (bb : alloc.vec.Vec U8) (hbl : bl.val = (states.take i).map (·.blinded))
    (hbb : bb.val = ((C.take i).map S.serialize).flatten) :
    high.oprf.voprf.finalize_batch_loop0 pk ⟨blinds, i⟩ bl bb ⦃ r =>
      r.1.val = states.map (·.blinded) ∧ r.2.val = (C.map S.serialize).flatten ⦄ := by
  have hsl : states.length = blinds.val.length := hpick.length_eq.symm
  have hCl : C.length = states.length := hC.length_eq.symm
  unfold high.oprf.voprf.finalize_batch_loop0
  apply loop.spec_decr_nat (fun x => blinds.val.length - x.1.i)
    (fun x => x.1.slice = blinds ∧ x.1.i ≤ blinds.val.length ∧
      x.2.1.val = (states.take x.1.i).map (·.blinded) ∧ x.2.2.val = ((C.take x.1.i).map S.serialize).flatten)
  · rintro ⟨it, bl1, bb1⟩ ⟨hs, hil, hbl1, hbb1⟩
    simp only at hs hil hbl1 hbb1 ⊢
    subst hs
    unfold high.oprf.voprf.finalize_batch_loop0.body
    by_cases hlt : it.i < it.slice.val.length
    · rw [slice_next_some it hlt]
      simp only [bind_ok, uncurry_apply_pair]
      have hp := (List.forall₂_iff_get.mp hpick).2 it.i hlt (by omega)
      have hc := (List.forall₂_iff_get.mp hC).2 it.i (by omega) (by omega)
      simp only [List.get_eq_getElem] at hp hc
      rw [hp]
      simp only [bind_ok]
      have hser : ∀ x ∈ (C.take it.i).map S.serialize, x.length = L.elementLen.val := by
        intro x hx
        obtain ⟨P, -, rfl⟩ := List.mem_map.mp hx
        exact L.serialize_len _
      have hbbl : bb1.val.length = it.i * L.elementLen.val := by
        rw [hbb1, flatten_length _ _ hser, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
      have hbll : bl1.val.length = it.i := by
        rw [hbl1, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
      step with alloc.vec.Vec.push_spec bl1 _ (by have := it.slice.property; omega)
        as ⟨bl2, hbl2⟩
      step with as_ref_spec _ _ hc.2 as ⟨s, hs⟩
      have hroom : bb1.length + s.length ≤ Usize.max := by
        have : (it.i + 1) * L.elementLen.val ≤ it.slice.val.length * L.elementLen.val :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [alloc.vec.Vec.length, Slice.length, hbbl, hs, L.serialize_len]
        rw [Nat.succ_mul] at this
        omega
      step with extend_u8_spec bb1 s hroom as ⟨bb2, hbb2⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hbl2, hbl1, List.take_succ_eq_append_getElem (by omega), List.map_append]
        simp
      · rw [hbb2, hbb1, hs, List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatten_append]
        simp
    · rw [slice_next_none it (by omega)]
      simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
      have hie : it.i = states.length := by omega
      refine ⟨?_, ?_⟩
      · rw [hbl1, hie, List.take_length]
      · rw [hbb1, hie, ← hCl, List.take_length]
  · exact ⟨rfl, hi, hbl, hbb⟩

/-- `finalize_batch`'s second loop: `Finalize` of each blind with its
evaluated element. -/
theorem finalize_batch_loop1_spec (L : Lawful inst S)
    (pk : high.oprf.Pick high.oprf.voprf.BlindInner (high.oprf.voprf.VerifiableState G H Sc E))
    (blinds : Slice high.oprf.voprf.Blind) (states : List (high.oprf.voprf.VerifiableState G H Sc E))
    (hpick : List.Forall₂ (fun bl st => pk.pick bl = ok (some st)) blinds.val states)
    (reqs : List (List U8 × Nat))
    (hst : List.Forall₂ (fun st (x : List U8 × Nat) => L.ScRep x.2 st.state.blind ∧ x.2 ≠ 0 ∧
      L.Absorbed (framed x.1) st.state.hash ∧ x.1.length ≤ 65534) states reqs)
    (ev : Slice E) (D : List S.E) (hD : List.Forall₂ L.Rep D ev.val) (hDid : ∀ d ∈ D, ¬S.isIdentity d)
    (hDl : D.length = states.length)
    (i : Nat) (hi : i ≤ states.length) (out : alloc.vec.Vec high.oprf.Output)
    (hout : List.Forall₂ (fun o l => Holds o l) out.val
      (((reqs.zip D).map fun x => S.finalize x.1.1 x.1.2 x.2).take i)) :
    high.oprf.voprf.finalize_batch_loop1 inst pk ⟨⟨blinds, i⟩, ⟨ev, i⟩⟩ out ⦃ r =>
      List.Forall₂ (fun o l => Holds o l) r.val ((reqs.zip D).map fun x => S.finalize x.1.1 x.1.2 x.2) ⦄ := by
  have hsl : states.length = blinds.val.length := hpick.length_eq.symm
  have hrl : reqs.length = states.length := hst.length_eq.symm
  have hevl : ev.val.length = states.length := by rw [← hD.length_eq, hDl]
  unfold high.oprf.voprf.finalize_batch_loop1
  apply loop.spec_decr_nat (fun x => states.length - x.1.fst.i)
    (fun x => x.1.fst.slice = blinds ∧ x.1.snd.slice = ev ∧ x.1.snd.i = x.1.fst.i ∧ x.1.fst.i ≤ states.length ∧
      List.Forall₂ (fun o l => Holds o l) x.2.val
        (((reqs.zip D).map fun x => S.finalize x.1.1 x.1.2 x.2).take x.1.fst.i))
  · rintro ⟨⟨⟨sa, j⟩, ⟨sb, j'⟩⟩, out1⟩ ⟨h1, h2, h3, hj, hout1⟩
    simp only at h1 h2 h3 hj hout1 ⊢
    subst sa sb j'
    unfold high.oprf.voprf.finalize_batch_loop1.body
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next]
    by_cases hlt : j < states.length
    · rw [slice_next_some ⟨blinds, j⟩ (by simp only; omega), bind_ok,
        slice_next_some ⟨ev, j⟩ (by simp only; omega)]
      simp only [bind_ok, uncurry_apply_pair]
      have hp := (List.forall₂_iff_get.mp hpick).2 j (by omega) (by omega)
      have hs := (List.forall₂_iff_get.mp hst).2 j (by omega) (by omega)
      have hd := (List.forall₂_iff_get.mp hD).2 j (by omega) (by omega)
      simp only [List.get_eq_getElem] at hp hs hd
      rw [hp]
      simp only [bind_ok]
      obtain ⟨hb, hb0, ha, hin⟩ := hs
      step with finalize_spec L _ _ _ hb hb0 ha hin _ _ hd (hDid _ (List.getElem_mem ..)) as ⟨o, ho⟩
      step with alloc.vec.Vec.push_spec out1 o (by
        have := blinds.property; have := hout1.length_eq
        simp only [List.length_take, List.length_map, List.length_zip] at this; omega) as ⟨out2, hout2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hout2, List.take_succ_eq_append_getElem (by simp; omega)]
      exact List.rel_append hout1 (List.Forall₂.cons (by simpa using ho) List.Forall₂.nil)
    · rw [slice_next_none ⟨blinds, j⟩ (by simp only; omega), bind_ok]
      simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
      have hje : j = states.length := by omega
      rw [hje, List.take_of_length_le (by simp; omega)] at hout1
      exact hout1
  · exact ⟨rfl, rfl, rfl, hi, hout⟩

/-- `finalize_batch`, for blinds all of the suite, each holding a request's
input and blind and its blinded element, whose encodings fit in memory:
`Finalize` over the batch, of the encoded evaluated elements and the encoded
proof. -/
theorem finalize_batch_spec (L : Lawful inst S)
    (pk : high.oprf.Pick high.oprf.voprf.BlindInner (high.oprf.voprf.VerifiableState G H Sc E))
    (blinds : Slice high.oprf.voprf.Blind) (states : List (high.oprf.voprf.VerifiableState G H Sc E))
    (hpick : List.Forall₂ (fun bl st => pk.pick bl = ok (some st)) blinds.val states)
    (reqs : List ((List U8 × Nat) × S.E))
    (hst : List.Forall₂ (fun st (x : (List U8 × Nat) × S.E) => VHolds L st x.1.1 x.1.2 x.2) states reqs)
    (hcap : blinds.val.length * L.elementLen.val ≤ Usize.max)
    (pub : high.oprf.voprf.Public G H Sc E) (B : S.E) (hBe : L.Rep B pub.element)
    (hB : Holds pub.bytes (S.serialize B)) (hB0 : ¬S.isIdentity B) (evaluated proof : Slice U8) :
    high.oprf.voprf.finalize_batch inst pk blinds evaluated proof pub ⦃ r =>
      match (if evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
          proof.length = 2 * L.scalarLen.val then
          (S.deserializeScalar (proof.val.take L.scalarLen.val)).bind fun c =>
          (S.deserializeScalar (proof.val.drop L.scalarLen.val)).bind fun s =>
          S.finalizeBatch B (reqs.map (·.1)) (reqs.map (·.2)) (chunks L.elementLen.val reqs.length evaluated.val) c s
        else none) with
      | some outs => ∃ v, r = .Ok v ∧ List.Forall₂ (fun o l => Holds o l) v.val outs
      | none => ∃ e, r = .Err e ⦄ := by
  have hn0 := L.elementLen_pos
  have hsl : states.length = blinds.val.length := hpick.length_eq.symm
  have hrl : reqs.length = states.length := hst.length_eq.symm
  have hC : List.Forall₂ (fun st P => L.Rep P st.blinded ∧ Holds st.encoded (S.serialize P)) states
      (reqs.map (·.2)) :=
    List.forall₂_map_right_iff.mpr (hst.imp fun _ _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  have hreq : List.Forall₂ (fun st (x : List U8 × Nat) => L.ScRep x.2 st.state.blind ∧ x.2 ≠ 0 ∧
      L.Absorbed (framed x.1) st.state.hash ∧ x.1.length ≤ 65534) states (reqs.map (·.1)) :=
    List.forall₂_map_right_iff.mpr (hst.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hCrep : List.Forall₂ L.Rep (reqs.map (·.2)) (states.map (·.blinded)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr (hst.flip.imp fun _ _ h => h.2.2.2.2.1))
  generalize hsp : (if evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧
      reqs.length ≤ 65536 ∧ proof.length = 2 * L.scalarLen.val then
      (S.deserializeScalar (proof.val.take L.scalarLen.val)).bind fun c =>
      (S.deserializeScalar (proof.val.drop L.scalarLen.val)).bind fun s =>
      S.finalizeBatch B (reqs.map (·.1)) (reqs.map (·.2)) (chunks L.elementLen.val reqs.length evaluated.val) c s
    else none) = sp
  unfold high.oprf.voprf.finalize_batch
  step with of_suite_spec pk blinds states hpick as ⟨b, hb⟩
  subst hb
  simp only [↓reduceIte]
  unfold high.oprf.voprf.MAX_BATCH
  step as ⟨mb, hmb⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hmbv : mb.val = 65536 := by
    rw [hmb, Usize.size_def, Usize.numBits_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  by_cases hmax : 65536 < blinds.val.length
  · have hnc : ¬(evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
        proof.length = 2 * L.scalarLen.val) := fun h => by omega
    rw [ite_eq_right hnc] at hsp
    subst hsp
    have hgt : Slice.len blinds > mb := by scalar_tac
    simp [hgt]
  have hle : ¬(Slice.len blinds > mb) := by scalar_tac
  simp only [hle, ↓reduceIte, L.elementLen_ok, bind_ok]
  have hmul := Usize.checked_mul_bv_spec (Slice.len blinds) L.elementLen
  by_cases hlen : evaluated.length = reqs.length * L.elementLen.val
  · have ho : Usize.checked_mul (Slice.len blinds) L.elementLen = some (Slice.len evaluated) := by
      revert hmul
      rcases Usize.checked_mul (Slice.len blinds) L.elementLen with _ | z
      · intro h
        have := evaluated.property
        simp only [Slice.len_val, Slice.length] at h hlen
        rw [← hsl, ← hrl] at h
        omega
      · rintro ⟨-, hz, -⟩
        congr 1
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length] at hz hlen ⊢
        rw [hz, hlen, hrl, hsl]
    simp only [lift, ho, bind_ok, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, core.cmp.impls.PartialEqUsize.eq,
      decide_true]
    simp only [bind_tc_ok, not_true_eq_false, decide_false, bind_ok]
    rw [show ∀ {α : Type} (t e : α) (d : Decidable (false = true)), @ite α (false = true) d t e = e from
      fun t e d => @if_neg _ d Bool.false_ne_true _ t e]
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    step with finalize_batch_loop0_spec L pk blinds states hpick (reqs.map (·.2)) hC hcap 0 (by omega)
      (alloc.vec.Vec.with_capacity E (Slice.len blinds)) (alloc.vec.Vec.with_capacity U8 (Slice.len evaluated))
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) as ⟨bl1, bb1, hp1, hp2⟩
    step with decode_batch_spec L evaluated as ⟨r1, hr1⟩
    have hdiv : evaluated.length / L.elementLen.val = reqs.length := by rw [hlen, Nat.mul_div_cancel _ hn0]
    rw [hdiv] at hr1
    by_cases hbad : reqs.length = 0 ∨ 65536 < reqs.length
    · have hb' : evaluated.length = 0 ∨ evaluated.length % L.elementLen.val ≠ 0 ∨ 65536 < reqs.length := by
        rcases hbad with h | h
        · left; rw [hlen, h, Nat.zero_mul]
        · right; right; exact h
      rw [if_pos hb'] at hr1
      subst hr1
      have hnc : ¬(evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
          proof.length = 2 * L.scalarLen.val) := by omega
      rw [if_neg hnc] at hsp
      subst hsp
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · have hb' : ¬(evaluated.length = 0 ∨ evaluated.length % L.elementLen.val ≠ 0 ∨ 65536 < reqs.length) := by
        have hpos : 0 < reqs.length * L.elementLen.val := Nat.mul_pos (by omega) hn0
        rw [hlen, Nat.mul_mod_left]; omega
      rw [if_neg hb'] at hr1
      revert hr1
      rcases hd : (chunks L.elementLen.val reqs.length evaluated.val).mapM S.deserialize with _ | D
      · rintro ⟨kfe, rfl⟩
        have hnone : sp = none := by
          rw [← hsp]
          split_ifs
          · simp only [Suite.finalizeBatch, hd, Option.bind_none]
            cases S.deserializeScalar (proof.val.take L.scalarLen.val) <;>
              cases S.deserializeScalar (proof.val.drop L.scalarLen.val) <;> rfl
          · rfl
        subst hnone
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rintro ⟨es, rfl, hes⟩
        have hDl : D.length = reqs.length := by rw [mapM_length _ _ _ hd, chunks_length]
        have hDs : D.map S.serialize = chunks L.elementLen.val reqs.length evaluated.val := mapM_serialize L _ _ hd
        have heb : evaluated.val = (D.map S.serialize).flatten := by
          rw [hDs, flatten_chunks _ _ _ (by simpa [Slice.length] using hlen)]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with verify_spec L pub B hBe hB hB0 (alloc.vec.Vec.deref bl1) (alloc.vec.Vec.deref es) (reqs.map (·.2))
          D (by simpa [alloc.vec.Vec.deref, hp1] using hCrep) (by simpa [alloc.vec.Vec.deref] using hes)
          (by
            intro C hC
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hC
            exact forall_of_forall₂_left hst.flip (fun x st h => h.2.2.2.2.2.2) x hx)
          (mapM_nid L _ _ hd) (by simp [hDl]) (by simp; omega) (alloc.vec.Vec.deref bb1) evaluated
          (by simpa [alloc.vec.Vec.deref] using hp2) heb proof as ⟨r2, hr2⟩
        rw [hDs] at hr2
        by_cases hp : proof.length = 2 * L.scalarLen.val
        · rw [if_pos hp] at hr2
          have hcond : evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧
              reqs.length ≤ 65536 ∧ proof.length = 2 * L.scalarLen.val := ⟨hlen, by omega, by omega, hp⟩
          rw [if_pos hcond] at hsp
          rcases hc : S.deserializeScalar (proof.val.take L.scalarLen.val) with _ | c
          · rw [hc] at hsp hr2
            simp only [Option.bind_none] at hsp hr2
            subst hsp hr2
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          · rcases hs : S.deserializeScalar (proof.val.drop L.scalarLen.val) with _ | s
            · rw [hc, hs] at hsp hr2
              simp only [Option.bind_some, Option.bind_none, Option.map_none] at hsp hr2
              subst hsp hr2
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            · rw [hc, hs] at hsp hr2
              simp only [Option.bind_some, Option.map_some] at hsp hr2
              unfold Suite.finalizeBatch at hsp
              rw [hd, Option.bind_some] at hsp
              by_cases hV : S.verifyProof B (reqs.map (·.2)) D ((reqs.map (·.2)).map S.serialize)
                  (chunks L.elementLen.val reqs.length evaluated.val) c s ∧
                ¬S.isIdentity (S.composite (S.compositeWeights (S.serialize B) ((reqs.map (·.2)).map S.serialize)
                  (chunks L.elementLen.val reqs.length evaluated.val)) (reqs.map (·.2))) ∧
                ¬S.isIdentity (S.composite (S.compositeWeights (S.serialize B) ((reqs.map (·.2)).map S.serialize)
                  (chunks L.elementLen.val reqs.length evaluated.val)) D) ∧
                ¬S.isIdentity (s • S.generator + c • B) ∧
                ¬S.isIdentity (s • S.composite (S.compositeWeights (S.serialize B) ((reqs.map (·.2)).map S.serialize)
                  (chunks L.elementLen.val reqs.length evaluated.val)) (reqs.map (·.2)) +
                  c • S.composite (S.compositeWeights (S.serialize B) ((reqs.map (·.2)).map S.serialize)
                  (chunks L.elementLen.val reqs.length evaluated.val)) D)
              · rw [if_pos hV] at hsp
                subst hsp
                rw [hr2.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2]
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.iter,
                  core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
                  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
                apply WP.spec_bind (finalize_batch_loop1_spec L pk blinds states hpick (reqs.map (·.1)) hreq
                  (alloc.vec.Vec.deref es) D (by simpa [alloc.vec.Vec.deref] using hes) (mapM_nid L _ _ hd) (by omega)
                  0 (by omega)
                  (alloc.vec.Vec.with_capacity high.oprf.Output (Slice.len blinds))
                  (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]))
                intro outs houts
                simp only [WP.spec_ok]
                exact ⟨outs, rfl, houts⟩
              · rw [if_neg hV] at hsp
                subst hsp
                rw [hr2.2 hV]
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rw [if_neg hp] at hr2
          have hnc : ¬(evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧
              reqs.length ≤ 65536 ∧ proof.length = 2 * L.scalarLen.val) := fun h => hp h.2.2.2
          rw [if_neg hnc] at hsp
          subst hsp hr2
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have ho : Usize.checked_mul (Slice.len blinds) L.elementLen ≠ some (Slice.len evaluated) := by
      intro h
      rw [h] at hmul
      obtain ⟨-, hz, -⟩ := hmul
      simp only [Slice.len_val, Slice.length] at hz hlen
      rw [← hsl, ← hrl] at hz
      exact hlen hz
    have hnc : ¬(evaluated.length = reqs.length * L.elementLen.val ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
        proof.length = 2 * L.scalarLen.val) := fun h => hlen h.1
    rw [if_neg hnc] at hsp
    subst hsp
    revert ho
    rcases Usize.checked_mul (Slice.len blinds) L.elementLen with _ | z
    · intro _
      simp [lift, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    · intro hz
      have hz' : z ≠ Slice.len evaluated := fun h => hz (by rw [h])
      simp [lift, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, core.cmp.impls.PartialEqUsize.eq, hz']

end

end rind.x86_64.Oprf
