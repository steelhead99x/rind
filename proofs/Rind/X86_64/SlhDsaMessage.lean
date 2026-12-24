module
public import Rind.X86_64.SlhDsaHash
public import Rind.X86_64.SlhDsaDigits
import Rind.Bytes
import Rind.Sha2Lemmas
@[expose] public section

/-! SLH-DSA's message digest, `mid::slhdsa::hash_message`, against FIPS 205's
`H_msg` (section 11) and the FORS message and tree and leaf indices that
algorithms 19 and 20 read from it, and its randomiser, `mid::slhdsa::prf_msg`,
against `PRF_msg`. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaMessage

open rind.x86_64.slhdsa

open mid.slhdsa SlhDsaHash SlhDsaDigits

/-! ## SHA-2 of parts -/

private theorem len_parts (parts : Slice (Slice U8)) : (Slice.len parts).val = parts.length := by
  simp [Slice.len, Slice.length]

/-- `sha256_update` hashes the parts from `i` in turn. -/
theorem sha256_update_spec (hb : Sha256Blocks) (parts : Slice (Slice U8)) (d : Nat)
    /- armv7: (h32 : ∀ s ∈ parts.val, s.length < 2 ^ 32) -/ :
    ∀ (ctx : mid.sha2.Sha256Context) (p : List U8) (i : Usize),
      parts.length - i.val = d → i.val ≤ parts.length → Sha256Ctx p ctx →
      p.length + ((parts.val.drop i.val).flatMap (·.val)).length ≤ maxInput →
      mid.slhdsa.sha256_update ctx parts i ⦃ c =>
        Sha256Ctx (p ++ (parts.val.drop i.val).flatMap (·.val)) c ⦄ := by
  induction d with
  | zero =>
    intro ctx p i hd hi hc _
    unfold mid.slhdsa.sha256_update
    have hge : ¬ i < Slice.len parts := by
      intro hlt
      have := (UScalar.lt_equiv i (Slice.len parts)).mp hlt
      rw [len_parts] at this
      omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le (by simp only [Slice.length] at hd hi ⊢; omega)]
    simpa using hc
  | succ d ih =>
    intro ctx p i hd hi hc hl
    have hlt : i.val < parts.length := by omega
    unfold mid.slhdsa.sha256_update
    have hlt' : i < Slice.len parts :=
      (UScalar.lt_equiv i (Slice.len parts)).mpr (by rw [len_parts]; omega)
    simp only [hlt', ↓reduceIte]
    step as ⟨s, hs⟩
    have hdrop : parts.val.drop i.val = s :: parts.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt)]
      congr 1
      rw [hs]
    rw [hdrop, List.flatMap_cons, List.length_append] at hl
    step with sha256_ctx_update_spec hb p ctx s hc /- armv7: (h32 s (by rw [hs]; exact List.getElem_mem _)) -/
      (by have : s.length = s.val.length := rfl; omega) as ⟨c1, hc1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (ih c1 _ i2 (by omega) (by omega) hc1
      (by rw [hi2, List.length_append]; omega))
    intro c h'
    rw [hdrop, List.flatMap_cons, ← List.append_assoc]
    rw [hi2] at h'
    exact h'

/-- `sha512_update` hashes the parts from `i` in turn. -/
theorem sha512_update_spec (h512 : RunsSha512) (parts : Slice (Slice U8)) (d : Nat)
    /- armv7: (h32 : ∀ s ∈ parts.val, s.length < 2 ^ 32) -/ :
    ∀ (ctx : mid.sha2.Sha512Context) (p : List U8) (i : Usize),
      parts.length - i.val = d → i.val ≤ parts.length → Hashed rind.spec.sha512Iv ctx p →
      p.length + ((parts.val.drop i.val).flatMap (·.val)).length < 2 ^ 64 →
      mid.slhdsa.sha512_update ctx parts i ⦃ c =>
        Hashed rind.spec.sha512Iv c (p ++ (parts.val.drop i.val).flatMap (·.val)) ⦄ := by
  induction d with
  | zero =>
    intro ctx p i hd hi hc _
    unfold mid.slhdsa.sha512_update
    have hge : ¬ i < Slice.len parts := by
      intro hlt
      have := (UScalar.lt_equiv i (Slice.len parts)).mp hlt
      rw [len_parts] at this
      omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le (by simp only [Slice.length] at hd hi ⊢; omega)]
    simpa using hc
  | succ d ih =>
    intro ctx p i hd hi hc hl
    have hlt : i.val < parts.length := by omega
    unfold mid.slhdsa.sha512_update
    have hlt' : i < Slice.len parts :=
      (UScalar.lt_equiv i (Slice.len parts)).mpr (by rw [len_parts]; omega)
    simp only [hlt', ↓reduceIte]
    step as ⟨s, hs⟩
    have hdrop : parts.val.drop i.val = s :: parts.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt)]
      congr 1
      rw [hs]
    rw [hdrop, List.flatMap_cons, List.length_append] at hl
    step with context_update_spec h512 rind.spec.sha512Iv ctx p s hc
      (by have : s.length = s.val.length := rfl; omega) /- armv7: (h32 s (by rw [hs]; exact List.getElem_mem _)) -/ as ⟨c1, hc1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (ih c1 _ i2 (by omega) (by omega) hc1
      (by rw [hi2, List.length_append]; omega))
    intro c h'
    rw [hdrop, List.flatMap_cons, ← List.append_assoc]
    rw [hi2] at h'
    exact h'

private theorem sha256_ctx_new_spec : mid.sha2.Sha256Context.new ⦃ c => Sha256Ctx [] c ⦄ := by
  unfold mid.sha2.Sha256Context.new
  step with sha256_new_spec as ⟨s, hs⟩
  exact sha256_resume_spec [] s hs

private theorem sha512_ctx_new_spec :
    mid.sha2.Sha512Context.new ⦃ c => Hashed rind.spec.sha512Iv c [] ⦄ := by
  unfold mid.sha2.Sha512Context.new
  step with sha512_initial_spec as ⟨st, hh, hn⟩
  exact resume_spec _ st hh hn

/-- The first `s.length` bytes after copying `s` to the front of `r`. -/
private theorem take_copy (r s : List U8) (hs : s.length ≤ r.length) :
    (bv (r.setSlice! 0 s)).take s.length = bv s := by
  have := rind.spec.take_setSlice! r s 0 (by omega)
  rw [Nat.zero_add] at this
  rw [bv, ← List.map_take, this]
  simp [bv]

/-- `sha2`'s hash: SHA-256 for `n < 24`, else SHA-512. -/
def sha2Hash (n : Nat) (M : List Byte) : List Byte :=
  if n < 24 then rind.spec.sha256.hash M else rind.spec.slhdsa.sha512 M

/-- `sha2`'s output length. -/
def sha2Len (n : Nat) : Nat := if n < 24 then 32 else 64

theorem length_sha2Hash (n : Nat) (M : List Byte) : (sha2Hash n M).length = sha2Len n := by
  unfold sha2Hash sha2Len
  split
  · exact rind.spec.sha256_hash_length M
  · exact length_sha512 M

/-- SHA-256 of the parts for `n < 24`, else SHA-512, at the front of the
buffer. -/
theorem sha2_spec (hb : Sha256Blocks) (h512 : RunsSha512) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (n : Usize) (hN : inst.N = ok n)
    (parts : Slice (Slice U8)) (hl : (parts.val.flatMap (·.val)).length ≤ maxInput)
    /- armv7: (h32 : ∀ s ∈ parts.val, s.length < 2 ^ 32) -/ :
    mid.slhdsa.sha2 inst parts ⦃ r =>
      r.2.val = sha2Len n.val ∧
      (bv r.1.val).take r.2.val = sha2Hash n.val (bv (parts.val.flatMap (·.val))) ⦄ := by
  unfold mid.slhdsa.sha2
  simp only [hN, bind_ok]
  have hmax : maxInput < 2 ^ 64 := by simp [maxInput, U64.max_eq]
  split
  · rename_i h24
    have h24' : n.val < 24 := by scalar_tac
    step with sha256_ctx_new_spec as ⟨c, hc⟩
    step with sha256_update_spec hb parts parts.length /- armv7: h32 -/ c [] 0#usize (by simp) (by simp) hc
      (by simpa using hl) as ⟨c1, hc1⟩
    step as ⟨s, back, hs, hsl, hback⟩
    step with sha256_ctx_finish_spec hb _ c1 hc1 (by simpa using hl) as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s s1
      (by rw [hsl, hs1]; simp [Slice.length]) as ⟨s2, hs2⟩
    subst s2
    refine ⟨by simp [sha2Len, h24'], ?_⟩
    have hal : a.val.length = 32 := a.property
    have hs1v : s1.val = a.val := by rw [hs1]; simp
    rw [hback, hs1v, Array.repeat_val]
    have := take_copy (List.replicate (64#usize).val 0#u8) a.val (by simp [hal])
    rw [hal] at this
    simp only [sha2Hash, h24', ↓reduceIte]
    rw [show ((32#usize : Usize).val) = 32 from rfl, this, ha]
    simp
  · rename_i h24
    have h24' : ¬ n.val < 24 := by scalar_tac
    step with sha512_ctx_new_spec as ⟨c, hc⟩
    step with sha512_update_spec h512 parts parts.length /- armv7: h32 -/ c [] 0#usize (by simp) (by simp) hc
      (by simpa using lt_of_le_of_lt hl hmax) as ⟨c1, hc1⟩
    step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
    step with context_finish_spec h512 _ c1 _ hc1 as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s s1
      (by simp [Slice.length, hs, hs1]) as ⟨s2, hs2⟩
    subst s2
    refine ⟨by simp [sha2Len, h24'], ?_⟩
    have hal : a.val.length = 64 := a.property
    have hs1v : s1.val = a.val := by rw [hs1]; simp
    rw [hback, Array.from_slice_val _ _ (by rw [hs1v, hal]; rfl), hs1v]
    simp only [sha2Hash, h24', ↓reduceIte]
    rw [show ((64#usize : Usize).val) = 64 from rfl, List.take_of_length_le (by simp [bv, hal]), ha]
    rw [List.nil_append, List.drop_zero]
    exact bv_sha512 _

/-! ## MGF1 of one or two blocks -/

private theorem mgf1_one (H : List Byte → List Byte) (L m : Nat) (seed : List Byte)
    (h0 : 0 < m) (hm : m ≤ L) :
    rind.spec.rsa.mgf1 H L seed m = (H (seed ++ (BitVec.ofNat 32 0).toBEBytes)).take m := by
  have : (m + L - 1) / L = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp [rind.spec.rsa.mgf1, this]

private theorem mgf1_two (H : List Byte → List Byte) (L m : Nat) (seed : List Byte)
    (hL : ∀ M, (H M).length = L) (hlt : L < m) (hm : m ≤ 2 * L) :
    rind.spec.rsa.mgf1 H L seed m = H (seed ++ (BitVec.ofNat 32 0).toBEBytes) ++
      (H (seed ++ (BitVec.ofNat 32 1).toBEBytes)).take (m - L) := by
  have : (m + L - 1) / L = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp only [rind.spec.rsa.mgf1, rind.exec.bytesBE_eq, this]
  rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.take_append, hL, List.take_of_length_le (by rw [hL]; omega)]

/-- `H_msg` for the SHA-2 sets, through `sha2`'s hash. -/
theorem Hmsg_sha2 (P : Params) (hfam : P.family = .sha2) (hn : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (R pkSeed pkRoot M : List Byte) :
    Hmsg P R pkSeed pkRoot M = rind.spec.rsa.mgf1 (sha2Hash P.n) (sha2Len P.n)
      (R ++ pkSeed ++ sha2Hash P.n (R ++ pkSeed ++ pkRoot ++ M)) P.m := by
  have hH : sha2Hash P.n = if P.n < 24 then rind.spec.sha256.hash else rind.spec.slhdsa.sha512 := by
    funext M
    unfold sha2Hash
    split <;> rfl
  rw [hH]
  rcases hn with h | h | h <;> simp [Hmsg, hfam, Params.cat1, h, sha2Len]

/-! ## The digest -/

/-- The parameters `hash_message` relies on: every set's, in table 2. -/
structure MsgBounds (P : Params) : Prop where
  n : P.n = 16 ∨ P.n = 24 ∨ P.n = 32
  m : P.m = (P.k * P.a + 7) / 8 + (P.h - P.hp + 7) / 8 + (P.hp + 7) / 8
  m49 : P.m ≤ 49
  tree0 : P.hp < P.h
  tree64 : P.h - P.hp ≤ 64
  hp32 : P.hp ≤ 32

private theorem div_ceil8_spec (x : Usize) :
    core.num.Usize.div_ceil x 8#usize ⦃ z => z.val = (x.val + 7) / 8 ⦄ := by
  unfold core.num.Usize.div_ceil
  simp

theorem digest_len_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hP : MsgBounds P) (k a h hp : Usize) (hK : inst.K = ok k) (hk : k.val = P.k)
    (hA : inst.A = ok a) (ha : a.val = P.a) (hH : inst.H = ok h) (hh : h.val = P.h)
    (hHP : inst.HP = ok hp) (hhp : hp.val = P.hp) :
    mid.slhdsa.digest_len inst ⦃ m => m.val = P.m ⦄ := by
  have hm := hP.m
  have hm49 := hP.m49
  have hka : P.k * P.a ≤ 400 := by omega
  have hhp' : P.hp ≤ P.h := Nat.div_le_self _ _
  unfold mid.slhdsa.digest_len
  simp only [hK, hA, hH, hHP, bind_ok]
  step with Usize.mul_spec (x := k) (y := a) (by rw [hk, ha]; scalar_tac) as ⟨i2, hi2⟩
  step with div_ceil8_spec as ⟨i3, hi3⟩
  step as ⟨i6, hi6⟩
  step with div_ceil8_spec as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step with div_ceil8_spec as ⟨i9, hi9⟩
  step as ⟨m, hmv⟩
  rw [hmv, hi8, hi3, hi7, hi9, hi2, hi6, hk, ha, hh, hhp, hm]

/-- `U64::MAX >> (64 - t)` keeps the low `t` bits. -/
private theorem max_shiftRight (t : Nat) (ht : t ≤ 64) : (2 ^ 64 - 1) >>> (64 - t) = 2 ^ t - 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h : 2 ^ 64 = 2 ^ t * 2 ^ (64 - t) := by rw [← pow_add]; congr 1; omega
  have hp : 1 ≤ 2 ^ (64 - t) := Nat.one_le_two_pow
  have ht' : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, one_mul, ← h]
    omega
  · rw [Nat.sub_add_cancel ht', ← h]
    omega

private theorem take_drop_take (X : List Byte) (m a b : Nat) (h : a + b ≤ m) :
    ((X.take m).drop a).take b = (X.drop a).take b := by
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- The digest's bytes past `m` bear no index: the indices of `D`'s first `m`
bytes. -/
private theorem digestIndices_take (P : Params) (hP : MsgBounds P) (X : List Byte) :
    digestIndices P (X.take P.m) =
      ((X.take P.m).take ((P.k * P.a + 7) / 8),
        toInt ((X.drop ((P.k * P.a + 7) / 8)).take ((P.h - P.hp + 7) / 8)) % 2 ^ (P.h - P.hp),
        toInt ((X.drop ((P.k * P.a + 7) / 8 + (P.h - P.hp + 7) / 8)).take ((P.hp + 7) / 8)) %
          2 ^ P.hp) := by
  have hm := hP.m
  simp only [digestIndices]
  rw [take_drop_take _ _ _ _ (by omega), take_drop_take _ _ _ _ (by omega)]

/-- `hash_message`: FIPS 205's `H_msg(R, PK.seed, PK.root, prefix || M)` in
the digest's first `m` bytes, and the tree and leaf indices algorithm 20
reads from it. -/
theorem hash_message_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : MsgBounds P)
    (n k a h hp : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hK : inst.K = ok k)
    (hk : k.val = P.k) (hA : inst.A = ok a) (ha : a.val = P.a) (hH : inst.H = ok h)
    (hh : h.val = P.h) (hHP : inst.HP = ok hp) (hhp : hp.val = P.hp)
    (hS : inst.SHAKE = ok (P.family == .shake))
    (r pk_seed pk_root pre message : Slice U8) (hr : r.length = P.n) (hpk : pk_seed.length = P.n)
    (hroot : pk_root.length = P.n) (hmsg : pre.length + message.length ≤ maxInput - 96)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/ :
    mid.slhdsa.hash_message inst r pk_seed pk_root pre message ⦃ res =>
      (bv res.1.val).take P.m =
        Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val) ∧
      res.2.1.val = (digestIndices P (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val)
        (bv pre.val ++ bv message.val))).2.1 ∧
      res.2.2.val = (digestIndices P (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val)
        (bv pre.val ++ bv message.val))).2.2 ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hm := hP.m
  have hm49 := hP.m49
  have htree0 := hP.tree0
  have htree64 := hP.tree64
  have hhp32 := hP.hp32
  have hka : P.k * P.a ≤ 400 := by omega
  have hmax : 1000 ≤ maxInput := by simp [maxInput, U64.max_eq]
  unfold mid.slhdsa.hash_message
  step with digest_len_spec inst P hP k a h hp hK hk hA ha hH hh hHP hhp as ⟨m, hmv⟩
  simp only [hS, bind_ok]
  apply WP.spec_bind (Pₘ := fun d : Std.Array U8 49#usize =>
    (bv d.val).take P.m =
      Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val))
  · split
    · rename_i hfam
      have hfam' : P.family = .shake := by simpa using hfam
      step as ⟨s, hs⟩
      step as ⟨s1, back, hs1, hs1l, hback⟩
      step with shake256_spec h3 s s1 as ⟨out, hol, hout⟩
      have hl : out.length = P.m := by rw [hol, hs1l, hmv]
      rw [hback, Array.repeat_val, ← hl]
      rw [take_copy _ _ (by simp [Slice.length] at hl ⊢; omega)]
      rw [hout, hs1l, hmv]
      simp [Hmsg, hfam', hs, bv]
    · rename_i hfam
      have hfam' : P.family = .sha2 := by cases hf : P.family <;> simp_all
      step as ⟨s, hs⟩
      have hsv : s.val = [r, pk_seed, pk_root, pre, message] := by rw [hs]; rfl
      step with sha2_spec hb h512 inst n hN s
        (by rw [hsv]; simp [Slice.length] at hr hpk hroot hmsg ⊢; omega)
        /- armv7: (by rw [hsv]; simp [Slice.length] at hr hpk hroot h32 ⊢; omega) -/ as ⟨inner, len, hlen, hinner⟩
      have hL : len.val = sha2Len P.n := by rw [hlen, hn]
      have hL' : len.val = sha2Len n.val := hlen
      have hL64 : 32 ≤ len.val ∧ len.val ≤ 64 := by rw [hL]; unfold sha2Len; split <;> omega
      step as ⟨s1, hs1, hs1l⟩
      step as ⟨a0, ha0⟩
      step as ⟨s2, hs2⟩
      step as ⟨s3, hs3⟩
      have hs3v : s3.val = [r, pk_seed, s1, s2] := by rw [hs3]; rfl
      have hs1v : bv s1.val = sha2Hash P.n (bv r.val ++ bv pk_seed.val ++ bv pk_root.val ++
          (bv pre.val ++ bv message.val)) := by
        rw [hs1, ← hn, Array.val_to_slice]
        simp only [List.slice, List.drop_zero, Nat.sub_zero, bv, List.map_take] at hinner ⊢
        rw [hinner, hsv]
        simp [List.append_assoc]
      have hs2v (c : Nat) (hc : c = 0) : bv s2.val = (BitVec.ofNat 32 c).toBEBytes := by
        rw [hs2, Array.val_to_slice, ha0, hc]
        simp [bv, List.map_map, Function.comp_def]
      have hs2l : s2.length = 4 := by
        simp [Slice.length, hs2, Array.val_to_slice, ha0]
      step with sha2_spec hb h512 inst n hN s3
        (by rw [hs3v]; simp [Slice.length] at hr hpk hs1l hs2l ⊢; omega)
        /- armv7: (by rw [hs3v]; simp [Slice.length] at hr hpk hs1l hs2l ⊢; omega) -/ as ⟨block, blen, hblen, hblock⟩
      have hseed : bv (s3.val.flatMap (·.val)) =
          (bv r.val ++ bv pk_seed.val ++ sha2Hash P.n (bv r.val ++ bv pk_seed.val ++ bv pk_root.val ++
            (bv pre.val ++ bv message.val))) ++ (BitVec.ofNat 32 0).toBEBytes := by
        rw [hs3v, ← hs1v, ← hs2v 0 rfl]
        simp [bv, List.append_assoc]
      rw [hn, hseed, ← hn, hblen, ← hlen] at hblock
      rw [Hmsg_sha2 P hfam' hP.n, ← hn]
      split
      · rename_i hle
        have hle' : P.m ≤ len.val := by rw [← hmv]; scalar_tac
        step as ⟨s4, back, hs4, hs4l, hback⟩
        step as ⟨s5, hs5, hs5l⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s4 s5 (by rw [hs4l, hs5l]) as ⟨s6, hs6⟩
        subst s6
        have hl : s5.length = P.m := by rw [hs5l, hmv]
        rw [hback, Array.repeat_val, ← hl, take_copy _ _ (by simp [Slice.length] at hl ⊢; omega), hl,
          mgf1_one _ _ _ _ (by omega) (by rw [← hL']; omega), hs5, Array.val_to_slice]
        simp only [List.slice, List.drop_zero, Nat.sub_zero, bv, List.map_take] at hblock ⊢
        rw [hmv, ← hblock, List.take_take, Nat.min_eq_left hle']
      · rename_i hgt
        have hgt' : len.val < P.m := by rw [← hmv]; scalar_tac
        step as ⟨s4, back, hs4, hs4l, hback⟩
        step as ⟨s5, hs5, hs5l⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s4 s5 (by rw [hs4l, hs5l]) as ⟨s6, hs6⟩
        subst s6
        step as ⟨a1, ha1⟩
        step as ⟨s7, hs7⟩
        step as ⟨s8, hs8⟩
        have hs8v : s8.val = [r, pk_seed, s1, s7] := by rw [hs8]; rfl
        have hs7v : bv s7.val = (BitVec.ofNat 32 1).toBEBytes := by
          rw [hs7, Array.val_to_slice, ha1]
          simp [bv, List.map_map, Function.comp_def]
        have hs7l : s7.length = 4 := by
          simp [Slice.length, hs7, Array.val_to_slice, ha1]
        step with sha2_spec hb h512 inst n hN s8
          (by rw [hs8v]; simp [Slice.length] at hr hpk hs1l hs7l ⊢; omega)
          /- armv7: (by rw [hs8v]; simp [Slice.length] at hr hpk hs1l hs7l ⊢; omega) -/ as ⟨block1, blen1, hblen1, hblock1⟩
        have hseed1 : bv (s8.val.flatMap (·.val)) =
            (bv r.val ++ bv pk_seed.val ++ sha2Hash P.n (bv r.val ++ bv pk_seed.val ++ bv pk_root.val ++
              (bv pre.val ++ bv message.val))) ++ (BitVec.ofNat 32 1).toBEBytes := by
          rw [hs8v, ← hs1v, ← hs7v]
          simp [bv, List.append_assoc]
        rw [hn, hseed1, ← hn, hblen1, ← hlen] at hblock1
        step as ⟨s9, back1, hs9, hs9l, hback1⟩
        step as ⟨i, hi⟩
        step as ⟨s10, hs10, hs10l⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s9 s10 (by rw [hs9l, hs10l, hi])
          as ⟨s11, hs11⟩
        subst s11
        have hs5l' : s5.val.length = len.val := hs5l
        have hs10l' : s10.val.length = P.m - len.val := by
          have : s10.length = i.val := hs10l
          simp only [Slice.length] at this
          rw [this, hi, hmv]
        have hr : (back s5).val.take len.val = s5.val := by
          have := rind.spec.take_setSlice! (Std.Array.repeat 49#usize 0#u8).val s5.val 0
            (by rw [hs5l', Array.repeat_val]; simp; omega)
          rw [Nat.zero_add, hs5l', List.take_zero, List.nil_append] at this
          rw [hback, this]
        have htk := rind.spec.take_setSlice! (back s5).val s10.val len.val
          (by rw [hs10l', (back s5).property, show (49#usize : Usize).val = 49 from rfl]; omega)
        rw [hs10l', show len.val + (P.m - len.val) = P.m by omega, hr] at htk
        rw [hback1, bv, ← List.map_take, htk, List.map_append,
          mgf1_two _ _ _ _ (length_sha2Hash n.val) (by rw [← hL']; omega) (by rw [← hL']; omega),
          hs5, hs10, Array.val_to_slice, Array.val_to_slice]
        simp only [List.slice, List.drop_zero, Nat.sub_zero, bv, List.map_take] at hblock hblock1 ⊢
        rw [hblock, hi, hmv, ← hL', ← hblock1, List.take_take, Nat.min_eq_left (by omega)]
  · intro digest1 hd
    simp only [hK, hA, hH, hHP, bind_ok]
    have hhp' : P.hp ≤ P.h := Nat.div_le_self _ _
    step with Usize.mul_spec (x := k) (y := a) (by rw [hk, ha]; scalar_tac) as ⟨i2, hi2⟩
    step with div_ceil8_spec as ⟨i3, hi3⟩
    step as ⟨i6, hi6⟩
    step with div_ceil8_spec as ⟨i7, hi7⟩
    have hi3' : i3.val = (P.k * P.a + 7) / 8 := by
      rw [hi3, hi2, hk, ha]
    have hi7' : i7.val = (P.h - P.hp + 7) / 8 := by
      rw [hi7, hi6, hh, hhp]
    step as ⟨s, hs⟩
    have hsv : s.val = digest1.val := by rw [hs]; simp
    have hsl : s.length = 49 := by simp [Slice.length, hsv]
    step with core.slice.Slice.split_at.spec s i3 (by omega) as ⟨x0, rest, _, hrl, _, hrest⟩
    step with core.slice.Slice.split_at.spec rest i7 (by omega) as ⟨tb, rest1, htbl, hr1l, htb, hr1⟩
    step with div_ceil8_spec as ⟨i8, hi8⟩
    have hi8' : i8.val = (P.hp + 7) / 8 := by rw [hi8, hhp]
    step with core.slice.Slice.split_at.spec rest1 i8 (by omega) as ⟨lb, x1, hlbl, _, hlb, _⟩
    step with to_int_spec tb (by omega) as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12, _⟩
    step as ⟨tree, htree⟩
    step with to_int_spec lb (by omega) as ⟨i13, hi13⟩
    step as ⟨i14, hi14, _⟩
    have h14 : i14.val = 2 ^ P.hp := by
      have h64 : U64.size = 2 ^ 64 := by rw [U64.size_def]; simp [U64.numBits]
      rw [hi14, hhp, Nat.shiftLeft_eq, one_mul, h64]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    step with U64.sub_spec (x := i14) (y := 1#u64) (by rw [h14]; simp)
      as ⟨i15, hi15, _⟩
    step as ⟨leaf, hleaf⟩
    step as ⟨i16, hi16⟩
    have htbv : bv tb.val = ((bv digest1.val).drop ((P.k * P.a + 7) / 8)).take ((P.h - P.hp + 7) / 8) := by
      rw [htb, hrest, hsv, hi3', hi7']
      simp [bv, List.map_take, List.map_drop]
    have hlbv : bv lb.val = ((bv digest1.val).drop ((P.k * P.a + 7) / 8 + (P.h - P.hp + 7) / 8)).take
        ((P.hp + 7) / 8) := by
      rw [hlb, hr1, hrest, hsv, hi3', hi7', hi8', List.drop_drop]
      simp [bv, List.map_take, List.map_drop, Nat.add_comm]
    refine ⟨hd, ?_, ?_⟩
    · rw [← hd, digestIndices_take P hP]
      simp only
      have hrmax : U64.rMax = 2 ^ 64 - 1 := rfl
      rw [htree, UScalar.val_and, hi12, hi11, hi10, hh, hhp, hi9, hrmax,
        max_shiftRight _ htree64, Nat.and_two_pow_sub_one_eq_mod, ← htbv]
      rfl
    · rw [← hd, digestIndices_take P hP]
      simp only
      have hleafv : leaf.val = toInt (bv lb.val) % 2 ^ P.hp := by
        rw [hleaf, UScalar.val_and, hi15, h14, hi13, Nat.and_two_pow_sub_one_eq_mod]
        rfl
      have hlt : leaf.val < 2 ^ 32 := by
        rw [hleafv]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hhp32)
      rw [hi16, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 leaf (by simpa using hlt), hleafv, hlbv]

/-! ## The randomiser, `PRF_msg` -/

private theorem hmac_pad_loop_spec (key : Slice U8) (byte : U8) (hk : key.length ≤ 128)
    (iter : core.ops.range.Range Usize) (pad : Std.Array U8 128#usize)
    (he : iter.end.val = key.length) (hi : iter.start.val ≤ key.length)
    (hp : pad.val = (key.val.take iter.start.val).map (byte ^^^ ·) ++
      List.replicate (128 - iter.start.val) byte) :
    mid.slhdsa.hmac_pad_loop iter key pad ⦃ out =>
      out.val = key.val.map (byte ^^^ ·) ++ List.replicate (128 - key.length) byte ⦄ := by
  unfold mid.slhdsa.hmac_pad_loop
  apply loop.spec_decr_nat (fun x => key.length - x.1.start.val)
    (fun x => x.1.end.val = key.length ∧ x.1.start.val ≤ key.length ∧
      x.2.val = (key.val.take x.1.start.val).map (byte ^^^ ·) ++
        List.replicate (128 - x.1.start.val) byte)
  · rintro ⟨it, p⟩ ⟨he', hi', hp'⟩
    simp only at he' hi' hp' ⊢
    unfold mid.slhdsa.hmac_pad_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hs, hEnd⟩
      subst o
      have hik : it.start.val < key.val.length := by simpa [he', Slice.length] using hlt
      have hpl : p.val.length = 128 := p.property
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      have hi2' : i2 = byte := by
        rw [hi2]
        simp only [hp']
        rw [List.getElem_append_right (by simp)]
        simp
      have hi3' : i3 = i2 ^^^ i1 := UScalar.eq_of_val_eq hi3
      rw [ha, Std.Array.set_val_eq, hs, hp', hi3', hi2', hi1, List.take_succ_eq_append_getElem hik, List.map_append,
        List.append_assoc]
      have hl : ((key.val.take it.start.val).map (byte ^^^ ·)).length = it.start.val := by
        simp; omega
      rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self,
        show 128 - it.start.val = (128 - (it.start.val + 1)) + 1 by omega, List.replicate_succ]
      simp
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      have hEq : it.start.val = key.length := by omega
      simp only [WP.spec_ok]
      rw [hp', hEq, List.take_of_length_le (by simp [Slice.length])]
  · exact ⟨he, hi, hp⟩

theorem hmac_pad_spec (key : Slice U8) (byte : U8) (hk : key.length ≤ 128) :
    mid.slhdsa.hmac_pad key byte ⦃ out =>
      out.val = key.val.map (byte ^^^ ·) ++ List.replicate (128 - key.length) byte ⦄ := by
  unfold mid.slhdsa.hmac_pad
  exact hmac_pad_loop_spec key byte hk _ _ (by simp [Slice.len, Slice.length]) (by simp)
    (by simp [Array.repeat_val])

/-- HMAC's padded key, `B` bytes, as `hmac_pad`'s first `B`. -/
private theorem pad_take (key : Slice U8) (byte : U8) (B : Nat) (hk : key.length ≤ B) (hB : B ≤ 128)
    (out : List U8) (ho : out = key.val.map (byte ^^^ ·) ++ List.replicate (128 - key.length) byte) :
    bv (out.take B) = (bv key.val ++ List.replicate (B - (bv key.val).length) 0).map (· ^^^ byte.bv) := by
  have hkl : key.val.length = key.length := rfl
  rw [ho, List.take_append, List.take_of_length_le (by simp; omega), List.take_replicate]
  simp only [bv, List.map_append, List.map_map, List.map_replicate, List.length_map]
  congr 1
  · apply List.map_congr_left
    intro x _
    simp [BitVec.xor_comm]
  · rw [Nat.min_eq_left (by omega)]
    simp

theorem sha2_block_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (n : Usize)
    (hN : inst.N = ok n) :
    mid.slhdsa.sha2_block inst ⦃ b => b.val = if n.val < 24 then 64 else 128 ⦄ := by
  unfold mid.slhdsa.sha2_block
  simp only [hN, bind_ok]
  split
  · rename_i h
    have : n.val < 24 := by scalar_tac
    simp [this]
  · rename_i h
    have : ¬ n.val < 24 := by scalar_tac
    simp [this]

/-- The first `n` bytes after `r[..n].copy_from_slice(src)`, through
`to_slice_mut` and `split_at_mut`. -/
private theorem front_copy (n : Nat) (r : Std.Array U8 32#usize) (src s3 : Slice U8)
    (bk : Slice U8 × Slice U8 → Slice U8) (hsrc : src.length = n) (hs3 : s3.length = 32 - n)
    (hbk : ∀ a b, a.length = n → b.length = 32 - n → (bk (a, b)).val = a.val ++ b.val ∧
      (bk (a, b)).length = 32) :
    nodeBytes n (Array.from_slice r (bk (src, s3))) = bv src.val := by
  obtain ⟨hv, hvl⟩ := hbk src s3 hsrc hs3
  have hv32 : (bk (src, s3)).val.length = 32 := by simpa [Slice.length] using hvl
  rw [nodeBytes, ← List.map_take, Array.from_slice_val _ _ hv32, hv,
    List.take_left' (by simpa [Slice.length] using hsrc)]
  rfl

/-- `PRF_msg` for the SHA-2 sets, through `sha2`'s hash and HMAC's padded
keys, `B` bytes each. -/
theorem PRFmsg_sha2 (P : Params) (hfam : P.family = .sha2) (hn : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (skPrf optRand M : List Byte) (hsk : skPrf.length = P.n) :
    PRFmsg P skPrf optRand M =
      (sha2Hash P.n
        ((skPrf ++ List.replicate ((if P.n < 24 then 64 else 128) - skPrf.length) 0).map (· ^^^ 0x5c) ++
          sha2Hash P.n ((skPrf ++ List.replicate ((if P.n < 24 then 64 else 128) - skPrf.length) 0).map
            (· ^^^ 0x36) ++ (optRand ++ M)))).take P.n := by
  have hH : sha2Hash P.n = if P.n < 24 then rind.spec.sha256.hash else rind.spec.slhdsa.sha512 := by
    funext M
    unfold sha2Hash
    split <;> rfl
  rw [hH]
  rcases hn with h | h | h <;>
    simp [PRFmsg, hfam, Params.cat1, h, rind.spec.hmac, hsk]

theorem prf_msg_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hS : inst.SHAKE = ok (P.family == .shake))
    (sk_prf opt_rand pre message : Slice U8) (hsk : sk_prf.length = P.n)
    (hopt : opt_rand.length = P.n) (hmsg : pre.length + message.length ≤ maxInput - 256)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/ :
    mid.slhdsa.prf_msg inst sk_prf opt_rand pre message ⦃ r =>
      nodeBytes P.n r = PRFmsg P (bv sk_prf.val) (bv opt_rand.val) (bv pre.val ++ bv message.val) ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  have hmax : 1000 ≤ maxInput := by simp [maxInput, U64.max_eq]
  unfold mid.slhdsa.prf_msg
  simp only [hS, bind_ok]
  split
  · rename_i hfam
    have hfam' : P.family = .shake := by simpa using hfam
    step as ⟨s, hs⟩
    step with Std.Array.to_slice_mut_spec as ⟨s1, back, hs1, hback⟩
    simp only [hN, bind_ok]
    have hs1l : s1.length = 32 := by simp [Slice.length, hs1]
    step with core.slice.Slice.split_at_mut.spec s1 n (by rw [hs1l]; omega)
      as ⟨s2, s3, back1, hl2, hl3, hs2, hs3, hback1⟩
    step with shake256_spec h3 s s2 as ⟨out, hol, hout⟩
    rw [hback, ← hn, front_copy n.val (Array.repeat 32#usize 0#u8) out s3 back1 (by rw [hol, hl2])
      (by rw [hl3, hs1l]) (fun a b ha hb' => by rw [← hs1l]; exact hback1 a b ha (by rw [hs1l]; exact hb')),
      hout, hl2, hn]
    have hsv : s.val = [sk_prf, opt_rand, pre, message] := by rw [hs]; rfl
    simp [PRFmsg, hfam', hsv, bv]
  · rename_i hfam
    have hfam' : P.family = .sha2 := by cases hf : P.family <;> simp_all
    step with sha2_block_spec inst n hN as ⟨blk, hblk⟩
    have hB : blk.val = if P.n < 24 then 64 else 128 := by rw [hblk, hn]
    have hB' : P.n ≤ blk.val ∧ blk.val ≤ 128 := by rw [hB]; split <;> omega
    step with hmac_pad_spec sk_prf 54#u8 (by omega) as ⟨ipad, hipad⟩
    step with hmac_pad_spec sk_prf 92#u8 (by omega) as ⟨opad, hopad⟩
    step as ⟨s, hs⟩
    step with core.slice.Slice.split_at.spec s blk (by simp [Slice.length, hs]; omega)
      as ⟨s1, _, hs1l, _, hs1, _⟩
    step as ⟨s2, hs2⟩
    have hs2v : s2.val = [s1, opt_rand, pre, message] := by rw [hs2]; rfl
    step with sha2_spec hb h512 inst n hN s2
      (by rw [hs2v]; simp [Slice.length] at hs1l hopt hmsg ⊢; omega)
      /- armv7: (by rw [hs2v]; simp [Slice.length] at hs1l hopt h32 ⊢; omega) -/ as ⟨inner, len, hlen, hinner⟩
    have hL : len.val = sha2Len n.val := hlen
    have hL64 : 32 ≤ len.val ∧ len.val ≤ 64 := by rw [hL]; unfold sha2Len; split <;> omega
    step as ⟨s3, hs3⟩
    step with core.slice.Slice.split_at.spec s3 blk (by simp [Slice.length, hs3]; omega)
      as ⟨s4, _, hs4l, _, hs4, _⟩
    step as ⟨s5, hs5⟩
    step with core.slice.Slice.split_at.spec s5 len (by simp [Slice.length, hs5]; omega)
      as ⟨s6, _, hs6l, _, hs6, _⟩
    step as ⟨s7, hs7⟩
    have hs7v : s7.val = [s4, s6] := by rw [hs7]; rfl
    step with sha2_spec hb h512 inst n hN s7
      (by rw [hs7v]; simp [Slice.length] at hs4l hs6l ⊢; omega)
      /- armv7: (by rw [hs7v]; simp [Slice.length] at hs4l hs6l ⊢; omega) -/ as ⟨outer, olen, holen, houter⟩
    step with Std.Array.to_slice_mut_spec as ⟨s8, back, hs8, hback⟩
    simp only [hN, bind_ok]
    have hs8l : s8.length = 32 := by simp [Slice.length, hs8]
    step with core.slice.Slice.split_at_mut.spec s8 n (by rw [hs8l]; omega)
      as ⟨s9, s10, back1, hl9, hl10, hs9, hs10, hback1⟩
    step as ⟨s11, hs11⟩
    step with core.slice.Slice.split_at.spec s11 n (by simp [Slice.length, hs11]; omega)
      as ⟨s12, _, hs12l, _, hs12, _⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s9 s12 (by rw [hl9, hs12l]) as ⟨s13, hs13⟩
    subst s13
    rw [hback, ← hn, front_copy n.val (Array.repeat 32#usize 0#u8) s12 s10 back1 hs12l
      (by rw [hl10, hs8l]) (fun a b ha hb' => by rw [← hs8l]; exact hback1 a b ha (by rw [hs8l]; exact hb')),
      PRFmsg_sha2 P hfam' hP _ _ _ (by simp [bv]; exact hsk)]
    -- The keys' pads, and the hashes' inputs.
    have hs1v : bv s1.val = (bv sk_prf.val ++ List.replicate ((if P.n < 24 then 64 else 128) -
        (bv sk_prf.val).length) 0).map (· ^^^ 0x36) := by
      rw [hs1, hs, Array.val_to_slice, ← hB]
      exact pad_take sk_prf 54#u8 blk.val (by omega) hB'.2 _ hipad
    have hs4v : bv s4.val = (bv sk_prf.val ++ List.replicate ((if P.n < 24 then 64 else 128) -
        (bv sk_prf.val).length) 0).map (· ^^^ 0x5c) := by
      rw [hs4, hs3, Array.val_to_slice, ← hB]
      exact pad_take sk_prf 92#u8 blk.val (by omega) hB'.2 _ hopad
    have hs6v : bv s6.val = sha2Hash P.n ((bv sk_prf.val ++ List.replicate
        ((if P.n < 24 then 64 else 128) - (bv sk_prf.val).length) 0).map (· ^^^ 0x36) ++
          (bv opt_rand.val ++ (bv pre.val ++ bv message.val))) := by
      rw [hs6, hs5, Array.val_to_slice, ← hn]
      simp only [bv, List.map_take] at hinner ⊢
      rw [hinner, hs2v]
      simp only [bv] at hs1v
      simp [hs1v, hn]
    have hon : n.val ≤ olen.val := by rw [holen]; unfold sha2Len; split <;> omega
    have e := congrArg (List.take n.val) houter
    rw [List.take_take, Nat.min_eq_left hon, hs7v] at e
    rw [hs12, hs11, Array.val_to_slice]
    simp only [bv, List.map_take] at e hs4v hs6v ⊢
    rw [e, ← hn]
    simp [hs4v, hs6v, hn]

end rind.x86_64.SlhDsaMessage
