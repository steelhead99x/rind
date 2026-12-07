module
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaIfma
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA key pairs loaded from PKCS#8

The signature API's `rsa::KeyPair::from_pkcs8`, as `RsaDispatch.lean`
models it over the translated `SigningKey::from_pkcs8_der`: refused unless its
DER decodes, as `Rind.Der.Keys`'s `pkcs8PrivateComponents` states, which
accepts only DER's encoding of a two-prime `RSAPrivateKey` of nonnegative
integers in a PKCS#8 container, v1 (RFC 5208's) or v2 (RFC 5958's
`OneAsymmetricKey`) without its public-key field, naming `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with `NULL` parameters, and
otherwise refused exactly when those integers, read big-endian at any
length, fail `PrivKeyOk`, which `rsa_private_key_new_spec` proves
`RsaPrivateKey::new` accepts, and else the key they are: a private key `new`
loaded from them, and its public key the `(n, e)` it holds. The integers'
widths and the exponent's eight bytes, which `SigningKey::from_unsigned`
checks first, refuse nothing `PrivKeyOk` accepts. Loading builds no encoding
of the public key: `PublicKey::from_key` leaves its PKCS#1 encoding to its
first use.
-/

namespace rind.x86_64

open PrivKey

/-! ## Reading the integers -/

/-- An OR of bytes is zero just when each is. -/
theorem from_secret_bytes_loop0_spec (bytes : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val ≤ bytes.length) (hstart : iter.start.val ≤ iter.end.val) (high : U8)
    (hinv : high.val = 0 ↔ ∀ j < iter.start.val, bytes.val[j]! = 0#u8) :
    low.posint.PosInt.from_secret_bytes_loop0 iter bytes high ⦃ h =>
      h.val = 0 ↔ ∀ j < iter.end.val, bytes.val[j]! = 0#u8 ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × U8 => x.1.end = iter.end ∧
      x.1.start.val ≤ iter.end.val ∧
      (x.2.val = 0 ↔ ∀ j < x.1.start.val, bytes.val[j]! = 0#u8))
  · rintro ⟨it, h1⟩ ⟨he, hs, hv⟩
    simp only at he hs hv
    unfold low.posint.PosInt.from_secret_bytes_loop0.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · rw [he] at *; omega
      simp only [WP.spec_ok]
      rw [← this]; exact hv
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have hit : it.end.val = iter.end.val := by rw [he]
      step*
      have h1e : iter1.end.val = it.end.val := by rw [hend1]
      refine ⟨by rw [hend1, he], by omega, ?_, by omega⟩
      have hbi : bytes.val[it.start.val]! = i1 := by
        rw [i1_post, getElem!_pos]
      rw [high1_post, UScalar.val_or, Nat.or_eq_zero_iff, hv]
      constructor
      · rintro ⟨h1z, hiz⟩ j hj
        rcases Nat.lt_or_ge j it.start.val with hj' | hj'
        · exact h1z j hj'
        · have hji : j = it.start.val := by omega
          subst hji
          rw [hbi]; exact UScalar.eq_of_val_eq (by simpa using hiz)
      · intro hall
        refine ⟨fun j hj => hall j (by omega), ?_⟩
        have := hall it.start.val (by omega)
        rw [hbi] at this
        rw [this]; rfl
  · exact ⟨rfl, hstart, hinv⟩

/-- `from_secret_bytes`'s two filling loops are the same loop. -/
theorem from_secret_bytes_loop1_eq {N : Usize} (iter : core.ops.range.Range Usize) (bytes : Slice U8)
    (r : low.posint.PosInt N) (len : Usize) :
    low.posint.PosInt.from_secret_bytes_loop1 iter bytes r len =
      low.posint.PosInt.from_secret_bytes_loop2 iter bytes r len := by
  unfold low.posint.PosInt.from_secret_bytes_loop1 low.posint.PosInt.from_secret_bytes_loop2
    low.posint.PosInt.from_secret_bytes_loop1.body low.posint.PosInt.from_secret_bytes_loop2.body
  rfl

/-- Bytes `len` long fit the `⌈len / 8⌉` words a value of them is read into,
with nothing above. -/
theorem clean_of_bytes {N : Usize} (p : low.posint.PosInt N) (b : List U8)
    (hv : wordsNat p.words.val = beNat b) (hu : p.used.val = (b.length + 7) / 8) : Clean p := by
  unfold Clean lowWords
  rw [wordsNat_take_mod, hv, hu]
  apply (Nat.mod_eq_of_lt _).symm
  calc beNat b < 256 ^ b.length := beNat_lt b
    _ = 2 ^ (8 * b.length) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (64 * ((b.length + 7) / 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A value `from_secret_bytes` filled from `b`, with its width set. -/
theorem fill_post {N : Usize} (r1 : low.posint.PosInt N) (b : List U8) (hv : wordsNat r1.words.val = beNat b)
    (u : Usize) (hu : u.val = (b.length + 7) / 8) (hle : b.length ≤ 8 * N.val) :
    u.val ≤ N.val ∧ Clean { r1 with used := u } ∧
      wordsNat (lowWords { r1 with used := u } u) = beNat b := by
  have hc : Clean { r1 with used := u } := clean_of_bytes { r1 with used := u } b hv hu
  refine ⟨by omega, hc, ?_⟩
  rw [← hv]; exact hc.symm

/-- A nonzero byte `j` bytes into `l` puts its big-endian value at least at
`256^(len - 1 - j)`. -/
theorem beNat_ge_of_nonzero (l : List U8) (j : Nat) (hj : j < l.length) (h : l[j]! ≠ 0#u8) :
    256 ^ (l.length - 1 - j) ≤ beNat l := by
  have hsplit := beNat_append (l.take j) (l.drop j)
  rw [List.take_append_drop] at hsplit
  have hd := beNat_ge_of_head (l.drop j) (by simp; omega) (by
    rw [List.drop_eq_getElem_cons hj, List.getElem!_cons_zero]; rwa [getElem!_pos l j hj] at h)
  have hl : (l.drop j).length - 1 = l.length - 1 - j := by simp; omega
  rw [hl] at hd
  rw [hsplit]
  exact le_trans hd (Nat.le_add_left _ _)

/-- `from_secret_bytes` returns the number its big-endian bytes encode, in at
most its `N` words, with none set above its width, or refuses a number of
`2^(64·N)` or more. Bytes past the words are refused unless they are all
zero. -/
theorem from_secret_bytes_any_spec (N : Usize) (hN : 8 * N.val ≤ Usize.max) (bytes : Slice U8) :
    low.posint.PosInt.from_secret_bytes N bytes ⦃ r => match r with
      | .Ok p => p.used.val ≤ N.val ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat bytes.val
      | .Err _ => 2 ^ (64 * N.val) ≤ beNat bytes.val ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes low.posint.PosInt.zero
  have hbl : bytes.length = bytes.val.length := rfl
  step as ⟨i1, hi1⟩
  split
  · rename_i hgt
    have hgt' : i1.val < bytes.length := by
      have : (Slice.len bytes).val > i1.val := hgt; simpa using this
    step as ⟨excess, hex⟩
    step with from_secret_bytes_loop0_spec bytes { start := 0#usize, «end» := excess }
      (by simp; scalar_tac) (by simp) 0#u8 (by simp) as ⟨high, hhigh⟩
    simp only [lift, core.cmp.impls.PartialEqU8.eq, low.ct.into_public, bind_ok]
    split
    · rename_i hz
      have hz' : high.val = 0 := by simp at hz; rw [hz]; rfl
      have hzero := hhigh.mp hz'
      step as ⟨b1, hb1⟩
      have hb1v : b1.val = bytes.val.drop excess.val := by rw [hb1]
      have hb1l : b1.length = bytes.length - excess.val := by
        show b1.val.length = _; rw [hb1v, List.length_drop]
      have hb1le : b1.length ≤ 8 * N.val := by rw [hb1l]; scalar_tac
      rw [from_secret_bytes_loop1_eq]
      step with from_secret_bytes_loop2_spec b1 (Slice.len b1) (by simp) (by simp; omega)
        { start := 0#usize, «end» := Slice.len b1 } rfl (by simp)
        { words := Array.repeat N 0#u64, used := 0#usize }
        (by rw [Array.repeat_val, wordsNat_replicate_zero]; simp [beNat, leNat]) as ⟨r1, hu, hv⟩
      unfold core.num.Usize.div_ceil
      simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok, WP.spec_ok]
      have hdrop : beNat b1.val = beNat bytes.val := by
        rw [hb1v]
        apply beNat_drop_zeros
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at hj
        have := hzero j (by omega)
        rw [List.getElem_take, ← getElem!_pos bytes.val j (by omega)]; exact this
      rw [← hdrop]
      exact fill_post r1 b1.val hv _ (by simp [UScalar.ofNatCore_val_eq]) (by omega)
    · rename_i hnz
      simp only [WP.spec_ok]
      have hv : ¬ high.val = 0 := by
        intro h0; apply hnz
        have : high = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
        simp [this]
      have : ¬ ∀ j < excess.val, bytes.val[j]! = 0#u8 := fun h => hv (hhigh.mpr h)
      push Not at this
      obtain ⟨j, hj, hjz⟩ := this
      have hlen : bytes.len.val = bytes.val.length := Slice.len_val bytes
      calc 2 ^ (64 * N.val) = 256 ^ (8 * N.val) := by
            rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]; ring_nf
        _ ≤ 256 ^ (bytes.val.length - 1 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ beNat bytes.val := beNat_ge_of_nonzero _ j (by omega) hjz
  · rename_i hle
    have hle' : bytes.length ≤ i1.val := by
      have : ¬ (Slice.len bytes).val > i1.val := hle; simp at this; omega
    step with from_secret_bytes_loop2_spec bytes (Slice.len bytes) (by simp) (by simp; omega)
      { start := 0#usize, «end» := Slice.len bytes } rfl (by simp)
      { words := Array.repeat N 0#u64, used := 0#usize }
      (by rw [Array.repeat_val, wordsNat_replicate_zero]; simp [beNat, leNat]) as ⟨r1, hu, hv⟩
    unfold core.num.Usize.div_ceil
    simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok, WP.spec_ok]
    exact fill_post r1 bytes.val hv _ (by simp [UScalar.ofNatCore_val_eq]) (by omega)

/-- `from_bytes` returns, refusing a number of `2^8192` or more, and a value
it reads is the number its big-endian bytes encode. -/
theorem posint_from_bytes_any_spec {N : Usize} (hN : N = 128#usize) (bytes : Slice U8) :
    low.posint.PosInt.from_bytes N bytes ⦃ r => match r with
      | .Ok p => p.used.val ≤ 128 ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat bytes.val ∧
          (p.used.val = 0 ∨ 2 ^ (64 * (p.used.val - 1)) ≤ beNat bytes.val)
      | .Err _ => 2 ^ 8192 ≤ beNat bytes.val ⦄ := by
  subst hN
  by_cases hlen : beNat bytes.val < 2 ^ 8192
  · apply WP.spec_mono (posint_from_bytes_spec bytes hlen)
    rintro r ⟨p, rfl, hu, hz, hv, htop⟩
    refine ⟨hu, ?_, hv, htop⟩
    unfold Clean
    have hsplit := wordsNat_take_drop p.words.val p.used.val
    unfold lowWords at hv ⊢
    conv_lhs => rw [hsplit]
    rw [hz]; simp
  · unfold low.posint.PosInt.from_bytes low.posint.PosInt.zero
    step with trim_leading_zeroes_spec as ⟨b1, hb1v, hb1l, hb1h⟩
    have hbig : 1024 < b1.length := by
      by_contra hc
      exact hlen (hb1v ▸ beNat_lt_8192 b1.val (by simpa using hc))
    step*

/-! ## `SigningKey::from_unsigned` and `from_pkcs8_der` -/

/-- `from_unsigned`'s `secret`: `from_secret_bytes`, with its error replaced. -/
theorem secret_spec (N : Usize) (hN : 8 * N.val ≤ Usize.max) (x : Slice U8) (err : error.KeyFormatError) :
    high.rsa.SigningKey.from_unsigned.secret N x err ⦃ r => match r with
      | .Ok p => p.used.val ≤ N.val ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat x.val
      | .Err _ => 2 ^ (64 * N.val) ≤ beNat x.val ⦄ := by
  unfold high.rsa.SigningKey.from_unsigned.secret
  step with from_secret_bytes_any_spec N hN x as ⟨r, hr⟩
  rcases r with p | _
  · simp only [WP.spec_ok]; exact hr
  · simp only [WP.spec_ok]; exact hr

/-- A private key's components as `Rind.Der.Keys` reads them: each slice's
bytes. -/
def privV (c : high.rsa.Components) : rind.der.RsaPrivV :=
  ⟨c.n.val, c.e.val, c.d.val, c.p.val, c.q.val, c.dp.val, c.dq.val, c.qi.val⟩

/-- `RsaPrivateKey::new` accepts the big-endian integers `k` holds, as
`PrivKeyOk` states. -/
def PrivVOk (k : rind.der.RsaPrivV) : Prop :=
  PrivKeyOk (beNat k.n) (beNat k.p) (beNat k.q) (beNat k.d) (beNat k.dp) (beNat k.dq) (beNat k.qi) (beNat k.e)

/-- `key` is the private key whose big-endian integers `k` holds: it meets
`PrivKeyInv`, which the private operation takes, and holds them, which
`PrivKeyOk` accepts, so they meet RFC 8017's relations, `CrtRelations`. -/
def PrivKeyIs (key : mid.rsa_priv.RsaPrivateKey) (k : rind.der.RsaPrivV) : Prop :=
  PrivKeyInv key ∧ wordsNat (lowWords key.public.nInt key.public.nInt.used) = beNat k.n ∧
    key.public.e.val = beNat k.e ∧
    wordsNat (lowWords key.p key.p.used) = beNat k.p ∧ wordsNat (lowWords key.q key.p.used) = beNat k.q ∧
    wordsNat (lowWords key.d key.d.used) = beNat k.d ∧
    wordsNat (lowWords key.dp key.dp.used) = beNat k.dp ∧
    wordsNat (lowWords key.dq key.dq.used) = beNat k.dq ∧
    wordsNat (lowWords key.iqmp key.p.used) = beNat k.qi ∧
    PrivVOk k

theorem eight_mul_64 : 8 * (64#usize : Usize).val ≤ Usize.max := by
  scalar_tac

theorem eight_mul_128 : 8 * (128#usize : Usize).val ≤ Usize.max := by
  scalar_tac

/-- A `?` on a `KeyFormatError` or `Error` that fails returns. -/
theorem residual_kfe {T : Type} (e : error.KeyFormatError) (P : core.result.Result T error.Error → Prop)
    (hP : ∀ e, P (.Err e)) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      error.Error.Insts.CoreConvertFromKeyFormatError (.Err e) ⦃ P ⦄ := by
  apply WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    T _ e _ rfl)
  rintro r rfl
  exact hP _

theorem residual_err {T : Type} (e : error.Error) (P : core.result.Result T error.Error → Prop)
    (hP : ∀ e, P (.Err e)) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame error.Error) (.Err e) ⦃ P ⦄ := by
  apply WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    T _ e _ rfl)
  rintro r rfl
  exact hP _

/-- `SigningKey::from_unsigned` refuses, without fault, exactly the components
whose exponent takes more than eight bytes or whose big-endian integers
`PrivKeyOk` does not accept, and otherwise loads the key they are, from an
exponent of at most eight bytes. -/
theorem signing_key_from_unsigned_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (c : high.rsa.Components) :
    high.rsa.SigningKey.from_unsigned c ⦃ r => match r with
      | .Ok key => c.e.length ≤ 8 ∧ PrivKeyIs key (privV c)
      | .Err _ => ¬ (c.e.length ≤ 8 ∧ PrivVOk (privV c)) ⦄ := by
  have hP : ∀ k, MontProducts k := by
    obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
    exact fun _ => mont_products t ht
  unfold high.rsa.SigningKey.from_unsigned
  step with posint_from_bytes_any_spec rfl c.n as ⟨r, hr⟩
  rcases r with n | _
  swap
  · have hb : 2 ^ 8192 ≤ beNat c.n.val := hr
    simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
    rintro ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).1
    simp only [privV] at this
    omega
  obtain ⟨hnu, -, hnv, -⟩ := hr
  step with public_exponent_spec c.e as ⟨r1, hr1a, hr1b⟩
  by_cases he : c.e.length ≤ 8
  swap
  · obtain ⟨err, rfl⟩ := hr1b (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact residual_err _ _ (by rintro _ ⟨h8, -⟩; exact he h8)
  obtain ⟨e, rfl, hev⟩ := hr1a he
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.p _ as ⟨r2, hr2⟩
  rcases r2 with p | _
  swap
  · have hb : 2 ^ (64 * 64) ≤ beNat c.p.val := hr2
    rw [show 64 * 64 = 4096 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.1
    simp only [privV] at this
    omega
  obtain ⟨hpu, hpc, hpv⟩ := hr2
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.q _ as ⟨r3, hr3⟩
  rcases r3 with q | _
  swap
  · have hb : 2 ^ (64 * 64) ≤ beNat c.q.val := hr3
    rw [show 64 * 64 = 4096 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.2.1
    simp only [privV] at this
    omega
  obtain ⟨hqu, hqc, hqv⟩ := hr3
  simp only [bind_ok]
  step with secret_spec 128#usize eight_mul_128 c.d _ as ⟨r4, hr4⟩
  rcases r4 with d | _
  swap
  · have hb : 2 ^ (64 * 128) ≤ beNat c.d.val := hr4
    rw [show 64 * 128 = 8192 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.2.2.1
    simp only [privV] at this
    omega
  obtain ⟨hdu, -, hdv⟩ := hr4
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dp _ as ⟨r5, hr5⟩
  rcases r5 with dp | _
  swap
  · have hb : 2 ^ (64 * 64) ≤ beNat c.dp.val := hr5
    rw [show 64 * 64 = 4096 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.2.2.2.1
    simp only [privV] at this
    omega
  obtain ⟨hdpu, hdpc, hdpv⟩ := hr5
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dq _ as ⟨r6, hr6⟩
  rcases r6 with dq | _
  swap
  · have hb : 2 ^ (64 * 64) ≤ beNat c.dq.val := hr6
    rw [show 64 * 64 = 4096 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.2.2.2.2.1
    simp only [privV] at this
    omega
  obtain ⟨hdqu, hdqc, hdqv⟩ := hr6
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.qi _ as ⟨r7, hr7⟩
  rcases r7 with iqmp | _
  swap
  · have hb : 2 ^ (64 * 64) ≤ beNat c.qi.val := hr7
    rw [show 64 * 64 = 4096 from rfl] at hb
    simp only [bind_ok]
    refine residual_kfe _ _ ?_
    rintro _ ⟨-, hok⟩
    have := (PrivKeyOk.bounds hok).2.2.2.2.2.2
    simp only [privV] at this
    omega
  obtain ⟨hiu, hic, hiv⟩ := hr7
  simp only [bind_ok]
  step with rsa_private_key_new_spec h hheld hifma hfp16 p q dp dq iqmp d n e hpu hqu hdpu hdqu hiu hdu hnu
    hpc hqc hdpc hdqc hic (hP _) as ⟨r8, hr8⟩
  rcases r8 with key | _
  swap
  · simp only [bind_ok]
    refine residual_err _ _ ?_
    rintro _ ⟨-, hok⟩
    exact hr8 (by rw [hnv, hpv, hqv, hdv, hdpv, hdqv, hiv, hev]; exact hok)
  simp only [bind_ok, WP.spec_ok]
  obtain ⟨hinv, hn, he', -, hp, hq, hd, hdp, hdq, hi, hcrt⟩ := hr8
  simp only [privV]
  rw [hpv, hqv, hdv, hdpv, hdqv, hiv, hnv, hev] at hcrt
  refine ⟨he, hinv, hn.trans hnv, by rw [he', hev], hp.trans hpv, hq.trans hqv, hd.trans hdv, hdp.trans hdpv,
    hdq.trans hdqv, hi.trans hiv, hcrt⟩

open rind.der in
/-- An `RSAPrivateKey`'s exponent is DER's minimal encoding of the number. -/
theorem privateComponents_e {l : List U8} {k : RsaPrivV} (h : privateComponents l = some k) :
    k.e = derUInt (beNat k.e) := by
  unfold privateComponents at h
  rcases hr : readRsaPriv l with _ | ⟨v, k'⟩ <;> rw [hr] at h <;> simp only at h
  · simp at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨-, -, he, -⟩ := hc
  unfold readRsaPriv whole at hr
  rcases ht : readRsaPrivT l with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> rw [ht] at hr <;> simp at hr
  subst hr
  unfold readRsaPrivT at ht
  rcases hb : readTlv 48#u8 l with _ | ⟨body, t⟩ <;> rw [hb] at ht <;> simp only at ht
  · simp at ht
  rcases hv : readEnum [0, 1] body with _ | ⟨v, r0⟩ <;> rw [hv] at ht <;> simp only at ht
  · simp at ht
  rcases h1 : readInt r0 with _ | ⟨n, r1⟩ <;> rw [h1] at ht <;> simp only at ht
  · simp at ht
  rcases h2 : readInt r1 with _ | ⟨e, r2⟩ <;> rw [h2] at ht <;> simp only at ht
  · simp at ht
  rcases h3 : readInt r2 with _ | ⟨d, r3⟩ <;> rw [h3] at ht <;> simp only at ht
  · simp at ht
  rcases h4 : readInt r3 with _ | ⟨p, r4⟩ <;> rw [h4] at ht <;> simp only at ht
  · simp at ht
  rcases h5 : readInt r4 with _ | ⟨q, r5⟩ <;> rw [h5] at ht <;> simp only at ht
  · simp at ht
  rcases h6 : readInt r5 with _ | ⟨dp, r6⟩ <;> rw [h6] at ht <;> simp only at ht
  · simp at ht
  rcases h7 : readInt r6 with _ | ⟨dq, r7⟩ <;> rw [h7] at ht <;> simp only at ht
  · simp at ht
  rcases h8 : readInt r7 with _ | ⟨qi, _ | ⟨z, zs⟩⟩ <;> rw [h8] at ht <;> simp at ht
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ht
  obtain ⟨-, hm2⟩ := readInt_sound h2
  simp only at he ⊢
  exact derUInt_of_minimal hm2 he

open rind.der in
/-- A decoded key whose exponent is below `2^33` encodes it within
`public_exponent`'s eight bytes. -/
theorem pkcs8PrivateComponents_e_length {l : List U8} {k : RsaPrivV} (h : pkcs8PrivateComponents l = some k)
    (he : beNat k.e < 2 ^ 33) : k.e.length ≤ 8 := by
  unfold pkcs8PrivateComponents at h
  rcases hp : decodePkcs8 [rsaEncryptionOid, rsaesOaepOid, eaRsaOid] (some .null) l with _ | o <;>
    rw [hp] at h <;> simp only at h
  · simp at h
  split_ifs at h
  have hk := privateComponents_e h
  have hm : (beMin (beNat k.e)).length ≤ 5 := (beMin_length_le _ 5).mpr (lt_of_lt_of_le he (by norm_num))
  have := derUInt_length (beNat k.e)
  rw [← hk] at this
  omega

/-- `SigningKey::from_pkcs8_der`: refused unless its DER decodes, as
`pkcs8PrivateComponents` states, and otherwise refused, without fault,
exactly when `PrivKeyOk` does not accept the decoded integers, and else the
key they are. -/
theorem signing_key_from_pkcs8_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (der : Slice U8) :
    high.rsa.SigningKey.from_pkcs8_der der ⦃ r => match rind.der.pkcs8PrivateComponents der.val with
      | none => ∃ e, r = .Err e
      | some k => match r with
        | .Ok key => PrivKeyIs key k
        | .Err _ => ¬ PrivVOk k ⦄ := by
  unfold high.rsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  unfold high.rsa.pkcs8_private_components
  step with rind.der.pkcs8_private_components_spec der as ⟨x, hx⟩
  rcases x with c | err
  · simp only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hx]
    apply WP.spec_mono (signing_key_from_unsigned_spec h hheld hifma hfp16 _)
    rintro r hr
    rcases r with key | err
    · exact hr.2
    · intro hok
      exact hr ⟨pkcs8PrivateComponents_e_length hx hok.2.2.2.2.2.2.2.2.2.1, hok⟩
  · simp only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hx]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl⟩

/-! ## The key pair -/

theorem rsa_public_key_clone_spec (k : mid.rsa_pub.RsaPublicKey) :
    mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone k ⦃ r => r = k ⦄ := by
  unfold mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU64 k.pre (fun _ _ => rfl) as ⟨a, ha⟩
  cases k
  simp_all [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, WP.spec_ok]

/-- The public key of a key that `PrivKeyIs` the integers `k` is `(n, e)`. -/
theorem public_of_priv {key : mid.rsa_priv.RsaPrivateKey} {k : rind.der.RsaPrivV} (hk : PrivKeyIs key k) :
    KeyLoaded key.public (beNat k.n) (beNat k.e) := by
  obtain ⟨hinv, hn, he, -⟩ := hk
  have hpub := hinv.1
  refine ⟨hpub, hn, he, ?_⟩
  obtain ⟨h2, hk128, hodd, -, -, -, -, -, -, htight, -⟩ := hpub
  rw [← hn]
  apply used_of_tight
  · omega
  · have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used)
    rwa [lowWords_length _ (by simpa using hk128)] at this
  · exact Or.inr htight

/-- `KeyPair::from_pkcs8`, in full: refused unless `der` is PKCS#8 DER of an
RSA private key, as `pkcs8PrivateComponents` decodes it; otherwise refused,
without fault, exactly when `PrivKeyOk` does not accept its integers; and
else the private key they are, with its public key the `(n, e)` it holds.
Loading writes no encoding of the public key. -/
theorem rsa_key_pair_from_pkcs8_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs8 der ⦃ r => match rind.der.pkcs8PrivateComponents der.val with
      | none => ∃ e, r = .Err e
      | some k => match r with
        | .Ok kp => PrivKeyIs kp.key k ∧ KeyLoaded kp.«public».key (beNat k.n) (beNat k.e)
        | .Err _ => ¬ PrivVOk k ⦄ := by
  unfold high.signature.rsa.KeyPair.from_pkcs8
  step with signing_key_from_pkcs8_der_spec h hheld hifma hfp16 der as ⟨r, hr⟩
  rcases hdec : rind.der.pkcs8PrivateComponents der.val with _ | k <;> simp only [hdec] at hr ⊢
  · obtain ⟨e, rfl⟩ := hr
    simp [WP.spec_ok]
  · rcases r with key | err
    · unfold high.signature.rsa.KeyPair.new high.rsa.SigningKey.public_key
        mid.rsa_priv.RsaPrivateKey.public_key
      step with new_public_spec h
      step with rsa_public_key_clone_spec key.public as ⟨pk, hpk⟩
      simp only [high.signature.rsa.PublicKey.from_key, bind_ok, WP.spec_ok]
      have hk : PrivKeyIs key k := hr
      refine ⟨hk, ?_⟩
      show KeyLoaded pk _ _
      rw [hpk]
      exact public_of_priv hk
    · simp only [WP.spec_ok]
      exact hr

end rind.x86_64
