module
public import Rind.Slice
public import Rind.Aarch64.AesGcmLong
public import Rind.Aarch64.VgAesGcm
public import Rind.Aarch64.CtEqual
public import Rind.Aarch64.AeadVec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's key setup, seal, and open on aarch64

With the crypto extension, rind keys AES on its instructions and GHASH on a
PMULL table, and `tagged` is AES-GCM at every length, which
`Rind.Aarch64.AesGcm` and `Rind.Aarch64.AesGcmLong` prove. This file states
it for `AesGcm` and its AEAD API. One case stays outside: on cores with SHA3
an AES-192 key runs aws-lc's eight-way kernels, of which only the main loops
are proven, so `RunsAesGcm`
holds for AES-192 only on cores without SHA3. There, an AES-192 key's
messages past the short path run pyca/verified-garbage's routines instead of
`tagged`, whose theorems `Rind.Aarch64.VgAesGcm` restates as axioms.
-/

namespace rind.aarch64

open rind.aarch64.long

/-- rind runs proven AES-GCM for `alg` on this CPU: its entry guard passes,
its CPU-feature checks find the crypto extension, and, if they find SHA3, the
key is not AES-192, whose eight-way kernels are proven only in their main
loops, and making
pyca/verified-garbage's key cell succeeds and leaves it empty
(`VgCellEmpty`). None reads an input. -/
def RunsAesGcm (alg : Algorithm) : Prop :=
  RunsAesHw ∧ ∃ o, low.aarch64.cpu.HaveSha3.check = ok o ∧ (o.isSome → alg ≠ .AES_192) ∧
    ∀ tok, ∃ c, low.aarch64.aes_gcm_vg.LazyVgKey.new tok = ok c ∧ VgCellEmpty c

/-- An AES-GCM key for the AES key `kw` and `alg`: FIPS 197's round keys on
the crypto extension, and the PMULL table of the GHASH key's powers, which
has `eight_way` only when the kernels it picks are proven to run, and whose
pyca/verified-garbage cell is empty or holds this key's context. -/
def GcmReady (alg : Algorithm) (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) : Prop :=
  ∃ hk t, g.key = .Hw hk ∧ HwKeyIs alg kw hk ∧ g.gh = .Pmull t ∧
    pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t ∧
    (t.eight_way.isSome → alg ≠ .AES_192) ∧ VgCellFor t.vg (seqNat32ToSeqNat8LE kw)

theorem load_zero : loadBytes (Std.Array.repeat 16#usize 0#u8).val = mkfour 0 0 0 0 := by
  decide

/-- `AesGcm::new` sets up FIPS 197's round keys and the PMULL table of the
GHASH key's powers. -/
theorem aes_gcm_new_spec (alg : Algorithm) (h : RunsAesGcm alg) (key : Slice U8)
    (hk : KeyLen alg key.length) :
    mid.aes_gcm.AesGcm.new key ⦃ g => GcmReady alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
  obtain ⟨hhw, o, ho, hsha, hvg⟩ := h
  have hhw' := hhw
  obtain ⟨⟨e, he⟩, ⟨tok, htok⟩⟩ := hhw'
  set kw := seqNat8ToSeqNat32LE (bvs key.val)
  have hkey : mid.aes.expand_key key ⦃ k => ∃ hwk, k = .Hw hwk ∧ HwKeyIs alg kw hwk ⦄ := by
    rcases hk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact WP.spec_mono (expand_key128_spec hhw key hl) fun k ⟨k128, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
    · exact WP.spec_mono (expand_key192_spec hhw key hl) fun k ⟨k192, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
    · exact WP.spec_mono (expand_key256_spec hhw key hl) fun k ⟨k256, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
  unfold mid.aes_gcm.AesGcm.new
  rw [he, bind_ok]
  apply WP.spec_bind hkey
  rintro _ ⟨hwk, rfl, hwk_is⟩
  dsimp only
  rw [hw_encrypt_block hwk alg kw hwk_is, bind_ok, load_zero]
  obtain ⟨c, hc, hempty⟩ := hvg tok
  obtain ⟨t, ht, htf, hte, rfl⟩ := pmull.ghash_table_new_spec
    (core.num.U128.from_be_bytes (storeBytes (aesEncrypt alg kw (mkfour 0 0 0 0)))) tok htok o ho _ hc
  simp only [lift, bind_ok, ht, WP.spec_ok]
  refine ⟨hwk, t, rfl, hwk_is, rfl, ?_, by rw [hte]; exact hsha, .inl hempty⟩
  rw [from_be_eq, load_store] at htf
  exact htf

/-- Cloning the crypto extension's key gives it back. -/
theorem hw_key_clone_spec (hk : low.aarch64.aes.HwKey) :
    low.aarch64.aes.HwKey.Insts.CoreCloneClone.clone hk ⦃ hk' => hk' = hk ⦄ := by
  cases hk <;>
    unfold low.aarch64.aes.HwKey.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey128.Insts.CoreCloneClone.clone
      low.aarch64.aes.AesKey192.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey256.Insts.CoreCloneClone.clone <;>
    step* <;>
    first | (intro _ _; rfl) | (subst_vars; rfl)

/-- `LazyVgKey`'s clone is empty if the cell is, and otherwise holds a copy of
its context in a block of its own, so it keeps the cell's invariant:

```rust
impl Clone for LazyVgKey {
    fn clone(&self) -> Self {
        let ctx = self.ctx.load(Ordering::Acquire);
        let ctx = if ctx.is_null() {
            ptr::null_mut()
        } else {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // freed only by `wipe`, which takes `&mut self`.
            Box::into_raw(Box::new(unsafe { &*ctx }.clone()))
        };
        Self {
            ctx: AtomicPtr::new(ctx),
            token: self.token,
        }
    }
}

```
-/
def VgCellClones : Prop :=
  ∀ c key, VgCellFor c key →
    low.aarch64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone c ⦃ c' => VgCellFor c' key ⦄

/-- `AesGcm`'s clone is `GcmReady` for the same key: it copies the round keys
and the table's powers, keeps `eight_way`, given that cloning the `HaveSha3`
token gives it back, and its cell keeps its invariant (`VgCellClones`). -/
theorem aes_gcm_clone_spec
    (hsha3 : ∀ x, low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone.clone x = ok x) (hcell : VgCellClones)
    (alg : Algorithm) (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : GcmReady alg kw g) :
    mid.aes_gcm.AesGcm.Insts.CoreCloneClone.clone g ⦃ g' => GcmReady alg kw g' ⦄ := by
  obtain ⟨hk, t, hkey, hhk, hgt, ht, hsha, hc⟩ := hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey hgt
  subst hkey hgt
  unfold mid.aes_gcm.AesGcm.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey.Insts.CoreCloneClone.clone
    low.aarch64.ghash.GhashTable.Insts.CoreCloneClone.clone low.aarch64.ghash.PmullTable.Insts.CoreCloneClone.clone
  have ho : core.option.Option.Insts.CoreCloneClone.clone low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone
      t.eight_way = ok t.eight_way := by
    rcases t.eight_way with _ | x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, hsha3]
  simp only [ho, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (hw_key_clone_spec hk)
  rintro _ rfl
  apply WP.spec_bind (core.array.CloneArray.clone_spec _ t.htable fun _ _ => rfl)
  rintro _ rfl
  apply WP.spec_bind (hcell t.vg _ hc)
  intro c hc'
  simp only [WP.spec_ok]
  exact ⟨_, _, rfl, hhk, rfl, ht, hsha, hc'⟩

@[step]
theorem public_slice_spec {T : Type} (s : Slice T) : low.ct.public_slice s ⦃ r => r = s ⦄ := by
  simp [low.ct.public_slice, WP.spec_ok]

@[step]
theorem check_gcm_lengths_spec (aad msg : Usize) (haad : aad.val < 2 ^ 61) (hmsg : msg.val ≤ 2 ^ 36 - 32) :
    mid.aes.check_gcm_lengths aad msg ⦃ r => r = .Ok () ⦄ := by
  unfold mid.aes.check_gcm_lengths mid.aes.check_counter core.num.Usize.div_ceil
  step*
  rw [dite_eq_right (by decide)]
  simp only [lift, bind_ok]
  step*

theorem bvs_beq (a b : List U8) : (bvs a == bvs b) = decide (a = b) := by
  have hinj : Function.Injective (fun x : U8 => x.bv) := by
    intro x y h; cases x; cases y; simp_all
  by_cases h : a = b
  · subst h; simp
  · have : bvs a ≠ bvs b := fun e => h (List.map_injective_iff.2 hinj e)
    simp [h, this]

theorem usize_lt (n : Usize) : n.val < 2 ^ 64 := by
  have := n.hmax
  rcases System.Platform.numBits_eq with h | h
  · simp_all [UScalarTy.Usize_numBits_eq]; omega
  · simp_all [UScalarTy.Usize_numBits_eq]

/-- From block 2, past the tag's, the 32-bit block counter covers 2^36 - 32
bytes. -/
theorem gcm_check_counter_spec (len : Usize) :
    mid.aes.check_counter 2#u32 len ⦃ r =>
      r = if len.val ≤ 2 ^ 36 - 32 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.aes.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (16#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 2#u32 : U64).val = 2 := rfl
  have hb := usize_lt len
  have hm : (len.val + 16 - 1) / 16 % 2 ^ UScalarTy.U64.numBits = (len.val + 15) / 16 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  step*
  all_goals simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  all_goals simp only [hm] at *
  all_goals first
    | scalar_tac
    | (have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
       first
        | (rw [ite_eq_right (by intro; scalar_tac)])
        | (rw [ite_eq_left (by scalar_tac)]))

/-- `check_gcm_lengths` refuses AAD of 2^61 bytes or more, and messages past
2^36 - 32 bytes. -/
theorem check_gcm_lengths_eq (aad msg : Usize) :
    mid.aes.check_gcm_lengths aad msg ⦃ r =>
      r = if 2 ^ 61 ≤ aad.val ∨ 2 ^ 36 - 32 < msg.val then .Err .WrongLength else .Ok () ⦄ := by
  have hb := usize_lt aad
  unfold mid.aes.check_gcm_lengths
  step*
  all_goals
    have hc : i.val = aad.val := by
      rw [i_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hb]
    have h2 : i1.val = 2 ^ 61 := by rw [i1_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  · rw [ite_eq_left (Or.inl (by scalar_tac))]
  · apply WP.spec_mono (gcm_check_counter_spec msg)
    rintro r rfl
    by_cases hm : msg.val ≤ 2 ^ 36 - 32
    · rw [ite_eq_left hm, ite_eq_right (by scalar_tac)]
    · rw [ite_eq_right hm, ite_eq_left (Or.inr (by omega))]

/-! ## `seal` and `open`

An AES-192 key's message past the short path's blocks, on a core without
SHA3, runs pyca/verified-garbage's routines, through `vg`: the key context it
makes, and VG's `seal` and `open` on it. -/

theorem long_aes192_spec (key : low.aarch64.aes.AesKey) (a l : Usize) :
    low.aarch64.aes_gcm.long_aes192 key a l ⦃ _ => True ⦄ := by
  unfold low.aarch64.aes_gcm.long_aes192
  simp only [low.aarch64.aes_gcm.SHORT_SEAL_BLOCKS, lift, bind_ok]
  step*

/-- `vg` takes no key but an AES-192 one, and then returns the context of its
key. -/
theorem vg_spec (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw)) (a l sb : Usize) :
    low.aarch64.aes_gcm.vg (.Hw hk) (.Pmull t) a l sb ⦃ o =>
      o = none ∨ ∃ vk, o = some vk ∧ alg = .AES_192 ∧ vgKeyRepr vk (vg.key192 kw) ⦄ := by
  cases hk with
  | Aes128 k => simp [low.aarch64.aes_gcm.vg, WP.spec_ok]
  | Aes256 k => simp [low.aarch64.aes_gcm.vg, WP.spec_ok]
  | Aes192 k =>
    obtain rfl : alg = .AES_192 := hkey.1
    unfold low.aarch64.aes_gcm.vg
    rcases he : t.eight_way with _ | o
    · simp only [he, core.num.Usize.div_ceil, lift, bind_ok, show ¬ (16#usize : Usize).val = 0 by decide,
        ↓reduceDIte]
      step*
      all_goals first
        | simp [WP.spec_ok]
        | (step with vg_key_spec t.vg k kw hkey hc as ⟨vk, hr⟩
           simp [hr])
    · simp [he, WP.spec_ok]

/-- `seal_aes192` is Vale's `gcm_encrypt_LE`, whichever of its two paths it
takes. -/
theorem seal_aes192_spec (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (h192 : t.eight_way.isSome → alg ≠ .AES_192) (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.seal_aes192 (.Hw hk) (.Pmull t) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.aarch64.aes_gcm.seal_aes192
  apply WP.spec_bind (vg_spec hk alg kw hkey t hc _ _ _)
  rintro o (rfl | ⟨vk, rfl, rfl, hr⟩)
  · exact long.tagged_seal_spec hk _ kw hkey t ht h192 nonce aad inout hin
  · exact vg_seal_spec vk kw hr nonce aad inout

/-- `seal` is Vale's `gcm_encrypt_LE`. -/
theorem seal_spec (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (h192 : t.eight_way.isSome → alg ≠ .AES_192) (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.seal (.Hw hk) (.Pmull t) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.aarch64.aes_gcm.seal
  apply WP.spec_bind (long_aes192_spec _ _ _)
  intro b _
  cases b
  · exact long.tagged_seal_spec hk alg kw hkey t ht h192 nonce aad inout hin
  · exact seal_aes192_spec hk alg kw hkey t ht h192 hc nonce aad inout hin

/-- What `open` returns: whether the tag is AES-GCM's, and the plaintext if it
is. -/
def OpensTo (alg : Algorithm) (kw : List (BitVec 32)) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (r : Bool × Slice U8) : Prop :=
  r.2.length = inout.length ∧
    let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
      (bvs tag.val)
    r.1 = out.2 ∧ (out.2 = true → bvs r.2.val = out.1)

/-- The path of `open` that is `tagged` and `ct_equal`. -/
theorem open_tagged_spec (hheld : low.entry.Entry.assert_held = ok ()) (hk : low.aarch64.aes.HwKey)
    (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (h192 : t.eight_way.isSome → alg ≠ .AES_192) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (hin : inout.length < 2 ^ 61) :
    (do
      let (a, cipher_inout1) ←
        low.aarch64.aes_gcm.tagged false (.Hw hk) (.Pmull t) nonce aad inout
      let s ← lift (Std.Array.to_slice a)
      let s1 ← lift (Std.Array.to_slice tag)
      let b1 ← low.generic.ct_equal.ct_equal s s1
      ok (b1, cipher_inout1)) ⦃ OpensTo alg kw nonce aad inout tag ⦄ := by
  apply WP.spec_bind (long.tagged_open_spec hk _ kw hkey t ht h192 nonce aad inout hin)
  rintro ⟨tg, out⟩ ⟨hl, h⟩
  simp only [lift, bind_ok]
  step with ct_equal_spec hheld as ⟨b, hb⟩
  have hb' : (bvs tg.val == bvs tag.val) = b := by
    rw [hb, bvs_beq]; simp [Std.Array.to_slice, Slice.from_val]
  refine ⟨hl, ?_⟩
  have h2 := h (bvs tag.val)
  rw [h2]
  exact ⟨hb'.symm, fun _ => rfl⟩

/-- `open_aes192` is Vale's `gcm_decrypt_LE`, whichever of its two paths it
takes. -/
theorem open_aes192_spec (hheld : low.entry.Entry.assert_held = ok ()) (hk : low.aarch64.aes.HwKey)
    (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (h192 : t.eight_way.isSome → alg ≠ .AES_192) (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.open_aes192 (.Hw hk) (.Pmull t) nonce aad inout tag ⦃
      OpensTo alg kw nonce aad inout tag ⦄ := by
  unfold low.aarch64.aes_gcm.open_aes192
  apply WP.spec_bind (vg_spec hk alg kw hkey t hc _ _ _)
  rintro o (rfl | ⟨vk, rfl, rfl, hr⟩)
  · exact open_tagged_spec hheld hk _ kw hkey t ht h192 nonce aad inout tag hin
  · apply WP.spec_mono (vg_open_spec vk kw hr nonce aad inout tag)
    rintro r ⟨hl, hr'⟩
    refine ⟨hl, ?_⟩
    dsimp only at hr' ⊢
    split at hr'
    · rename_i hv
      obtain ⟨h1, h2⟩ := hr'
      exact ⟨h1.trans hv.symm, fun _ => h2⟩
    · rename_i hv
      obtain ⟨h1, -⟩ := hr'
      exact ⟨h1.trans (Bool.eq_false_iff.mpr hv).symm, fun hh => absurd hh hv⟩

/-- `open` is Vale's `gcm_decrypt_LE`. -/
theorem open_spec (hheld : low.entry.Entry.assert_held = ok ()) (hk : low.aarch64.aes.HwKey)
    (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.aarch64.ghash.PmullTable)
    (ht : pmull.TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (h192 : t.eight_way.isSome → alg ≠ .AES_192) (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.open (.Hw hk) (.Pmull t) nonce aad inout tag ⦃
      OpensTo alg kw nonce aad inout tag ⦄ := by
  unfold low.aarch64.aes_gcm.open
  apply WP.spec_bind (long_aes192_spec _ _ _)
  intro b _
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact open_tagged_spec hheld hk alg kw hkey t ht h192 nonce aad inout tag hin
  · exact open_aes192_spec hheld hk alg kw hkey t ht h192 hc nonce aad inout tag hin

/-- `AesGcm::encrypt`: AAD of 2^61 bytes or more, or a message past
2^36 - 32 bytes, is refused, the buffer and tag left as they were; otherwise
the ciphertext in place and the tag are AES-GCM's. -/
theorem aes_gcm_encrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : GcmReady alg kw g)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    mid.aes_gcm.AesGcm.encrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨hk, t, hkey, hhk, hgt, ht, hsha, hc⟩ := hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey hgt
  subst hkey hgt
  unfold mid.aes_gcm.AesGcm.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hrf : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hrf, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  simp only [hrf, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have haad : aad.length < 2 ^ 61 := by omega
  have hin : inout.length ≤ 2 ^ 36 - 32 := by omega
  apply WP.spec_bind (seal_spec hk alg kw hhk t ht hsha hc nonce aad inout (by omega))
  rintro ⟨tg, out⟩ ⟨hl, h⟩
  simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair,
    Array.from_slice_self, bind_ok, lift]
  step*

/-- `AesGcm::decrypt`: refused as `encrypt` is, the buffer left as it was;
otherwise it succeeds exactly when the tag is AES-GCM's, leaving the
plaintext in place, and otherwise fails, leaving zeros. -/
theorem aes_gcm_decrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : GcmReady alg kw g)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    mid.aes_gcm.AesGcm.decrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨hk, t, hkey, hhk, hgt, ht, hsha, hc⟩ := hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey hgt
  subst hkey hgt
  unfold mid.aes_gcm.AesGcm.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hrf : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hrf, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  simp only [hrf, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have haad : aad.length < 2 ^ 61 := by omega
  have hin : inout.length ≤ 2 ^ 36 - 32 := by omega
  step*
  apply WP.spec_bind (open_spec hheld hk alg kw hhk t ht hsha hc nonce aad inout tag (by omega))
  rintro ⟨valid, out⟩ ⟨hl, hv, hp⟩
  dsimp only at hl hv hp ⊢
  cases hb : (gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
    (bvs tag.val)).2
  · rw [hb] at hv
    subst hv
    simp only [hb, low.ct.into_public, bind_ok, Bool.false_eq_true, ite_false]
    step*
  · rw [hb] at hv hp
    subst hv
    have hp := hp rfl
    simp only [hb, low.ct.into_public, bind_ok, ite_true]
    step*

/-! ## The AEAD API -/

/-- An AEAD key holding AES-GCM for the key bytes `key` and `alg`. -/
def KeyReady (alg : Algorithm) (key : List (BitVec 8)) (k : aead.Key) : Prop :=
  key.length = 4 * nk alg ∧ ∃ g, k = .AesGcm g ∧ GcmReady alg (seqNat8ToSeqNat32LE key) g

/-- `Key::new` for AES-128, AES-192, or AES-256: a key of the algorithm's
length holds AES-GCM, and any other length is refused. -/
theorem aes_gcm_new (alg : Algorithm) (h : RunsAesGcm alg) (algorithm : aead.Algorithm)
    (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨ (algorithm = aead.AES_192_GCM ∧ alg = .AES_192) ∨
      (algorithm = aead.AES_256_GCM ∧ alg = .AES_256))
    (key : Slice U8) :
    aead.Key.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok k ∧ KeyReady alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hlen : algorithm.key_len.val = 4 * nk alg := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unfold aead.Key.new
  by_cases hk : key.length = 4 * nk alg
  · have hne : ¬ key.len ≠ algorithm.key_len := by
      intro hne; apply hne; scalar_tac
    rw [ite_eq_right hne]
    have hexp : algorithm.expand = aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher := by
      rcases halg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hkl : KeyLen alg key.length := by
      rcases halg with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all [nk, KeyLen]
    have hx : aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher key ⦃ i =>
        ∃ g, i = .AesGcm g ∧ GcmReady alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
      unfold aead.Expanded.expand
      apply WP.spec_bind (aes_gcm_new_spec alg h key hkl)
      intro g hg
      exact (WP.spec_ok _).2 ⟨g, rfl, hg⟩
    rw [hexp]
    apply WP.spec_bind hx
    rintro _ ⟨g, rfl, hg⟩
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left hk]
    exact ⟨_, rfl, by simp [hk, bvs], g, rfl, hg⟩
  · have hne : key.len ≠ algorithm.key_len := by intro he; apply hk; rw [← hlen, ← he]; simp
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right hk]

theorem key_bytes (alg : Algorithm) (key : List (BitVec 8)) (h : key.length = 4 * nk alg) :
    seqNat32ToSeqNat8LE (seqNat8ToSeqNat32LE key) = key :=
  seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE key (by omega)

/-- Sealing: AAD of 2^61 bytes or more, or a message past 2^36 - 32 bytes, is
refused, the message left as it is; otherwise the ciphertext in place and the
tag are Vale's `gcm_encrypt_LE` of the key, nonce, message, and AAD. -/
theorem aes_gcm_seal (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad in_out : Slice U8) :
    k.seal_in_place_separate_tag nonce aad in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        ∃ tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
          (bvs r.2.val, bvs tag.bytes.val) =
            gcmEncrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) ⦄ := by
  obtain ⟨hkl, g, rfl, hg⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (aes_gcm_encrypt_spec he alg _ g hg nonce.bytes aad in_out _)
  rintro ⟨r, out, tag⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (by assumption)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, hlen, hout⟩ := hr
    rw [key_bytes alg key hkl] at hout
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right (by assumption)]
    exact ⟨⟨tag⟩, rfl, hlen, hout⟩

/-- Sealing through any buffer `InOut`: for the view its `as_mut` gives, the
call returns what its `extend` makes of the buffer holding the view's
ciphertext, handed the tag, both Vale's `gcm_encrypt_LE` of the view, or
refuses AAD of 2^61 bytes or more or a view past 2^36 - 32 bytes, leaving it
as it is. -/
theorem aes_gcm_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (Q : (core.result.Result Unit error.Error) × InOut → Prop)
    (hlong : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < view.length → Q (.Err .WrongLength, back view))
    (hext : ∀ (ct : Slice U8) (tag : Std.Array U8 16#usize),
      ¬ (2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < view.length) → ct.length = view.length →
      (bvs ct.val, bvs tag.val) = gcmEncrypt alg key (bvs nonce.bytes.val) (bvs view.val) (bvs aad.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok (), out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst nonce aad in_out ⦃ Q ⦄ := by
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok]
  apply WP.spec_bind (aes_gcm_seal he alg key k hk nonce aad view)
  rintro ⟨r, ct⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (hlong (by assumption))
  · obtain ⟨tag, rfl, hlen, henc⟩ := hr
    exact WP.spec_bind (hext ct tag.bytes (by assumption) hlen henc) fun out h => (WP.spec_ok _).2 h

/-- Sealing a `Vec<u8>` with room for the tag: the vector becomes the
ciphertext followed by the tag, Vale's `gcm_encrypt_LE` of the message, or
AAD of 2^61 bytes or more or a vector past 2^36 - 32 bytes is refused, the
vector left as it is. -/
theorem aes_gcm_seal_append_tag_vec (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    (in_out : alloc.vec.Vec U8) (hroom : in_out.length + 16 ≤ Usize.max) :
    k.seal_in_place_append_tag VecAsMut VecExtend nonce aad in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        r.1 = .Ok () ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            gcmEncrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  apply aes_gcm_seal_append_tag he alg key k hk nonce aad VecAsMut VecExtend in_out in_out.slice
    (fun s => ⟨s⟩) (vec_as_mut in_out)
  · intro hlong
    rw [hl] at hlong
    dsimp only
    rw [ite_eq_left hlong]
    exact ⟨rfl, rfl⟩
  intro ct tag hshort hlen henc
  rw [hl] at hshort hlen
  have hct : ct.val.length = in_out.length := hlen
  have htag : tag.to_slice.val = tag.val := by simp [Std.Array.to_slice]
  have htl : tag.val.length = 16 := by simp
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.to_slice.length ≤ Usize.max := by
    change ct.val.length + tag.to_slice.val.length ≤ Usize.max
    rw [htag, htl, hct]; exact hroom
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  rintro s' ⟨hs', -⟩
  have hv : ∀ h, (alloc.vec.Vec.from ((⟨ct⟩ : alloc.vec.Vec U8).val ++ s'.val) h).val = ct.val ++ tag.val := by
    intro h; rw [alloc.vec.Vec.from_val, hs', htag]; rfl
  refine (WP.spec_ok _).2 ?_
  dsimp only
  rw [ite_eq_right hshort]
  refine ⟨rfl, ?_, ?_⟩
  · rw [alloc.vec.Vec.length, hv, List.length_append, hct, htl]
  · rw [hv, List.take_left' hct, List.drop_left' hct]
    exact henc

/-- Opening against a separate tag: refused as sealing is, the message left as
it is; otherwise the call succeeds exactly when Vale's `gcm_decrypt_LE`
accepts the tag, leaving its plaintext in place, and otherwise fails, leaving
zeros. -/
theorem aes_gcm_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) :
    k.open_in_place_separate_tag nonce aad tag in_out ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        let out := gcmDecrypt alg key (bvs nonce.bytes.val) (bvs in_out.val) (bvs aad.val) (bvs tag.bytes.val)
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8 ⦄ := by
  obtain ⟨hkl, g, rfl, hg⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.open]
  apply WP.spec_bind (aes_gcm_decrypt_spec he hheld alg _ g hg nonce.bytes aad in_out tag.bytes)
  rintro ⟨r, out⟩ hr
  rw [key_bytes alg key hkl] at hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all
  · split at hr
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all

/-- Opening the ciphertext followed by its tag: shorter than a tag is refused,
and otherwise the call opens the bytes before the tag against it, as
`aes_gcm_open_separate_tag` states. -/
theorem aes_gcm_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad in_out : Slice U8) :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < in_out.length - 16 then
        r.1 = .Err .WrongLength ∧ r.2.val = in_out.val.take (in_out.length - 16)
      else
        let out := gcmDecrypt alg key (bvs nonce.bytes.val) (bvs (in_out.val.take (in_out.length - 16)))
          (bvs aad.val) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.Key.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    apply WP.spec_mono (aes_gcm_open_separate_tag he hheld alg key k hk nonce aad _ _)
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    rw [hl] at hr
    split at hr
    · rw [ite_eq_left (by assumption)]
      obtain ⟨h1, h2⟩ := hr
      exact ⟨h1, by rw [h2, Slice.from_val]⟩
    · rw [ite_eq_right (by assumption)]
      exact hr

end rind.aarch64
