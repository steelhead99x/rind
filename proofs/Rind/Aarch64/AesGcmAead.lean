module
public import Rind.Slice
public import Rind.Aarch64.AesGcmLong
public import Rind.Aarch64.VgAesGcm
public import Rind.Aarch64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's key setup, seal, and open on aarch64

Without the crypto extension, VPAES and NEON GHASH run the composed path
at every length. With the crypto extension, rind keys AES on its instructions and GHASH on a
PMULL table, and `tagged` is AES-GCM at every length, which
`Rind.Aarch64.AesGcm` and `Rind.Aarch64.AesGcmLong` prove. This file states
it for `AesGcm` below the AEAD API. With crypto but no SHA3, an AES-192 key's
messages past the short path run pyca/verified-garbage's routines instead of
`tagged`, whose theorems `Rind.Aarch64.VgAesGcm` restates as axioms.
-/

namespace rind.aarch64
open rind.aarch64.aes

open rind.aarch64.long

/-- Only the crypto extension arm queries SHA3 and initializes a VG cell. -/
def RunsAesGcm : Prop :=
  RunsAes ∧ ∀ tok, low.aarch64.cpu.HaveCryptoExt.check = ok (some tok) →
    ∃ o, low.aarch64.cpu.HaveSha3.check = ok o

def CellFor (kw : List (BitVec 32)) : low.aarch64.ghash.GhashTable → Prop
  | .Pmull t => VgCellFor t.vg (seqNat32ToSeqNat8LE kw)
  | .Neon _ => True

/-- The key and table agree on the CPU path and the original AES key. -/
def GcmReady (alg : Algorithm) (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) : Prop :=
  PairFor alg kw g.key g.gh ∧ CellFor kw g.gh

theorem load_zero : loadBytes (Std.Array.repeat 16#usize 0#u8).val = mkfour 0 0 0 0 := by
  decide

/-- `AesGcm::new` sets up FIPS 197's round keys and the selected
GHASH table from the encryption of zero. -/
theorem aes_gcm_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8)
    (hk : KeyLen alg key.length) :
    mid.aes_gcm.AesGcm.new key ⦃ g => GcmReady alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
  obtain ⟨⟨⟨e, he⟩, opt, htok⟩, hvg⟩ := h
  cases opt with
  | none =>
    have hl : key.length = 4 * nk alg := by
      rcases hk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> exact hl
    unfold mid.aes_gcm.AesGcm.new
    rw [he, bind_ok]
    apply WP.spec_bind (vpaes_expand htok alg key hl)
    rintro _ ⟨vk, rfl, hvk⟩
    apply WP.spec_bind (hvk.encrypt _)
    rintro _ rfl
    simp only [lift, bind_ok, low.aarch64.ghash.GhashTable.new, htok, Std.bind_assoc]
    apply WP.spec_bind (ghashNeon.new_spec _)
    intro t ht
    refine (WP.spec_ok _).mpr ⟨.neon hvk ?_, trivial⟩
    rw [ht, blockBE_to_be, from_be_eq, load_store, load_zero]
  | some tok =>
    obtain ⟨o, ho⟩ := hvg tok htok
    have hhw : RunsAesHw := ⟨⟨e,he⟩,tok,htok⟩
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
    obtain ⟨t, ht, htf, -, hcell⟩ := pmull.ghash_table_new_spec
      (core.num.U128.from_be_bytes (storeBytes (aesEncrypt alg kw (mkfour 0 0 0 0)))) tok htok o ho
    simp only [lift, bind_ok, ht, WP.spec_ok]
    refine ⟨.hw hwk_is ?_, Or.inl (by rw [hcell]; rfl)⟩
    rw [from_be_eq, load_store] at htf
    exact htf

private theorem clone_array_eq {T : Type} {N : Usize} (inst : core.clone.Clone T)
    (a : Std.Array T N) (h : ∀ x, inst.clone x = ok x) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨_, he, rfl⟩ := vpaes.ok_of_spec (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact he

/-- Cloning the crypto extension's key gives it back. -/
theorem hw_key_clone_spec (hk : low.aarch64.aes.HwKey) :
    low.aarch64.aes.HwKey.Insts.CoreCloneClone.clone hk ⦃ hk' => hk' = hk ⦄ := by
  cases hk <;>
    unfold low.aarch64.aes.HwKey.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey128.Insts.CoreCloneClone.clone
      low.aarch64.aes.AesKey192.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey256.Insts.CoreCloneClone.clone <;>
    step* <;>
    first | (intro x _; exact clone_array_eq core.clone.CloneU8 x fun _ => rfl) | (subst_vars; rfl)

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
  obtain ⟨key, gh⟩ := g
  obtain ⟨hp, hc⟩ := hg
  dsimp only at hp hc
  cases hp with
  | neon hkey ht =>
    unfold mid.aes_gcm.AesGcm.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey.Insts.CoreCloneClone.clone
      low.aarch64.ghash.GhashTable.Insts.CoreCloneClone.clone
    simp only [Std.bind_assoc]
    apply WP.spec_bind (vpaes.clone_spec _)
    rintro _ rfl
    simp only [bind_ok]
    apply WP.spec_bind (ghashNeon.clone_spec _)
    rintro _ rfl
    exact (WP.spec_ok _).mpr ⟨.neon hkey ht, trivial⟩
  | @hw hk t hhk ht =>
    unfold mid.aes_gcm.AesGcm.Insts.CoreCloneClone.clone low.aarch64.aes.AesKey.Insts.CoreCloneClone.clone
      low.aarch64.ghash.GhashTable.Insts.CoreCloneClone.clone low.aarch64.ghash.PmullTable.Insts.CoreCloneClone.clone
    have ho : core.option.Option.Insts.CoreCloneClone.clone low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone
        t.eight_way = ok t.eight_way := by
      rcases t.eight_way with _ | x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, hsha3]
    simp only [ho, bind_ok, Std.bind_assoc]
    apply WP.spec_bind (hw_key_clone_spec hk)
    rintro _ rfl
    apply WP.spec_bind (core.array.CloneArray.clone_spec _ t.htable fun x _ =>
      clone_array_eq core.clone.CloneU64 x fun _ => rfl)
    rintro _ rfl
    apply WP.spec_bind (hcell t.vg _ hc)
    intro c hc'
    simp only [WP.spec_ok]
    exact ⟨.hw hhk ht, hc'⟩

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

theorem long_neon (k : low.aarch64.vpaes_armv8.VpaesKey) (a l : Usize) :
    low.aarch64.aes_gcm.long_aes192 (.Vpaes k) a l ⦃ r => r = false ⦄ := by
  unfold low.aarch64.aes_gcm.long_aes192
  simp only [low.aarch64.aes_gcm.SHORT_SEAL_BLOCKS, lift, bind_ok]
  step*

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
    (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (haad : aad.length < 2 ^ 61) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.seal_aes192 (.Hw hk) (.Pmull t) nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.aarch64.aes_gcm.seal_aes192
  apply WP.spec_bind (vg_spec hk alg kw hkey t hc _ _ _)
  rintro o (rfl | ⟨vk, rfl, rfl, hr⟩)
  · exact long.tagged_seal_spec _ _ kw _ (.hw hkey ht) nonce aad inout haad hin
  · exact vg_seal_spec vk kw hr nonce aad inout

/-- `seal` is Vale's `gcm_encrypt_LE`. -/
theorem seal_spec (key : low.aarch64.aes.AesKey) (alg : Algorithm) (kw : List (BitVec 32))
    (t : low.aarch64.ghash.GhashTable) (hp : PairFor alg kw key t)
    (hc : CellFor kw t)
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (haad : aad.length < 2 ^ 61) (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.seal key t nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  unfold low.aarch64.aes_gcm.seal
  cases hp with
  | neon hkey ht =>
    apply WP.spec_bind (long_neon _ _ _)
    rintro _ rfl
    exact long.tagged_seal_spec _ _ kw _ (.neon hkey ht) nonce aad inout haad hin
  | @hw hk t hkey ht =>
    apply WP.spec_bind (long_aes192_spec _ _ _)
    intro b _
    cases b
    · exact long.tagged_seal_spec _ alg kw _ (.hw hkey ht) nonce aad inout haad hin
    · exact seal_aes192_spec hk alg kw hkey t ht hc nonce aad inout haad hin

/-- What `open` returns: whether the tag is AES-GCM's, and the plaintext if it
is. -/
def OpensTo (alg : Algorithm) (kw : List (BitVec 32)) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (r : Bool × Slice U8) : Prop :=
  r.2.length = inout.length ∧
    let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
      (bvs tag.val)
    r.1 = out.2 ∧ (out.2 = true → bvs r.2.val = out.1)

/-- The path of `open` that is `tagged` and `ct_equal`. -/
theorem open_tagged_spec (hheld : low.entry.Entry.assert_held = ok ()) (key : low.aarch64.aes.AesKey)
    (alg : Algorithm) (kw : List (BitVec 32))
    (t : low.aarch64.ghash.GhashTable) (hp : PairFor alg kw key t)
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    (do
      let (a, cipher_inout1) ←
        low.aarch64.aes_gcm.tagged false key t nonce aad inout
      let s ← lift (Std.Array.to_slice a)
      let s1 ← lift (Std.Array.to_slice tag)
      let b1 ← low.generic.ct_equal.ct_equal s s1
      ok (b1, cipher_inout1)) ⦃ OpensTo alg kw nonce aad inout tag ⦄ := by
  apply WP.spec_bind (long.tagged_open_spec key _ kw t hp nonce aad inout haad hin)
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
    (hc : VgCellFor t.vg (seqNat32ToSeqNat8LE kw))
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.open_aes192 (.Hw hk) (.Pmull t) nonce aad inout tag ⦃
      OpensTo alg kw nonce aad inout tag ⦄ := by
  unfold low.aarch64.aes_gcm.open_aes192
  apply WP.spec_bind (vg_spec hk alg kw hkey t hc _ _ _)
  rintro o (rfl | ⟨vk, rfl, rfl, hr⟩)
  · exact open_tagged_spec hheld _ _ kw _ (.hw hkey ht) nonce aad inout tag haad hin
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
theorem open_spec (hheld : low.entry.Entry.assert_held = ok ()) (key : low.aarch64.aes.AesKey)
    (alg : Algorithm) (kw : List (BitVec 32))
    (t : low.aarch64.ghash.GhashTable) (hp : PairFor alg kw key t)
    (hc : CellFor kw t)
    (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    low.aarch64.aes_gcm.open key t nonce aad inout tag ⦃
      OpensTo alg kw nonce aad inout tag ⦄ := by
  unfold low.aarch64.aes_gcm.open
  cases hp with
  | neon hkey ht =>
    apply WP.spec_bind (long_neon _ _ _)
    rintro _ rfl
    exact open_tagged_spec hheld _ _ kw _ (.neon hkey ht) nonce aad inout tag haad hin
  | @hw hk t hkey ht =>
    apply WP.spec_bind (long_aes192_spec _ _ _)
    intro b _
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact open_tagged_spec hheld _ alg kw _ (.hw hkey ht) nonce aad inout tag haad hin
    · exact open_aes192_spec hheld hk alg kw hkey t ht hc nonce aad inout tag haad hin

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
  apply WP.spec_bind (seal_spec g.key alg kw g.gh hg.1 hg.2 nonce aad inout haad (by omega))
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
  apply WP.spec_bind (open_spec hheld g.key alg kw g.gh hg.1 hg.2 nonce aad inout tag haad (by omega))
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

end rind.aarch64
