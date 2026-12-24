module
public import Rind.X86_64.Kraken.Compare
public import Rind.X86_64.Kraken.Keccak
public import Rind.X86_64.Kraken.Leakage
public import Rind.X86_64.Kraken.Rsa
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.Kraken.Vpaes
public import Rind.X86_64.Kraken.Zeroing
public import Rind.X86_64.Taint
public import Rind.X86_64.VpaesCt

/-!
# What the observer sees of a bound routine

The observer is unaudited, so these claims stay apart from `Grounded`.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

/-- The observer cannot tell apart two runs that agree on the public inputs,
wherever the linker puts the routine. -/
def Oblivious (N : Needs) (code : VG.Prog isa) (Pre : State → Prop) (Pub : State → State → Prop) : Prop :=
  ∀ (S : Site N (library code) (text code)) {s₁ s₂ k₁ k₂}, Enters S code s₁ k₁ → Enters S code s₂ k₂ →
    Pre s₁ → Pre s₂ → Pub s₁ s₂ → ∃ trace t₁ t₂,
      Observes S.program S.start S.stop k₁ t₁ trace ∧ Observes S.program S.start S.stop k₂ t₂ trace

theorem oblivious {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post Pub : State → State → Prop}
    (g : Grounded N code Pre Post) (noCL : code.all quiet = true)
    (ct : VG.ConstantTime isa Pre Pub code) (public_ : ∀ {s t} U V, Pub s t → Pub (fed s U) (fed t V)) :
    Oblivious N code Pre Pub := by
  intro S s₁ s₂ k₁ k₂ h₁ h₂ p₁ p₂ eq
  have runs {s} (pre : Pre s) (U) : ∃ l t, VG.Exec isa code (fed s U) l t ∧ Pre (fed s U) :=
    have ⟨l, t, e, _⟩ := g.source _ (g.blind.pre U pre)
    ⟨l, t, e, g.blind.pre U pre⟩
  exact Text.constantTime g.runs S ct noCL (fun U V => public_ U V eq) (runs p₁) (runs p₂) h₁.same h₂.same
    h₁.link h₂.link h₁.clear h₂.clear

/-- info: 'Rind.X86_64.Ground.oblivious' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oblivious

namespace Zeroing
open taint

/-- A zeroing call's pointer and length are public. What it writes is zeros. -/
def Pub (s t : State) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi

theorem constantTime (avx : Bool) : VG.ConstantTime isa Pre Pub (Rind.X86_64.Zero.prog avx) := by
  have checked : (check [] (Rind.X86_64.Zero.prog avx) (taint.entry [.rdi, .rsi])).isSome = true := by
    cases avx <;> decide +kernel
  intro _ _ _ _ _ _ _ _ ⟨rdi, rsi⟩
  refine constantTime_of_regs checked _ _ _ _ _ _ trivial trivial ?_
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

end Zeroing

set_option maxRecDepth 100000

theorem zero_bytes_oblivious (avx : Bool) :
    Oblivious {} (Rind.X86_64.Zero.prog avx) Zeroing.Pre Zeroing.Pub :=
  oblivious (zero_bytes avx) (by cases avx <;> decide +kernel) (Zeroing.constantTime avx) fun _ _ h => h

theorem ct_compare_16_oblivious : Oblivious {} Compare.fixed compare.FixedPre fun _ _ => True :=
  oblivious ct_compare_16 (by decide +kernel) compare.ct_compare_16_correct.2.1 fun _ _ h => h

theorem ct_compare_bytes_oblivious : Oblivious {} Compare.bytes compare.Pre compare.Pub :=
  oblivious ct_compare_bytes (by decide +kernel) compare.ct_compare_bytes_correct.2.1 fun _ _ h => h

theorem bn_mul_mont_nohw_oblivious : Oblivious { stack := true } MontNohw.prog montNohw.Pre mul4x.Pub :=
  oblivious bn_mul_mont_nohw (by decide +kernel) montNohw.bn_mul_mont_nohw_correct.2.1 fun _ _ h => h

theorem rsaz_1024_norm2red_avx2_oblivious :
    Oblivious {} RsazNorm2Red.prog rsaz_norm2red.PreAny rsaz_norm2red.Pub :=
  oblivious rsaz_1024_norm2red_avx2 (by decide +kernel) rsaz_norm2red.constant_time fun _ _ h => h

theorem rsaz_1024_red2norm_avx2_oblivious :
    Oblivious {} RsazRed2Norm.prog rsaz_red2norm.PreAny rsaz_red2norm.Pub :=
  oblivious rsaz_1024_red2norm_avx2 (by decide +kernel) rsaz_red2norm.constant_time fun _ _ h => h

theorem keccak4x_permute_oblivious :
    Oblivious { stack := true } KeccakPermute.prog keccakPermute.Pre keccakPermute.Public :=
  oblivious keccak4x_permute (by decide +kernel) keccakPermute.permute_correct.2.1 fun _ _ h => h

theorem keccak_digests4_oblivious :
    Oblivious {} KeccakLanes.digests4 (keccakLanes.Pre 800 128) keccakLanes.Public :=
  oblivious keccak_digests4 (by decide +kernel) keccakLanes.digests4_correct.2.1 fun _ _ h => h

theorem keccak_digests8_oblivious :
    Oblivious {} KeccakLanes.digests8 (keccakLanes.Pre 1088 256) keccakLanes.Public :=
  oblivious keccak_digests8 (by decide +kernel) keccakLanes.digests8_correct.2.1 fun _ _ h => h

theorem sha256_block_data_order_nohw_oblivious :
    Oblivious { symbols := ["K256"], stack := true } (Sha2.prog .scalar256)
      (sha2asm.Pre .scalar256) (sha2asm.Pub .scalar256) :=
  oblivious sha256_block_data_order_nohw (by decide +kernel) sha2asm.sha256_block_data_order_nohw_correct.2.1
    fun _ _ h => h

theorem sha256x8_compress_oblivious : Oblivious { stack := true } Sha256x8.prog sha256x8.Pre sha256x8.Public :=
  oblivious sha256x8_compress (by decide +kernel) sha256x8.compress_correct.2.1 fun _ _ h => h

theorem sha512_block_data_order_nohw_oblivious :
    Oblivious { symbols := ["K512"], stack := true } (Sha2.prog .scalar512)
      (sha2asm.Pre .scalar512) (sha2asm.Pub .scalar512) :=
  oblivious sha512_block_data_order_nohw (by decide +kernel) sha2asm.sha512_block_data_order_nohw_correct.2.1
    fun _ _ h => h

/-! ## vpaes

The key, the tables' contents, the blocks and every vector register may
differ. Addresses, lengths and the schedule's round count may not. -/

section Vpaes
open Rind.X86_64.Vpaes Rind.X86_64.Ground.Vpaes ssse3 taint

private theorem restrict {code : VG.Prog isa} {P Pre : State → Prop} {Pub} (ct : VG.ConstantTime isa P Pub code)
    (h : ∀ s, Pre s → P s) : VG.ConstantTime isa Pre Pub code :=
  fun s t _ _ _ _ hs ht => ct s t _ _ _ _ (h s hs) (h t ht)

private theorem always {code : VG.Prog isa} {Pre : State → Prop} {Pub}
    (ct : VG.ConstantTime isa (fun _ => True) Pub code) : VG.ConstantTime isa Pre Pub code :=
  restrict ct fun _ _ => trivial

/-- An entry's own stack slot and buffers miss the schedule's round count. -/
private theorem readOnly {c : Cipher} {dec r} (h : c.Valid dec) (bare : c.stack.size = 0)
    (ptr : c.start.vg.gpr r = c.ptr) : ReadOnly r c.start := by
  have room := h.stack.room
  refine ⟨by rw [h.stack.sp]; omega, by rw [h.stack.wr, h.stack.sp, Stack.writes, bare]; rfl, ?_⟩
  rw [h.stack.wr, h.stack.sp, ptr]
  exact h.separate

theorem vpaes_preheat_oblivious :
    Oblivious needs preheat Constants (taint.Agree [constsName] (taint.entry [])) :=
  oblivious vpaes_preheat (by decide +kernel) (always preheat_ct) fun _ _ h => h

theorem vpaes_schedule_transform_oblivious :
    Oblivious needs scheduleTransform (Covered Pair.start Pair.Ready) (taint.Agree [] (taint.entry [.r11])) :=
  oblivious vpaes_schedule_transform (by decide +kernel) (always transform_ct) fun _ _ h => h

theorem vpaes_schedule_mangle_oblivious :
    Oblivious needs scheduleMangle (Covered Mangle.start Mangle.Ready)
      (taint.Agree [constsName] (taint.entry [.rdx, .rcx, .r8, .r10])) :=
  oblivious vpaes_schedule_mangle (by decide +kernel) (always mangle_ct) fun _ _ h => h

theorem vpaes_encrypt_core_oblivious :
    Oblivious needs encryptCore (Covered Core.start fun c => c.Ready (encKey c.alg c.key)) CorePublic :=
  oblivious vpaes_encrypt_core (by decide +kernel) (always encrypt_core_ct) fun _ _ h => h

theorem vpaes_encrypt_core_2x_oblivious :
    Oblivious needs encryptCore2x (Covered Core.start Core.PairReady) CorePublic :=
  oblivious vpaes_encrypt_core_2x (by decide +kernel) (always encrypt_core_2x_ct) fun _ _ h => h

theorem vpaes_decrypt_core_oblivious :
    Oblivious needs decryptCore (Covered Core.start DecryptReady) CorePublic :=
  oblivious vpaes_decrypt_core (by decide +kernel) (always decrypt_core_ct) fun _ _ h => h

theorem vpaes_encrypt_oblivious :
    Oblivious needs encrypt (Covered (·.cipher.start) (Single.Ready false))
      (Public .rdx [.rsp, .rdi, .rsi, .rdx]) :=
  oblivious vpaes_encrypt (by decide +kernel)
    (restrict encrypt_ct fun _ ⟨_, e, h⟩ => e ▸ readOnly h.valid.toValid h.bare h.valid.ptr) fun _ _ h => h

theorem vpaes_decrypt_oblivious :
    Oblivious needs decrypt (Covered (·.cipher.start) (Single.Ready true))
      (Public .rdx [.rsp, .rdi, .rsi, .rdx]) :=
  oblivious vpaes_decrypt (by decide +kernel)
    (restrict decrypt_ct fun _ ⟨_, e, h⟩ => e ▸ readOnly h.valid.toValid h.bare h.valid.ptr) fun _ _ h => h

theorem vpaes_ctr32_encrypt_blocks_oblivious :
    Oblivious needs ctr32EncryptBlocks (Covered (·.start) CtrReady)
      (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8]) :=
  oblivious vpaes_ctr32_encrypt_blocks (by decide +kernel)
    (restrict ctr_ct fun _ ⟨_, e, h⟩ => e ▸ readOnly h.valid.toValid h.bare h.valid.keyPtr) fun _ _ h => h

theorem vpaes_cbc_encrypt_oblivious :
    Oblivious needs cbcEncrypt (Covered (·.mode.start) Chain.Ready)
      (Public .rcx [.rsp, .rdi, .rsi, .rdx, .rcx, .r8, .r9]) :=
  oblivious vpaes_cbc_encrypt (by decide +kernel)
    (restrict cbc_ct fun _ ⟨_, e, h⟩ => e ▸ readOnly h.valid.mode.toValid h.bare h.valid.mode.keyPtr) fun _ _ h => h

end Vpaes

end Rind.X86_64.Ground
