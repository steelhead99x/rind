module
public import Rind.X86_64.AesCbcVaesCorrect
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.LinuxBuild
public import Rind.VgCurve25519
public import VerifiedGarbage.Proof.AesCbc.X86_64.Loop
@[expose] public section

namespace rind.x86_64

open Aeneas Aeneas.Std Result rind.spec
open VG.Proof.AesCbc.X86_64 (W R Iv Dp N blks iv0)
open Rind.X86_64.AesCbcVaes (contract prog)

abbrev CbcBlocks := Slice (Std.Array U8 16#usize)

/-- The bytes of each block in the wrapper's uniquely borrowed slice. -/
def cbcBlockBytes (s : CbcBlocks) : List (List VG.Byte) := s.val.map fun b => bvs b.val

/-- The round count `HwDecKey::schedule` passes to assembly. -/
def vaesCbcRounds : low.x86_64.aes.HwDecKey → Nat
  | .Aes128 _ => 10
  | .Aes192 _ => 12
  | .Aes256 _ => 14

/-- The schedule prefix at the address `HwDecKey::schedule` passes. -/
def vaesCbcSchedule : low.x86_64.aes.HwDecKey → List VG.Byte
  | .Aes128 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes
  | .Aes192 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes
  | .Aes256 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes

/-- The opaque wrapper performs one call to the checked Linux assembly. The
readable schedule and the uniquely borrowed blocks, local IV copy and local
scratch supply `contract.pre`. The return copies only the blocks back into
the Rust result. `hn` is Rust's bound on any object, `isize::MAX` bytes: it
leaves room in the address space for the blocks beside the schedule, IV,
scratch and stack, so some state meets `contract.pre` and `h` cannot hold
vacuously. -/
axiom vaes_cbc_decrypt_ffi (k : low.x86_64.aes.HwDecKey) (token : low.x86_64.cpu.HaveVaesForAesCbc)
    (iv : Std.Array U8 16#usize) (blocks : CbcBlocks) (hlinux : LinuxBuild) (hn : 16 * blocks.length ≤ Usize.max / 2)
    (Q : CbcBlocks → Prop)
    (h : ∀ s : Rind.X86_64.State, contract.pre s →
      R s.vg = vaesCbcRounds k →
      VG.Spec.Aes.bytesAt s.vg.mem (W s.vg) (16 * (R s.vg + 1)) = vaesCbcSchedule k →
      iv0 s.vg = bvs iv.val → blks s.vg = cbcBlockBytes blocks →
      VG.WP Rind.X86_64.isa prog s fun t =>
        ∀ r, cbcBlockBytes r = VG.Spec.Cbc.blocksAt t.vg.mem (Dp s.vg) (N s.vg) → Q r) :
    low.x86_64.aes_cbc.vaes_decrypt k token iv blocks ⦃ r => Q r ⦄

/-- The wrapper computes the CBC contract for the key whose transformed
schedule it reads. -/
theorem vaes_cbc_decrypt_spec (k : low.x86_64.aes.HwDecKey) (token : low.x86_64.cpu.HaveVaesForAesCbc)
    (iv : Std.Array U8 16#usize) (blocks : CbcBlocks) (hlinux : LinuxBuild) (hn : 16 * blocks.length ≤ Usize.max / 2)
    (key : List VG.Byte) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (hr : vaesCbcRounds k = VG.Spec.Aes.rounds (key.length / 4))
    (hs : vaesCbcSchedule k = Rind.Spec.Cbc.invExpandKey (vaesCbcRounds k) (VG.Spec.Aes.expandKey key)) :
    low.x86_64.aes_cbc.vaes_decrypt k token iv blocks ⦃ r => cbcBlockBytes r =
      VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (bvs iv.val) (cbcBlockBytes blocks) ⦄ := by
  apply vaes_cbc_decrypt_ffi k token iv blocks hlinux hn
  intro s hp hround hsch hiv hblocks
  refine VG.WP.mono (Rind.X86_64.AesCbcVaes.correct s hp) fun t ht r hout => ?_
  have hkey : Rind.Spec.Cbc.InvKeySchedule s.vg.mem (W s.vg) (R s.vg) key :=
    ⟨hk, hround.trans hr, by rw [hround] at hsch ⊢; exact hsch.trans hs⟩
  change (∀ key, Rind.Spec.Cbc.InvKeySchedule s.vg.mem (W s.vg) (R s.vg) key →
      VG.Spec.Cbc.blocksAt t.vg.mem (Dp s.vg) (N s.vg) =
        VG.Spec.Cbc.decrypt (VG.Spec.Cbc.aesInv key) (iv0 s.vg) (blks s.vg) ∧ _) ∧ _ at ht
  rw [hout, (ht.1 key hkey).1, hiv, hblocks]

end rind.x86_64
