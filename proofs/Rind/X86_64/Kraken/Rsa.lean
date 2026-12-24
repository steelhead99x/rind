module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.MontNohwProof
public import Rind.X86_64.RsazNorm2RedProof
public import Rind.X86_64.RsazRed2NormProof

/-! The scalar Montgomery product and RSAZ's radix conversions, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

/-- RSAZ's words, 1024 bits, beside its redundant form's forty limbs. -/
def rsazStart (rd wr : List VG.Region) : State where
  vg := { gpr := fun r => if r = .rsi then 1024 else 0, cf := none, of := none, zf := none, sf := none,
          mem := fun _ => 0, rd, wr }
  lo := 0

theorem rsaz_1024_norm2red_avx2 :
    Grounded {} RsazNorm2Red.prog rsaz_norm2red.PreAny
      (fun s t => rsaz_norm2red.Post s t (s.vg.gpr .rdi) (s.vg.gpr .rsi)) :=
  grounded (by decide +kernel) rfl ⟨fun _ ⟨a, b, h⟩ => ⟨a, b, { h with }⟩, fun _ h => { h with }⟩
    (start := rsazStart [⟨1024, 128⟩] [⟨0, 320⟩])
    ⟨⟨0, 1024, rfl, rfl, by decide, by decide, .inl (by decide), .head _, .head _⟩, by decide +kernel⟩ (leaf rfl)
    (fun s ⟨red, norm, h⟩ =>
      have ⟨t, e, post⟩ := rsaz_norm2red.rsaz_1024_norm2red_avx2_correct s red norm h
      ⟨_, t, e, by rw [h.rdi, h.rsi]; exact post⟩)

theorem rsaz_1024_red2norm_avx2 :
    Grounded {} RsazRed2Norm.prog rsaz_red2norm.PreAny
      (fun s t => rsaz_red2norm.Post s t (s.vg.gpr .rdi) (s.vg.gpr .rsi)) :=
  grounded (by decide +kernel) rfl ⟨fun _ ⟨a, b, h⟩ => ⟨a, b, { h with }⟩, fun _ h => { h with }⟩
    (start := rsazStart [⟨1024, 288⟩] [⟨0, 128⟩])
    ⟨⟨0, 1024, rfl, rfl, by decide, by decide, .inl (by decide), .head _, .head _, by decide +kernel⟩,
      by decide +kernel⟩ (leaf rfl)
    (fun s ⟨norm, red, h⟩ =>
      have ⟨t, e, post⟩ := rsaz_red2norm.rsaz_1024_red2norm_avx2_correct s norm red h
      ⟨_, t, e, by rw [h.rdi, h.rsi]; exact post⟩)

theorem bn_mul_mont_nohw :
    Grounded { stack := true } MontNohw.prog montNohw.Pre montNohw.Post :=
  grounded (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := mul4x.witness)
    ⟨montNohw.pre_witness, by decide +kernel⟩ (leaf rfl) montNohw.bn_mul_mont_nohw_correct.1

/-- info: 'Rind.X86_64.Ground.rsaz_1024_norm2red_avx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsaz_1024_norm2red_avx2

/-- info: 'Rind.X86_64.Ground.rsaz_1024_red2norm_avx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsaz_1024_red2norm_avx2

/-- info: 'Rind.X86_64.Ground.bn_mul_mont_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bn_mul_mont_nohw

end Rind.X86_64.Ground
