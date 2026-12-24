module
import Rind.Asm
import VerifiedGarbage.Proof.Framework.Mem
public import Rind.ExecWitness
public import Rind.HypothesisWitness
public import Rind.X86_64.VpaesModesFfi
public import Rind.X86_64.VpaesCt
public import Rind.X86_64.VpaesWitness
public import Rind.X86_64.GhashSsse3Ffi
@[expose] public section

namespace rind.x86_64.witness.ssse3
open VG Rind.X86_64 Rind.X86_64.Vpaes Rind.X86_64.Vpaes.Witness rind.vale rind.simd
open VG.X86_64 (Reg XReg)

theorem preheat_spec : hypotheses_of% Vpaes.preheat_spec :=
  ⟨zero, (tables _ _ _ _).constants, trivial⟩

theorem smear_spec : hypotheses_of% Vpaes.smear_spec := ⟨zero, rfl, trivial⟩

theorem transform_spec : hypotheses_of% Vpaes.transform_spec :=
  ⟨zero, row 0, row 1, rfl, (tables _ _ _ _).constants 0 (by decide),
    (tables _ _ _ _).constants 1 (by decide), trivial⟩

theorem low_round_spec : hypotheses_of% Vpaes.low_round_spec :=
  ⟨window (encode (replicateWord 0)) (encode 0), 0, 0, (tables _ _ _ _).constants, hot .., rfl, rfl, trivial⟩

theorem round_spec : hypotheses_of% Vpaes.round_spec :=
  ⟨window (encode 0) (encode 0), 0, 0, 0, by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem mangle_spec : hypotheses_of% Vpaes.mangle_spec :=
  ⟨start (fun _ => 0) (fun | .rdx => 4096 | .r10 => 304 | _ => 0),
    false, 0, by decide, (tables _ _ _ _).constants, rfl, rfl, rfl, rfl, by decide +kernel, trivial⟩

theorem expand128 : hypotheses_of% Vpaes.expand128 :=
  let v := encode (roundKey .AES_128 key 0)
  ⟨window v v, key, 0, by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem expand192 : hypotheses_of% Vpaes.expand192 :=
  let k := List.replicate 6 (0#32)
  ⟨window (encode 0) (encode (rind.vale.key192 k 0)), k, 0, by decide, 0,
    (tables _ _ _ _).constants, hot .., rfl, by decide +kernel, rfl, rfl, trivial⟩

theorem expand192_tail : hypotheses_of% Vpaes.expand192_tail :=
  let k := List.replicate 6 (0#32)
  let s := window 0 (encode (rind.vale.key192 k 1))
  ⟨{s with vg := s.vg.setXmm .xmm6 (encode (tail192 k 0))}, k, 0, rfl, rfl, trivial⟩

theorem expand256_even : hypotheses_of% Vpaes.expand256_even :=
  let k := List.replicate 8 (0#32)
  ⟨window (encode (roundKey .AES_256 k 1)) (encode (roundKey .AES_256 k 0)), k, 0,
    by decide, (tables _ _ _ _).constants, hot .., rfl, rfl, rfl, trivial⟩

theorem expand256_odd : hypotheses_of% Vpaes.expand256_odd :=
  let k := List.replicate 8 (0#32)
  ⟨window (VG.X86_64.shufDwords (encode (roundKey .AES_256 k 2)) 0xff)
    (encode (roundKey .AES_256 k 1)), k, 0, (tables _ _ _ _).constants, hot .., rfl, rfl, trivial⟩

theorem transform_encode : hypotheses_of% Vpaes.transform_encode := ⟨0, trivial⟩
theorem transform_decode : hypotheses_of% Vpaes.transform_decode := transform_encode
theorem transform_inverse : hypotheses_of% Vpaes.transform_inverse := transform_encode
theorem substitute_encode : hypotheses_of% Vpaes.substitute_encode := transform_encode
theorem backwardKey_encode : hypotheses_of% Vpaes.backwardKey_encode := transform_encode
theorem substitute_double : hypotheses_of% Vpaes.substitute_double := ⟨0, 0, by decide, trivial⟩
theorem substitute_last : hypotheses_of% Vpaes.substitute_last := substitute_double
theorem inverse_substitute : hypotheses_of% Vpaes.inverse_substitute := substitute_double
theorem byte_forwardKey : hypotheses_of% Vpaes.byte_forwardKey := substitute_double
theorem byte_permute : hypotheses_of% Vpaes.byte_permute := ⟨0, 0, 0, by decide, by decide, trivial⟩
theorem inverse_mask : hypotheses_of% Vpaes.inverse_mask := ⟨0, by decide, trivial⟩
theorem encrypt_result : hypotheses_of% Vpaes.encrypt_result := ⟨.AES_128, key, 0, trivial⟩
theorem decrypt_result : hypotheses_of% Vpaes.decrypt_result := encrypt_result

theorem encrypt_core_spec : hypotheses_of% Vpaes.encrypt_core_spec :=
  ⟨core false, ready false, trivial⟩

theorem decrypt_core_spec : hypotheses_of% Vpaes.decrypt_core_spec :=
  ⟨core true, ready true, (live true).finalPtr, trivial⟩

theorem encrypt_core_2x_spec : hypotheses_of% Vpaes.encrypt_core_2x_spec :=
  ⟨core false, ⟨(live false).schedule, rfl, rfl⟩, trivial⟩

theorem encrypt_spec : hypotheses_of% Vpaes.encrypt_spec := ⟨_, _, block false, trivial⟩
theorem decrypt_spec : hypotheses_of% Vpaes.decrypt_spec := ⟨_, _, block true, trivial⟩

theorem ctr_spec : hypotheses_of% Vpaes.ctr_spec := ⟨_, modeValid 1, rfl, trivial⟩

theorem cbc_spec : hypotheses_of% Vpaes.cbc_spec := ⟨_, _, cbcCall, trivial⟩

private def output : Stack := ⟨131072, 0, [⟨4096, 240⟩, ⟨4336, 4⟩]⟩

private def setup : KeyCall :=
  let s := start (fun _ => 0)
    (fun | .rdi => 1024 | .rsi => 128 | .rdx => 4096 | .r8 => 48 | _ => 0)
  ⟨{s with vg := {s.vg with wr := output.writes}}, output, .AES_128, key⟩

private def writer : Writer := ⟨setup.start, output, 4096, key, false⟩

private theorem layout : setup.Valid := by
  have tab : Tables setup.start := by
    intro i hi
    exact tables (fun _ => 0)
      (fun | .rdi => 1024 | .rsi => 128 | .rdx => 4096 | .r8 => 48 | _ => 0) 0 0 i hi
  have limits : ∀ r ∈ setup.changes, 4096 ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ 131072 := by
    decide +kernel
  refine ⟨⟨⟨rfl, rfl⟩, by decide, rfl, by decide, by decide, ?_, tab,
    fun r hr => apart (limits r hr).1 (limits r hr).2⟩,
    ⟨⟨⟨by decide, by decide +kernel⟩,
      fun r hr => separate (limits r hr).1 (limits r hr).2 (by decide)⟩,
      (by intro h; cases h), (by intro h; cases h)⟩⟩
  intro r hr slot hs
  have h : r.base.toNat + r.len ≤ 4340 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  have k : 131056 ≤ slot.base.toNat ∧ slot.base.toNat + slot.len ≤ 131072 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  intro a ha hb
  simp only [Region.Contains, BitVec.toNat_sub] at ha hb
  omega

private theorem beginSchedule : writer.Start .AES_128 := by
  have sub : ∀ r ∈ writer.changes, r ∈ setup.changes := by decide +kernel
  exact ⟨⟨⟨layout.stack, by decide⟩, layout.array, layout.sep _ (by decide) _ (by decide),
    layout.tables, fun r hr => layout.apart r (sub r hr)⟩,
    ⟨⟨layout.input.first.1, fun r hr => layout.input.first.2 r (sub r hr)⟩,
      (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl, rfl, rfl⟩

theorem schedule_core_spec : hypotheses_of% Vpaes.schedule_core_spec := ⟨_, _, beginSchedule, trivial⟩
theorem set_encrypt_key_spec : hypotheses_of% Vpaes.set_encrypt_key_spec := ⟨_, layout, trivial⟩
theorem set_decrypt_key_spec : hypotheses_of% Vpaes.set_decrypt_key_spec := set_encrypt_key_spec

private theorem zeroRows : rind.x86_64.ssse3.TableRows 0 (fun _ => 0) := by
  intro i hi j hj
  have h : rind.x86_64.ssse3.multiple 0 j = 0 := by
    simp only [rind.x86_64.ssse3.multiple, show rind.x86_64.ssse3.next 0 = 0 by decide +kernel, ite_self]; rfl
  rw [h]
  simp [byte]

theorem product_spec : hypotheses_of% rind.x86_64.ssse3.product_spec := ⟨0, _, _, zeroRows, trivial⟩

private def hashState : State :=
  {zero with vg := {zero.vg with
    gpr := fun | .rdi => 4096 | .rcx => 16 | .rdx => 1024 | _ => 0
    syms := fun n => if n = GhashSsse3.reverseName then 512 else 528
    mem := memory fun i => if i = 32 then rind.x86_64.ssse3.rev
      else if i = 33 then rind.x86_64.ssse3.mask else 0}}

private theorem hashCall : rind.x86_64.ssse3.Call hashState (fun _ => 0) 0 [0] := by
  refine ⟨by decide +kernel, by decide, ?_, ⟨by decide +kernel, trivial⟩, rfl,
    by decide, ⟨by decide, by decide +kernel⟩, ⟨by decide, by decide +kernel⟩⟩
  intro i hi
  change Ssse3.ReadRow hashState (0#64 + shiftIndex i) 0
  rw [BitVec.zero_add]
  refine ⟨?_, Read.load ⟨⟨⟨0,4096⟩, List.mem_cons_self .., ?_⟩, ?_⟩⟩
  · simp only [shiftIndex, BitVec.toNat_ofNat]; omega
  · change (shiftIndex i - 0).toNat + 16 ≤ 4096
    simp only [sub_zero, shiftIndex, BitVec.toNat_ofNat]; omega
  · exact (read (fun j => if j = 32 then rind.x86_64.ssse3.rev
      else if j = 33 then rind.x86_64.ssse3.mask else 0) i (by omega)).trans
      (by simp [show i ≠ 32 by omega, show i ≠ 33 by omega])

theorem ghash_spec : hypotheses_of% rind.x86_64.ssse3.ghash_spec :=
  ⟨_, _, _, _, _, hashCall, zeroRows, trivial⟩

section
open Aeneas Aeneas.Std Result rind.x86_64.aes
open low.x86_64.ghash_ssse3_x86_64

private abbrev bytes := Array.repeat 16#usize 0#u8
private abbrev blocks := (Array.repeat 1#usize bytes).to_slice
abbrev cpu := ∃ ss, low.x86_64.cpu.HaveSsse3.check = ok (some ss)

theorem table_new_spec (h : cpu) : hypotheses_of% rind.x86_64.ssse3.table_new_spec := by
  obtain ⟨ss, _⟩ := h
  exact ⟨bytes, ss, trivial⟩

theorem new_hashes (h : cpu) : hypotheses_of% rind.x86_64.ssse3.new_hashes := table_new_spec h

private theorem table (h : cpu) : ∃ t, rind.x86_64.ssse3.TableFor (blockBE bytes.val) t := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (rind.x86_64.ssse3.table_new_spec bytes ss)

theorem rows_spec (h : cpu) : hypotheses_of% rind.x86_64.ssse3.TableFor.rows := by
  obtain ⟨t, ht⟩ := table h
  exact ⟨_, t, ht, 0, by decide, 0, by decide, trivial⟩

theorem hashes (h : cpu) : hypotheses_of% ssse3_hashes := by
  obtain ⟨t, ht⟩ := table h
  exact ⟨_, t, rind.x86_64.ssse3.callback ht, trivial⟩

theorem new_spec (h : cpu) : hypotheses_of% vpaes.new_spec := by
  obtain ⟨ss, _⟩ := h
  exact ⟨.AES_128, bytes.to_slice, by decide, ss, trivial⟩

theorem dec_new_spec (h : cpu) : hypotheses_of% vpaes.dec_new_spec := new_spec h

private theorem forward (h : cpu) :
    ∃ k, vpaes.KeyIs .AES_128 (seqNat8ToSeqNat32LE (bvs bytes.val)) k := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (vpaes.new_spec .AES_128 bytes.to_slice (by decide) ss)

private theorem inverse (h : cpu) :
    ∃ k, vpaes.DecKeyIs .AES_128 (seqNat8ToSeqNat32LE (bvs bytes.val)) k := by
  obtain ⟨ss, _⟩ := h
  exact Aeneas.Std.WP.spec_exists (vpaes.dec_new_spec .AES_128 bytes.to_slice (by decide) ss)

theorem encrypt (h : cpu) : hypotheses_of% vpaes.KeyIs.encrypt := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, trivial⟩

theorem decrypt (h : cpu) : hypotheses_of% vpaes.DecKeyIs.decrypt := by
  obtain ⟨k, hk⟩ := inverse h
  exact ⟨_, _, k, hk, bytes, trivial⟩

theorem cbc_encrypt (h : cpu) : hypotheses_of% vpaes.KeyIs.cbc_encrypt := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, blocks, (show 16 ≤ Usize.max / 2 by scalar_tac), trivial⟩

theorem cbc_decrypt (h : cpu) : hypotheses_of% vpaes.DecKeyIs.cbc_decrypt := by
  obtain ⟨k, hk⟩ := inverse h
  exact ⟨_, _, k, hk, bytes, blocks, (show 16 ≤ Usize.max / 2 by scalar_tac), trivial⟩

theorem ctr32 (h : cpu) : hypotheses_of% vpaes.KeyIs.ctr32 := by
  obtain ⟨k, hk⟩ := forward h
  exact ⟨_, _, k, hk, bytes, blocks, by decide, trivial⟩

end

-- The trace theorems quantify over executions. Run each program on
-- writable buffers separated from the stack and the public round count.
open rind.witness rind.x86_64.ssse3

private theorem agree {names a} {s : State} : taint.Agree names a s s := by
  simp [taint.Agree, taint.AgreeV]

private def runState (d c : Addr) : State where
  lo := 65536
  vg := { gpr := fun
            | .rsp => 131072 | .rdx => d | .rcx => c | .r8 => 4128
            | .r10 | .r11 => 0 | .r9 => 1 | _ => 4096
          cf := none, zf := none, sf := none, of := none
          mem := fun x => if x = 2288 then 9 else 0
          rd := [⟨0,4096⟩], wr := stack.writes }

private theorem readOnly {d c r} (h : (runState d c).vg.gpr r = 2048) :
    ReadOnly r (runState d c) := by
  refine ⟨by exact (show 8 ≤ 131072 by decide), rfl, ?_⟩
  rw [h]
  intro a ha
  exact separate (bounds false 2048 a ha).1 (bounds false 2048 a ha).2 (by decide)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ghash_ct : hypotheses_of% rind.x86_64.ssse3.ghash_ct :=
  pairedRun (M := Rind.X86_64.isa) hashState 40 trivial agree (by decide +kernel)

theorem preheat_ct : hypotheses_of% rind.x86_64.ssse3.preheat_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem transform_ct : hypotheses_of% rind.x86_64.ssse3.transform_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem smear_ct : hypotheses_of% rind.x86_64.ssse3.smear_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem low_round_ct : hypotheses_of% rind.x86_64.ssse3.low_round_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem round_ct : hypotheses_of% rind.x86_64.ssse3.round_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem mangle_ct : hypotheses_of% rind.x86_64.ssse3.mangle_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 4096 0) 40 trivial agree (by decide +kernel)

theorem schedule_ct : hypotheses_of% rind.x86_64.ssse3.schedule_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem set_encrypt_key_ct : hypotheses_of% rind.x86_64.ssse3.set_encrypt_key_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem set_decrypt_key_ct : hypotheses_of% rind.x86_64.ssse3.set_decrypt_key_ct :=
  pairedRun (M := Rind.X86_64.isa) setup.start 40 trivial agree (by decide +kernel)

theorem encrypt_core_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_core_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem encrypt_core_2x_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_core_2x_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem decrypt_core_ct : hypotheses_of% rind.x86_64.ssse3.decrypt_core_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 trivial ⟨agree, rfl⟩ (by decide +kernel)

theorem encrypt_ct : hypotheses_of% rind.x86_64.ssse3.encrypt_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem decrypt_ct : hypotheses_of% rind.x86_64.ssse3.decrypt_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 2048 0) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem ctr_ct : hypotheses_of% rind.x86_64.ssse3.ctr_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 1 2048) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

theorem cbc_ct : hypotheses_of% rind.x86_64.ssse3.cbc_ct :=
  pairedRun (M := Rind.X86_64.isa) (runState 16 2048) 40 (readOnly rfl) ⟨agree, rfl⟩ (by decide +kernel)

end rind.x86_64.witness.ssse3
