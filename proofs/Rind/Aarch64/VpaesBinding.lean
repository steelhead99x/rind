module
public import Rind.Abi
public import Rind.BytesLayout
public import Rind.GcmSpec
public import Rind.Aarch64.Aes.AssemblyExternal
public import Rind.Aarch64.GhashNeonLayout
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailMachineLayout
public import Rind.Aarch64.VpaesLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# AAPCS64 bindings for vpaes setup, blocks and modes, and NEON GHASH

The projections read the translated fields of the repr(C) key and table
types. A setup call returns the low 32 bits of x0 and the schedule it
stores at x2. A block call reads x0 and stores x1, equal for in-place
decryption. CTR passes the block count in x2 and CBC the byte count; only
CBC writes the wrapper's local IV copy. GHASH folds blocks into its
accumulator in place. These eight opaque adapters are the only Rust calls
the bindings assume.

```rust
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct VpaesKey {
    rd_key: [u32; 60],
    rounds: u32,
}

#[repr(C, align(16))]
pub(crate) struct VpaesDecKey {
    rd_key: [u32; 60],
    rounds: u32,
}

unsafe fn set_encrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesKey) -> i32 {
    // SAFETY: the caller checked the key length. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "C" vpaes_set_encrypt_key(key.as_ptr(), bits, out)) }
}

unsafe fn set_decrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesDecKey) -> i32 {
    // SAFETY: the caller checked the key length. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "C" vpaes_set_decrypt_key(key.as_ptr(), bits, out)) }
}

unsafe fn encrypt_asm(key: &VpaesKey, block: &[u8; 16], out: &mut [u8; 16]) {
    // SAFETY: both buffers hold one block and the key is an expanded schedule.
    unsafe { asm_call!(unsafe extern "C" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), key)) }
}

unsafe fn decrypt_asm(key: &VpaesDecKey, inout: &mut [u8; 16]) {
    let io = inout.as_mut_ptr();
    // SAFETY: the assembly accepts an in-place block and an expanded schedule.
    unsafe { asm_call!(unsafe extern "C" vpaes_decrypt(io, io, key)) }
}

unsafe fn ctr32_asm(key: &VpaesKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the assembly accepts in-place blocks and an expanded schedule.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_ctr32_encrypt_blocks(io, io, inout.len(), key, ivec))
    }
}

unsafe fn cbc_asm<K>(
    blocks: &mut [[u8; 16]],
    bytes: usize,
    key: &K,
    ivec: &mut [u8; 16],
    enc: i32,
) {
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `bytes` readable and writable bytes and `key` is the matching schedule.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_cbc_encrypt(
            io, io, bytes, (key as *const K).cast(), ivec, enc,
        ))
    }
}

#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable([u64; 2]);

unsafe fn init_asm(out: &mut NeonTable, h: &[u64; 2]) {
    // SAFETY: `out` and `h` have the layouts required by the imported routine.
    unsafe { asm_call!(unsafe extern "C" gcm_init_neon(out, h)) }
}

unsafe fn ghash_asm(xi: &mut [u8; 16], table: &NeonTable, input: &[[u8; 16]]) {
    // SAFETY: `input` is a non-empty whole-block slice and the routine permits in-place xi.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_neon(xi, table, input.as_ptr().cast(), size_of_val(input)))
    }
}

```
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm Rind.AArch64.Vpaes

namespace rind.aarch64.vpaes
open rind.aarch64.aes.low.aarch64.vpaes_armv8 (VpaesKey VpaesDecKey)

abbrev Block := Std.Array U8 16#usize

/-- The round count and the 16-byte schedule rows the assembly loads. -/
structure View where
  rounds : BitVec 32
  row : Nat → Quad32
  deriving Inhabited

/-- `VpaesKey.rounds` and consecutive four-word rows of `rd_key`. -/
def encView (k : VpaesKey) : View :=
  ⟨k.rounds.bv, fun i => groupWords (k.rd_key.val.map (·.bv)) (4 * i)⟩

/-- `VpaesDecKey.rounds` and consecutive four-word rows of `rd_key`. -/
def decView (k : VpaesDecKey) : View :=
  ⟨k.rounds.bv, fun i => groupWords (k.rd_key.val.map (·.bv)) (4 * i)⟩

/-- The view holds the schedule the assembly expands for `kw` in direction `d`. -/
def Holds (v : View) (d : Bool) (a : Algorithm) (kw : Words) :=
  v.rounds = BitVec.ofNat 32 (nr a - 1) ∧ ∀ i ≤ nr a, v.row i = expanded d a (keyToRoundKeys a kw) i

def KeyIs (a : Algorithm) (kw : Words) (k : VpaesKey) := Holds (encView k) false a kw

def DecKeyIs (a : Algorithm) (kw : Words) (k : VpaesDecKey) := Holds (decView k) true a kw

/-- The generic CBC adapter takes the schedule matching its direction. -/
inductive CbcSchedule (a : Algorithm) (kw : Words) : {K : Type} → K → Mode → Prop where
  | enc {k} (h : KeyIs a kw k) : CbcSchedule a kw k .enc
  | dec {k} (h : DecKeyIs a kw k) : CbcSchedule a kw k .dec

/-- The key setup writes 244 bytes of schedule and its stack frame. Only the
rows of the schedule, its round count and the low word of x0 are observed. -/
def keyCall {K : Type} (rust : Result (I32 × K)) (view : K → View) (d : Bool) (a : Algorithm)
    (key : Slice U8) : ArmPilot.Routine.CallsCall (I32 × K) :=
  ArmPilot.Routine.callsCall rust (setKey d) (KeyPre a (seqNat8ToSeqNat32LE (bvs key.val)))
    (fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
      abi.Outside [⟨stackKey s, 48⟩, ⟨baseKey s, 244⟩] s.vg.mem u.vg.mem)
    fun s u r => r.1.bv = (u.vg.gpr .x0).setWidth 32 ∧
      (view r.2).rounds = u.vg.mem.read (baseKey s + 240) 4 ∧
      ∀ i ≤ nr a, (view r.2).row i = u.vg.mem.read (rowAddr (baseKey s) i) 16

/-- The schedule at x2 holds the key; the block is read from x0 and
stored at x1, which equals x0 for an in-place decryption. -/
def blockCall (rust : Result Block) (d : Bool) (a : Algorithm) (kw : Words) (b : Block) :
    ArmPilot.Routine.CallsCall Block :=
  ArmPilot.Routine.callsCall rust (blockCode d)
    (fun s => BlockPre d a (keyToRoundKeys a kw) s ∧ s.vg.mem.read (src s) 16 = loadBytes b.val)
    (fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
      abi.Outside [⟨dst s, 16⟩, ⟨frame s, 16⟩] s.vg.mem u.vg.mem)
    fun s u r => loadBytes r.val = u.vg.mem.read (dst s) 16

/-- The blocks at x0 are rewritten in place, and only CBC writes the IV at x4.
An empty call passes a zero count in x2. -/
def modeCall {α : Type} (rust : Result α) (blocksOf : α → Slice Block) (m : Mode) (a : Algorithm)
    (kw : Words) (iv : Block) (blocks : Slice Block) : ArmPilot.Routine.CallsCall α :=
  ArmPilot.Routine.callsCall rust (modeCode m)
    (fun s => if blocks.length = 0 then EmptyPre m s else
      ∃ j : Job, j.start = s ∧ j.mode = m ∧ j.alg = a ∧ j.ks = keyToRoundKeys a kw ∧
        j.n = blocks.length ∧ j.iv0 = loadBytes iv.val ∧
        (∀ i < j.n, j.block i = loadBytes blocks.val[i]!.val) ∧ ModePre j)
    (fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
      abi.Outside (⟨bottom m s, m.depth⟩ :: ⟨s.vg.gpr .x0, 16 * blocks.length⟩ ::
        if m = .ctr then [] else [⟨s.vg.gpr .x4, 16⟩]) s.vg.mem u.vg.mem)
    fun s u result => (blocksOf result).length = blocks.length ∧
      ∀ i < blocks.length, loadBytes (blocksOf result).val[i]!.val =
        u.vg.mem.read (rowAddr (s.vg.gpr .x0) i) 16

end rind.aarch64.vpaes

namespace rind.aarch64.ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon
open rind.aarch64.vpaes (Block)

/-- Two little-endian words as one 16-byte load. -/
def pair (w : Std.Array U64 2#usize) : BitVec 128 := w.val[1]!.bv ++ w.val[0]!.bv

/-- `NeonTable::new` passes its zeroed table at x0 and the key's words at x1. -/
def initCall (h : Std.Array U64 2#usize) : ArmPilot.Routine.SailCall NeonTable where
  rust := init_asm (Std.Array.repeat 2#usize 0#u64) h
  code := init
  entry s := InitPre s ∧ s.vg.mem.read (s.vg.gpr .x1) 16 = pair h
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 16⟩] s.vg.mem u.vg.mem
  output s u r := pair r = u.vg.mem.read (s.vg.gpr .x0) 16

/-- The accumulator at x0, the table at x1, the masks the routine names,
and the byte count in x3 of the blocks at x2. -/
structure Arguments (xi : Block) (t : NeonTable) (bs : Slice Block) (s : S) : Prop where
  wr : InRegions s.vg.wr (s.vg.gpr .x0) 16
  xi : s.vg.mem.read (s.vg.gpr .x0) 16 = loadBytes xi.val
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16
  key : s.vg.mem.read (s.vg.gpr .x1) 16 = pair t
  static : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms masksName) 32
  m1 : s.vg.mem.read (s.vg.syms masksName) 16 = mask12
  m2 : s.vg.mem.read (s.vg.syms masksName + 16) 16 = mask34
  input : Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) (bs.val.map fun b => blockBE b.val)
  count : (s.vg.gpr .x3).toNat = 16 * bs.length

def ghashCall (xi : Block) (t : NeonTable) (bs : Slice Block) :
    ArmPilot.Routine.SailCall Block where
  rust := ghash_asm xi t bs
  code := prog
  entry := Arguments xi t bs
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x0, 16⟩] s.vg.mem u.vg.mem
  output s u r := loadBytes r.val = u.vg.mem.read (s.vg.gpr .x0) 16

end rind.aarch64.ghashNeon
