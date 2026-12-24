module
public import Rind.AssemblyAxiom
public import Rind.BytesLayout
public import Rind.Aarch64.ChaCha20.FunsExternal
public import Rind.Aarch64.ChaCha20Poly1305Layout
public import Rind.Aarch64.SailCallLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.AArch64 rind.spec
open rind.aarch64.chacha20poly1305asm (keyIn nonceIn aadIn msgIn ConstsAt)
open Rind.AArch64.ChaCha20Poly1305 (constsName)

namespace rind.aarch64.chacha20poly1305binding
open rind.aarch64.chacha20

/-!
`admin/prove` checks the Rust calls, which pass `inout` as both the input and
the output, and the `Data` block they build on their own stack: 16-byte
aligned, the key at its start, then the zero counter `Data::new` leaves, then
the nonce at byte 36. `Data::tag` returns the block's first 16 bytes, which
the routine overwrites with the tag. The Rust borrows keep `inout` apart from
`Data` and the constants; the AAD may overlap anything but the 64 bytes below
the stack pointer, which no Rust object or caller's frame holds. A Rust slice
spans fewer than 2^63 bytes, so the AAD does. The AAPCS64 stack pointer is
16-byte aligned.

```rust
fn seal_aws_lc(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    let mut data = Data::new(key, nonce);
    let ptr = inout.as_mut_ptr();
    // SAFETY: `inout` is `inout.len()` readable and writable bytes, which the
    // routine allows to alias exactly, `aad` is `aad.len()` readable bytes,
    // and `data` is the block it reads and writes. rind requires NEON.
    unsafe {
        asm_call!(unsafe extern "C" chacha20_poly1305_seal(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &mut data))
    };
    data.tag()
}

fn open_aws_lc(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    let mut data = Data::new(key, nonce);
    let ptr = inout.as_mut_ptr();
    // SAFETY: as in `seal_aws_lc`.
    unsafe {
        asm_call!(unsafe extern "C" chacha20_poly1305_open(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &mut data))
    };
    data.tag()
}

#[repr(C, align(16))]
struct Data {
    key: [u8; 32],
    counter: u32,
    nonce: [u8; 12],
}

impl Data {
    fn new(key: &[u8; 32], nonce: &[u8; 12]) -> Self {
        Self {
            key: *key,
            // Block 0 keys Poly1305.
            counter: 0,
            nonce: *nonce,
        }
    }

    fn tag(&self) -> [u8; 16] {
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&self.key[..16]);
        tag
    }
}

```
-/

def sealCall (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :=
  low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout

def openCall (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :=
  low.aarch64.chacha20poly1305.open_aws_lc key nonce aad inout

/-- Both calls: `outReg` and `inReg` hold `inout`, `lenReg` its length,
`aadReg` and `aadLenReg` the AAD, and `dataReg` the `Data` block, whose key
starts at byte 0, nonce at byte `nonceAt`, and tag at byte 0 on return. -/
def binding (outReg inReg lenReg aadReg aadLenReg dataReg : Reg) (counterAt nonceAt : Nat)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (s s' : Rind.AArch64.State) (r : Std.Array U8 16#usize × Slice U8) : Binding :=
  let buf : Region := ⟨s.vg.gpr outReg, (s.vg.gpr lenReg).toNat⟩
  let ad : Region := ⟨s.vg.gpr aadReg, (s.vg.gpr aadLenReg).toNat⟩
  let data : Region := ⟨s.vg.gpr dataReg, 48⟩
  let tag : Region := ⟨s.vg.gpr dataReg, 16⟩
  let consts : Region := ⟨s.vg.syms constsName, 64⟩
  let frame : Region := ⟨s.vg.sp - 64#64, 64⟩
  { entry := [s.vg.gpr inReg = s.vg.gpr outReg,
      s.vg.mem.read (s.vg.gpr dataReg + BitVec.ofNat 64 counterAt) 4 = 0, s.vg.sp.toNat % 16 = 0,
      s.vg.rd = [ad, consts], s.vg.wr = [buf, data, frame],
      ∀ a ∈ [buf, ad, data, consts], a.Disjoint frame,
      ∀ a ∈ [data, consts], buf.Disjoint a,
      ConstsAt s.vg.mem (s.vg.syms constsName)]
    frame := [∀ a, ¬ buf.Contains a 1 → ¬ tag.Contains a 1 → ¬ frame.Contains a 1 →
        s'.vg.mem a = s.vg.mem a,
      abiPreserved s.vg s'.vg, s'.x29 = s.x29]
    reads := [⟨Nat, (s.vg.gpr .x4).toNat, (s.vg.gpr aadLenReg).toNat, aad.length⟩,
      ⟨Nat, (s.vg.gpr .x2).toNat, (s.vg.gpr lenReg).toNat, inout.length⟩,
      ⟨List (BitVec 8), keyIn s, memoryBytes s.vg.mem (s.vg.gpr dataReg) 32, bvs key.val⟩,
      ⟨List (BitVec 8), nonceIn s, memoryBytes s.vg.mem (s.vg.gpr dataReg + BitVec.ofNat 64 nonceAt) 12,
        bvs nonce.val⟩,
      ⟨List (BitVec 8), aadIn s, memoryBytes s.vg.mem (s.vg.gpr aadReg) (s.vg.gpr aadLenReg).toNat, bvs aad.val⟩,
      ⟨List (BitVec 8), msgIn s, memoryBytes s.vg.mem (s.vg.gpr outReg) (s.vg.gpr lenReg).toNat, bvs inout.val⟩,
      ⟨List (BitVec 8), memoryBytes s'.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat,
        memoryBytes s'.vg.mem (s.vg.gpr outReg) (s.vg.gpr lenReg).toNat, bvs r.2.val⟩,
      ⟨List (BitVec 8), memoryBytes s'.vg.mem (s.vg.gpr .x5) 16, memoryBytes s'.vg.mem (s.vg.gpr dataReg) 16,
        bvs r.1.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr outReg⟩, ⟨_, s.vg.gpr inReg⟩, ⟨_, s.vg.gpr lenReg⟩, ⟨_, s.vg.gpr aadReg⟩,
      ⟨_, s.vg.gpr aadLenReg⟩, ⟨_, s.vg.gpr dataReg⟩, ⟨_, s.vg.sp⟩, ⟨_, s.vg.syms constsName⟩] }

/-- The entry condition's constants are the ones `admin/prove lean`
byte-checks: the registry lists `CHACHA20_CONSTS` for both routines. -/
example : (Rind.AArch64.proven.filter (fun p =>
      p.path == "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal" ||
      p.path == "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_open")).map
        (·.statics.map fun (n, path, _) => (n, path)) =
    [[(constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS")],
     [(constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS")]] := by
  decide

end rind.aarch64.chacha20poly1305binding
