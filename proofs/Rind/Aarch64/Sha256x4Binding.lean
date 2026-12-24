module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.Sha256x4Asm
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.AArch64
namespace rind.aarch64.sha256x4

/-! The mutable borrow covers all 128 state bytes. The four shared inputs
may coincide, but neither the stack frame nor the mutable borrow overlaps
any input or the constants.

```rust
unsafe fn compress_x4(
    _: HaveCryptoExt,
    states: &mut [[u32; 8]; 4],
    b0: &[u8],
    b1: &[u8],
    b2: &[u8],
    b3: &[u8],
) {
    // SAFETY: The token proves SHA-256 support. Each slice has b0.len() / 64
    // readable blocks, and states is exclusively borrowed.
    unsafe {
        asm_call!(unsafe extern "C" sha256_compress_x4(
            states,
            b0.as_ptr(),
            b1.as_ptr(),
            b2.as_ptr(),
            b3.as_ptr(),
            b0.len() / 64,
        ))
    }
}

```
-/

abbrev States := Std.Array (Std.Array U32 8#usize) 4#usize

def wrapperCall (c : low.aarch64.cpu.HaveCryptoExt) (states : States) (b0 b1 b2 b3 : Slice U8) :=
  low.aarch64.sha256x8.compress_x4 c states b0 b1 b2 b3

def binding (stateReg p0 p1 p2 p3 countReg : Reg) (stride : Nat)
    (_c : low.aarch64.cpu.HaveCryptoExt) (states : States) (b0 b1 b2 b3 : Slice U8)
    (s u : Rind.AArch64.State) (r : States) : Binding :=
  let a := s.vg.gpr stateReg
  let n := (s.vg.gpr countReg).toNat
  let h : Region := ⟨a,128⟩
  let stack : Region := ⟨s.vg.sp-64,64⟩
  let k := s.vg.syms Rind.AArch64.Sha256x4.kName
  let p := fun l : L => s.vg.gpr ([p0,p1,p2,p3][l.val]!)
  let reads := (List.map (fun l => Region.mk (p l) (stride*n)) [0,1,2,3]) ++ [⟨k,256⟩]
  let stateAt := fun (m : Mem) (l : L) => (List.range 8).map fun j =>
    m.read (a + BitVec.ofNat 64 (32*l.val) + BitVec.ofNat 64 (4*j)) 4
  let wordsAt := fun (v : States) (l : L) => (v.val[l.val]!).val.map (·.bv)
  let blockAt := fun (l : L) (i : Nat) =>
    if i < n then (List.range 16).map fun j =>
      let x := p l + BitVec.ofNat 64 (stride*i) + BitVec.ofNat 64 (4*j)
      rind.spec.be32 (s.vg.mem x) (s.vg.mem (x+1)) (s.vg.mem (x+2)) (s.vg.mem (x+3))
    else []
  { entry := [s.vg.sp.toNat % 16 = 0,s.vg.rd = reads,s.vg.wr = [h,stack],
      ∀ x ∈ h :: reads, x.Disjoint stack, ∀ x ∈ reads, x.Disjoint h,
      ∀ j < 64, s.vg.mem.read (k + BitVec.ofNat 64 (4*j)) 4 = rind.spec.s2n.constants[j]!]
    frame := [∀ x, ¬ h.Contains x 1 → ¬ stack.Contains x 1 → u.vg.mem x = s.vg.mem x,
      abiPreserved s.vg u.vg, u.x29 = s.x29]
    reads := [⟨Prop,s.vg.gpr .x5 ≠ 0,s.vg.gpr countReg ≠ 0,b0.length / stride ≠ 0⟩,
      ⟨Nat,(s.vg.gpr .x5).toNat,n,b0.length / stride⟩,
      ⟨L → Words,statesAt (s.vg.gpr .x0) s.vg.mem,stateAt s.vg.mem,wordsAt states⟩,
      ⟨L → Words,statesAt (s.vg.gpr .x0) u.vg.mem,stateAt u.vg.mem,wordsAt r⟩,
      ⟨L → Nat → Words,inputBlocks s,blockAt,fun l i => if i < b0.length / stride then
        rind.spec.words ((([b0,b1,b2,b3].get l).val.map (·.bv)).drop (stride*i) |>.take stride) else []⟩]
    premises := [b0.length % stride = 0,b1.length = b0.length,b2.length = b0.length,b3.length = b0.length,
      b0.length < 2 ^ 61]
    pub := [⟨_,a⟩,⟨_,s.vg.gpr p0⟩,⟨_,s.vg.gpr p1⟩,⟨_,s.vg.gpr p2⟩,⟨_,s.vg.gpr p3⟩,
      ⟨_,s.vg.gpr countReg⟩,⟨_,s.vg.sp⟩,⟨_,k⟩] }

example : (Rind.AArch64.proven.filter
      (·.path == "rind::low::aarch64::sha256x8::sha256_compress_x4")).map (·.statics) =
    [[(Rind.AArch64.Sha256x4.kName, "rind::low::aarch64::sha256::K256", rind.spec.s2n.constants)]] := by
  decide

end rind.aarch64.sha256x4
