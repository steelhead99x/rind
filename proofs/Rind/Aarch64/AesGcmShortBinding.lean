module
public import Rind.Aarch64.VpaesBinding
public import RindIsa.AArch64.AesGcmShort
@[expose] public section

/-!
# AAPCS64 bindings for rind's one-pass AES-GCM

Each of the six adapters passes the first counter block's two words, the
borrows of the round keys and the hash table, and the pointer and length of
the AAD and of the message, which its routine rewrites in place. AAPCS64
returns the `u128` tag in x0 and x1, the low word first.

```rust
        pub(super) unsafe fn $name(
            y0_lo: u64,
            y0_hi: u64,
            round_keys: &[RoundKey; $keys],
            htable: &[[u64; 2]; 12],
            aad: &[u8],
            inout: &mut [u8],
        ) -> u128 {
            // SAFETY: each pointer is a borrow of the bytes the routine reads
            // or writes there.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    y0_lo,
                    y0_hi,
                    round_keys,
                    htable,
                    aad.as_ptr(),
                    aad.len(),
                    inout.as_mut_ptr(),
                    inout.len()
                ))
            }
        }

```
-/

open Aeneas Aeneas.Std Result rind.simd
open VG rind.aarch64.asm Rind.AArch64.AesGcmShort

namespace rind.aarch64.gcmShort
open rind.aarch64.aes.low.aarch64.aes_gcm_short

abbrev Keys (N : Usize) := Std.Array vpaes.Block N
abbrev Htable := Std.Array (Std.Array U64 2#usize) 12#usize

/-- `l` is the bytes at `p`. -/
def Bytes (m : Mem) (p : Addr) (l : List U8) : Prop :=
  ∀ i < l.length, m (p + BitVec.ofNat 64 i) = l[i]!.bv

/-- The message is a mutable borrow, so no other one overlaps it. -/
structure Arguments {N : Usize} (lo hi : U64) (keys : Keys N) (table : Htable) (aad inout : Slice U8) (s : S) :
    Prop where
  x0 : s.vg.gpr .x0 = lo.bv
  x1 : s.vg.gpr .x1 = hi.bv
  keysIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2) (16 * N.val)
  keysAt : ∀ i < N.val, s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 = loadBytes keys.val[i]!.val
  tableIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x3) 192
  tableAt : ∀ i < 12, s.vg.mem.read (s.vg.gpr .x3 + BitVec.ofNat 64 (16 * i)) 16 = ghashNeon.pair table.val[i]!
  aadIn : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x4) aad.length
  aadAt : Bytes s.vg.mem (s.vg.gpr .x4) aad.val
  aadLen : s.vg.gpr .x5 = BitVec.ofNat 64 aad.length
  inoutIn : InRegions s.vg.wr (s.vg.gpr .x6) inout.length
  inoutAt : Bytes s.vg.mem (s.vg.gpr .x6) inout.val
  inoutLen : s.vg.gpr .x7 = BitVec.ofNat 64 inout.length
  keysApart : Region.Disjoint ⟨s.vg.gpr .x2, 16 * N.val⟩ ⟨s.vg.gpr .x6, inout.length⟩
  tableApart : Region.Disjoint ⟨s.vg.gpr .x3, 192⟩ ⟨s.vg.gpr .x6, inout.length⟩

/-- `f` calls the routine for `N` round keys. -/
def call {N : Usize} (f : aes.low.aarch64.aes_gcm_short.Adapter N) (dec : Bool) (lo hi : U64) (keys : Keys N)
    (table : Htable) (aad inout : Slice U8) : ArmPilot.Routine.SailCall (U128 × Slice U8) where
  rust := f lo hi keys table aad inout
  code := prog dec (N.val - 1)
  entry := Arguments lo hi keys table aad inout
  frame s u := VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    abi.Outside [⟨s.vg.gpr .x6, inout.length⟩] s.vg.mem u.vg.mem
  output s u r := r.1.bv = u.vg.gpr .x1 ++ u.vg.gpr .x0 ∧ r.2.length = inout.length ∧
    Bytes u.vg.mem (s.vg.gpr .x6) r.2.val

/-- The adapter for each key size and direction. -/
inductive Linked : {N : Usize} → aes.low.aarch64.aes_gcm_short.Adapter N → Bool → Prop where
  | seal128 : Linked aes128_seal false
  | open128 : Linked aes128_open true
  | seal192 : Linked aes192_seal false
  | open192 : Linked aes192_open true
  | seal256 : Linked aes256_seal false
  | open256 : Linked aes256_open true

end rind.aarch64.gcmShort
