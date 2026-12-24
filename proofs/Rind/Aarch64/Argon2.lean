module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Backend
public import Rind.Argon2Neon.Funs
public import Rind.Aarch64.Argon2Sail
public import Rind.Aarch64.Abi
public import Rind.Aarch64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
The constructor is extracted. Its dispatch over the borrowed MaybeUninit
output is modeled here, with a proof for every arm.

```rust
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        let (dst, xor_dst) = match out {
            Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
            Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
        };
        let x = x.0.as_ptr().cast();
        let y = y.0.as_ptr().cast();
        // SAFETY: the token proves SHA3 and this backend requires NEON.
        // Both fills read dst only in Xor mode and write every pair.
        unsafe {
            match self {
                Self::Sha3(_) => asm_call!(unsafe extern "C" sha3(dst, x, y, xor_dst)),
                Self::Neon => asm_call!(unsafe extern "C" neon(dst, x, y, xor_dst)),
            }
        }
    }

```
-/

namespace Rind.Argon2.Aarch64
open rind.argon2 rind.argon2neon.low.aarch64

open rind.aarch64.argon2 rind.argon2.low.generic.argon2 in
theorem compress_spec (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) :
    compress sha x y out = ok (result x y out) := by
  have run : WP.spec (compress sha x y out) (fun r => r = result x y out) := by
    refine rind.aarch64.aapcs64_call.argon2 (.argon2 sha x y out) _ ?_
    intro s hs
    obtain ⟨tr, t, run, frame, eq⟩ := (sail sha).1 (x, y, out) _ hs
    exact ⟨tr, t, run, frame, fun _ read => unique read eq⟩
  obtain ⟨r, hr, he⟩ := returned run
  exact hr.trans (congrArg ok he)

def kernel : argon2.Argon2Kernel → low.Argon2Kernel
  | .Sha3 _ => ⟨rind.aarch64.argon2.compress true, blockG, compress_spec true⟩
  | .Neon => ⟨rind.aarch64.argon2.compress false, blockG, compress_spec false⟩

local instance backend : Backend .aarch64 where
  new := do
    let k ← argon2.Argon2Kernel.new
    ok (kernel k)
  compare16 := rind.aarch64.low.aarch64.cpu.ct_compare_16
  compareBytes := rind.aarch64.low.aarch64.cpu.ct_compare_bytes
  width := .narrow

local instance comparisons : Comparisons .aarch64 where
  fixed := rind.aarch64.ct_compare_16_spec
  bytes := rind.aarch64.ct_compare_bytes_spec

theorem dispatch_spec : Dispatch := by
  obtain ⟨k, hk⟩ : ∃ k, argon2.Argon2Kernel.new = ok k := by
    simp only [argon2.Argon2Kernel.new,
      cpu.HaveSha3.check_fast, bind_ok]
    cases cpu.HaveSha3.detected <;> exact ⟨_, rfl⟩
  refine ⟨kernel k, ?_, ?_⟩
  · change Aeneas.Std.bind argon2.Argon2Kernel.new (fun k => ok (kernel k)) = _
    rw [hk, bind_ok]
  · cases k <;> rfl

theorem derive_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt out : Slice U8) :
    Derives params password salt out :=
  derives dispatch_spec hp hfit password salt out

theorem verify_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt expected : Slice U8) :
    Verifies params password salt expected :=
  verifies dispatch_spec hp hfit password salt expected

end Rind.Argon2.Aarch64
