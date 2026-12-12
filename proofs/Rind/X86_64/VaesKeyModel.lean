module
public import Rind.X86_64.TypesExternal
public import Rind.X86_64.VaesPowers
@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
# The VAES kernel's key table

The raw casts and assembly calls in these Rust items are modeled by hand.
The 16 blocks of the aligned table each represent two little-endian words.
`avx2Block` and `avx512Block` give the blocks the two proved assembly
initializers write into the zeroed table. The AVX2 view stops before the
Karatsuba words. `halves` is the cast that splits the table into two arrays
of eight blocks, which `powers` and `low_powers` index. `admin/prove` checks the quoted Rust.

```rust
/// Which kernel runs, decided once from the CPU's features.
#[derive(Clone, Copy)]
enum Width {
    /// 256-bit vectors, for VAES cores without AVX-512.
    Avx2(HaveVaesAvx2ForAesGcm),
    /// 512-bit vectors.
    Avx512(HaveAvx512ForAesGcm),
}

#[repr(C, align(64))]
#[derive(Clone)]
struct Htable([[u64; 2]; 16]);

/// A BoringSSL AES-GCM kernel, with the GHASH key it was made for.
#[derive(Clone)]
pub(crate) struct VaesKernel {
    htable: Htable,
    width: Width,
}

    pub(crate) fn avx2(h: u128, token: HaveVaesAvx2ForAesGcm) -> Self {
        Self::new(h, Width::Avx2(token))
    }

    pub(crate) fn avx512(h: u128, token: HaveAvx512ForAesGcm) -> Self {
        Self::new(h, Width::Avx512(token))
    }

    fn new(h: u128, width: Width) -> Self {
        let words = [(h >> 64) as u64, h as u64];
        let mut htable = Htable([[0; 2]; 16]);
        // SAFETY: `htable` is an `Htable` and `words` two words. The token
        // proves the CPU has the kernel's features.
        unsafe {
            match width {
                Width::Avx2(_) => {
                    asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx2(&mut htable, &words))
                }
                Width::Avx512(_) => {
                    asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx512(&mut htable, &words))
                }
            }
        }
        Self { htable, width }
    }

    pub(crate) fn powers(&self) -> &[__m128i] {
        let halves = self.halves();
        match self.width {
            Width::Avx2(_) => &halves[0],
            Width::Avx512(_) => halves.as_flattened(),
        }
    }

    pub(crate) fn low_powers(&self) -> &[__m128i; 8] {
        let [first, last] = self.halves();
        match self.width {
            Width::Avx2(_) => first,
            Width::Avx512(_) => last,
        }
    }

    fn halves(&self) -> &[[__m128i; 8]; 2] {
        // SAFETY: an `Htable` is 16 blocks of 16 bytes, aligned for
        // `__m128i`, and every bit pattern is a valid `__m128i`.
        unsafe { &*(&raw const self.htable).cast() }
    }

```
-/

namespace rind.x86_64

namespace low.x86_64.aes_gcm_vaes

/-- The AVX2 table holds eight powers, eight Karatsuba words and 64 zero bytes. -/
def avx2Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  let power := fun j => gcm_init_avx2.pw h (8 - j)
  if i.val < 8 then power i.val
  else if i.val < 12 then
    let j := 2 * (i.val - 8)
    gcm_init_avx2.kv (power (gcm_init_avx2.karaBlock j)) (power (gcm_init_avx2.karaBlock (j + 1)))
  else 0

/-- The AVX-512 table holds sixteen descending powers. -/
def avx512Block (h : BitVec 128) (i : Fin 16) : BitVec 128 :=
  gcm_init_avx512.pz h (16 - i.val)

/-- The table built by the initializer for this width. -/
def VaesKernel.new (h : U128) (width : Width) : VaesKernel :=
  ⟨(match width with
    | .Avx2 _ => avx2Block h.bv
    | .Avx512 _ => avx512Block h.bv), width⟩

def VaesKernel.avx2 (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm) : Result VaesKernel :=
  ok (VaesKernel.new h (.Avx2 t))

def VaesKernel.avx512 (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm) : Result VaesKernel :=
  ok (VaesKernel.new h (.Avx512 t))

/-- The width determines how much of the table is used as powers. -/
def VaesKernel.powers (self : VaesKernel) : Result (Slice core.core_arch.x86.__m128i) :=
  let blocks := match self.width with
    | .Avx2 _ => List.ofFn fun i : Fin 8 => self.htable ⟨i.val, by omega⟩
    | .Avx512 _ => List.ofFn self.htable
  ok (Slice.from blocks (by dsimp only [blocks]; split <;> simp only [List.length_ofFn] <;> scalar_tac))

/-- H^8 down to H, which the PCLMULQDQ path multiplies by: the AVX2 table's
first eight blocks, or the AVX-512 table's last eight. -/
def VaesKernel.lowPowers (self : VaesKernel) : Std.Array core.core_arch.x86.__m128i 8#usize :=
  let half : Fin 8 → Fin 16 := match self.width with
    | .Avx2 _ => fun i => ⟨i.val, by omega⟩
    | .Avx512 _ => fun i => ⟨8 + i.val, by omega⟩
  Std.Array.make 8#usize (List.ofFn fun i => self.htable (half i)) (by simp)

def VaesKernel.low_powers (self : VaesKernel) : Result (Std.Array core.core_arch.x86.__m128i 8#usize) :=
  ok self.lowPowers

def VaesKernel.Insts.CoreCloneClone.clone (self : VaesKernel) : Result VaesKernel :=
  ok self

end low.x86_64.aes_gcm_vaes
end rind.x86_64
