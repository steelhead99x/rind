module
public import Rind.X86_64.Funs
public import Rind.X86_64.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.rsa
set_option linter.dupNamespace false

namespace rind.x86_64

opaque low.x86_64.cpu.HaveAvx512ForRsa.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForRsa)

opaque low.x86_64.cpu.HaveAvx512ForRsa.fp16
  : low.x86_64.cpu.HaveAvx512ForRsa → Result Bool

/-- pyca/verified-garbage's AVX-512 IFMA public operation and CRT, behind
the Rust that sizes their scratch and calls them, which `Rind.X86_64.VgRsa`
states. -/
opaque low.x86_64.rsa_ifma.RsaIfma.public
  : low.x86_64.rsa_ifma.RsaIfma → Slice Std.U8 → Slice Std.U64 → Slice Std.U8 → Slice Std.U8 →
    Result (Bool × Slice Std.U8)

/-- pyca/verified-garbage's RSA `R² mod n`, behind the Rust that sizes its
scratch and calls it, which `Rind.X86_64.VgRsa` states. -/
opaque low.x86_64.rsa_vg.Precompute.call
  : low.x86_64.rsa_vg.Precompute → Slice Std.U64 → Slice Std.U8 → Result (Bool × Slice Std.U64)

def low.x86_64.rsa_vg.Precompute.precompute (self : low.x86_64.rsa_vg.Precompute)
    (pre : Slice Std.U64) (n : Slice Std.U8) : Result (Bool × Slice Std.U64) :=
  if 64 ≤ n.length ∧ n.length ≤ 1024 ∧ pre.length = 2 * ((n.length + 7) / 8) then
    low.x86_64.rsa_vg.Precompute.call self pre n
  else
    ok (false, Slice.from (List.replicate pre.length 0#u64)
      (by rw [List.length_replicate]; exact pre.length_ineq))

opaque low.x86_64.rsa_ifma.IfmaCrt.call
  : low.x86_64.rsa_ifma.IfmaCrt → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Result (Bool × Slice Std.U8)

/-- The quoted CRT wrapper only enters one of the two equivalent callees
after checking the CPU and the key width. -/
def low.x86_64.rsa_ifma.IfmaCrt.crt (self : low.x86_64.rsa_ifma.IfmaCrt)
    (out x dp dq qinv : Slice Std.U8) : Result (Bool × Slice Std.U8) := do
  let token ← low.x86_64.cpu.HaveAvx512ForRsa.check
  if token.isSome && self.w.val != 0 then low.x86_64.rsa_ifma.IfmaCrt.call self out x dp dq qinv
  else ok (false, out)

/-! s2n-bignum's routines for RSA, transliterated to inline assembly. -/

opaque low.x86_64.bignum_negmodinv.bignum_negmodinv_unchecked
  : Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.word_recip.word_recip : Std.U64 → Result Std.U64

opaque low.x86_64.bignum_bitsize.bignum_bitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.x86_64.bignum_optsub.bignum_optsub_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Std.U64 × (Slice
    Std.U64))

opaque low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 32#usize
    → Result ((Slice Std.U64) × (Array Std.U64 32#usize))

opaque low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 96#usize
    → Result ((Slice Std.U64) × (Array Std.U64 96#usize))

opaque low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 24#usize → Result ((Slice
    Std.U64) × (Array Std.U64 24#usize))

opaque low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 72#usize → Result ((Slice
    Std.U64) × (Array Std.U64 72#usize))

opaque low.x86_64.bignum_montredc.bignum_montredc_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_mul.bignum_mul_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_add.bignum_add
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Std.U64 × (Slice Std.U64))

opaque low.x86_64.bignum_digitsize.bignum_digitsize
  : Slice Std.U64 → Result Std.Usize

/-! aws-lc's Montgomery products, behind their Rust wrappers, which
`Rind.X86_64.RsaMont` proves under `LinuxBuild` only for `bn_mulx4x_mont`.
The five calls use wrapper axioms generated from rind's Lean proofs. -/

opaque low.x86_64.mont.nohw_call (z x y m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.mul4x_call (z x y m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.mulx4x_call (z x y m : Slice Std.U64) (n0 : Std.U64)
    (t : low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64)
opaque low.x86_64.mont.sqr8x_call (z x m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.sqrx8x_call (z x m : Slice Std.U64) (n0 : Std.U64)
    (t : low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64)

/-!
The Rust wrappers check slice lengths and select the assembly by CPU token.
The definitions below model those checks and that dispatch. The five
assembly calls are opaque, with arguments checked by
`admin/assembly-wrapper-bindings`. `mod_inverse` is modelled below them.

```rust
fn mul4x(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64, adx: Option<HaveBmi2Adx>) {
    let k = m.len();
    assert!(k >= 8 && k.is_multiple_of(4) && z.len() == k && x.len() == k && y.len() == k);
    let (z, x, y, m) = (z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr());
    // SAFETY: `z`, `x`, `y`, and `m` are each `k` words, as each routine
    // reads and writes for such a `k`, and each reads `n0` as one word. The
    // token proves the CPU has the BMI2 and ADX `bn_mulx4x_mont` runs.
    unsafe {
        match adx {
            Some(_) => asm_call!(unsafe extern "sysv64" bn_mulx4x_mont(z, x, y, m, &n0, k)),
            None => asm_call!(unsafe extern "sysv64" bn_mul4x_mont(z, x, y, m, &n0, k)),
        }
    };
}

fn sqr8x(z: &mut [u64], x: &[u64], m: &[u64], n0: u64, adx: Option<HaveBmi2Adx>) {
    let k = m.len();
    assert!(k >= 8 && k.is_multiple_of(8) && z.len() == k && x.len() == k);
    match adx {
        // SAFETY: `z`, `x`, and `m` are each `k` words, as
        // `bn_sqrx8x_mont` reads and writes for such a `k`, and it reads
        // `n0` as one word. It runs `mulx`, `adcx`, and `adox`, which the
        // token proves the CPU has.
        Some(_) => unsafe {
            asm_call!(unsafe extern "sysv64" bn_sqrx8x_mont(z.as_mut_ptr(), x.as_ptr(), 0, m.as_ptr(), &n0, k))
        },
        // SAFETY: as above, for `bn_sqr8x_mont`, which runs no `mulx`,
        // `adcx`, or `adox`.
        None => unsafe {
            asm_call!(unsafe extern "sysv64" bn_sqr8x_mont(z.as_mut_ptr(), x.as_ptr(), 0, m.as_ptr(), &n0, k))
        },
    };
}

fn nohw(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64) {
    let k = m.len();
    assert!(k >= 2 && z.len() == k && x.len() == k && y.len() == k);
    // SAFETY: `z`, `x`, `y`, and `m` are each `m.len()` words, as
    // `bn_mul_mont_nohw` reads and writes for such a `k`, and it reads `n0`
    // as one word.
    unsafe {
        asm_call!(unsafe extern "sysv64" bn_mul_mont_nohw(z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, k))
    };
}

    pub(crate) fn mod_inverse(&self, n: &Self) -> Self {
        let mut r = Self::zero();
        r.used = n.used;
        const { assert!(N <= MAX_SCRATCH_WORDS) };
        // On the stack, as `is_coprime`'s.
        let mut temp = [0u64; 3 * MAX_SCRATCH_WORDS];
        low::bignum_modinv(
            r.as_mut_words(),
            self.as_words_with_len_of(n),
            n.as_words(),
            &mut temp[..N * 3],
        );
        r
    }

```
-/

def low.x86_64.mont.nohw (z x y m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64) :=
  if 2 ≤ m.length ∧ z.length = m.length ∧ x.length = m.length ∧ y.length = m.length then
    low.x86_64.mont.nohw_call z x y m n0
  else fail .panic

def low.x86_64.mont.mul4x (z x y m : Slice Std.U64) (n0 : Std.U64)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64) :=
  if 8 ≤ m.length ∧ m.length % 4 = 0 ∧ z.length = m.length ∧ x.length = m.length ∧ y.length = m.length then
    match adx with
    | none => low.x86_64.mont.mul4x_call z x y m n0
    | some t => low.x86_64.mont.mulx4x_call z x y m n0 t
  else fail .panic

def low.x86_64.mont.sqr8x (z x m : Slice Std.U64) (n0 : Std.U64)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64) :=
  if 8 ≤ m.length ∧ m.length % 8 = 0 ∧ z.length = m.length ∧ x.length = m.length then
    match adx with
    | none => low.x86_64.mont.sqr8x_call z x m n0
    | some t => low.x86_64.mont.sqrx8x_call z x m n0 t
  else fail .panic

/-! Aeneas translates the power5 dispatch and the indexed power5 table copy.
The two assembly calls are bound separately to the byte-checked programs. -/

opaque low.x86_64.cpu.HaveBmi1Bmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi1Bmi2Adx)

opaque low.x86_64.mont_exp.power5_call (z : Slice Std.U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice Std.U64) (n0 i : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont_exp.powerx5_call (z : Slice Std.U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice Std.U64) (n0 i : Std.U64) (t : low.x86_64.cpu.HaveBmi1Bmi2Adx) : Result (Slice Std.U64)

namespace rsa.low.x86_64.rsaz

abbrev Red := Std.Array Std.U64 40#usize
abbrev Norm := Std.Array Std.U64 16#usize

opaque norm2red : low.x86_64.cpu.HaveAvx2 → Red → Norm → Result Red
opaque red2norm : low.x86_64.cpu.HaveAvx2 → Norm → Red → Result Norm
opaque scatter : low.x86_64.cpu.HaveAvx2 → Table → Red → Std.U32 → Result Table
opaque gather : low.x86_64.cpu.HaveAvx2 → Red → Table → Std.U32 → Result Red

opaque Routines.mul : Routines → Red → Red → Red → Result Red
opaque Routines.mul_by : Routines → Red → Red → Result Red
opaque Routines.mul_self : Routines → Red → Result Red
opaque Routines.sqr : Routines → Red → Red → Std.I32 → Result Red
opaque Routines.sqr_by : Routines → Red → Std.I32 → Result Red

end rsa.low.x86_64.rsaz

/-- The coefficient words are arbitrary. `mod_inverse`, quoted above, only
writes the used prefix of a zeroed array. The translated constructor
checks the resulting coefficient independently. -/
opaque low.posint.PosInt.inverseWords {N : Std.Usize} (x n : low.posint.PosInt N) : Std.Array Std.U64 N

def low.posint.PosInt.mod_inverse {N : Std.Usize} (x n : low.posint.PosInt N) :
    Result (low.posint.PosInt N) :=
  let w := low.posint.PosInt.inverseWords x n
  ok ⟨Array.make N (w.val.take n.used.val ++ List.replicate (N.val - n.used.val) 0#u64)
    (by rw [List.length_append, List.length_take, List.length_replicate, Array.property]; omega), n.used⟩

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-- An RSA private key's components `Rind.Der` decoded, as this translation's
result: the same slices. -/
def privateComponentsOfDer :
    core.result.Result rind.der.high.rsa.Components rind.der.error.Error →
    core.result.Result high.rsa.Components error.Error
  | .Ok c => .Ok ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
  | .Err e => .Err (errOfDer e)

/-- `rsa::private_components`, `Rind.Der`'s. -/
def high.rsa.private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.private_components der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components der
  ok (privateComponentsOfDer r)

end rind.x86_64
