module
public import Rind.X86_64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# The digest API's dispatch, modelled by hand

`Context` and `digest` reach each hash's code through function pointers, which
Aeneas cannot translate, so the translation starts below them and this file
models the Rust above them. `admin/prove` fails unless this quote is still
that Rust, so a change to it is a change to this model:

```rust
pub fn digest(algorithm: &'static Algorithm, data: &[u8]) -> Digest {
    let _entry = Entry::new_secret();
    (algorithm.hash)(data)
}

impl Context {
    /// Starts hashing with `algorithm`.
    // Inlined, so a context built in place, as by `Box::new`, writes just
    // its algorithm and tag there.
    #[inline]
    pub fn new(algorithm: &'static Algorithm) -> Self {
        Self(Computation {
            algorithm,
            state: State::Fresh,
        })
    }

    /// Adds `data` to the message.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        // The compressors enter instead, so an update that only buffers skips
        // the cost of enabling DIT.
        self.0.state.update(self.0.algorithm, data);
    }

    /// Consumes the context and returns the digest of the message.
    #[inline]
    #[must_use]
    pub fn finish(self) -> Digest {
        let _entry = Entry::new_secret();
        self.0.state.finish(self.0.algorithm)
    }

    /// Returns the digest and starts a new message with the same algorithm.
    #[must_use]
    pub fn finish_reset(&mut self) -> Digest {
        let _entry = Entry::new_secret();
        let digest = self.0.state.finish(self.0.algorithm);
        self.0.state = State::Fresh;
        digest
    }
}

impl State {
    #[inline]
    fn update(&mut self, algorithm: &Algorithm, data: &[u8]) {
        match self {
            Self::Fresh => *self = Self::Started((algorithm.start)(data)),
            Self::Started(active) => match active {
                Active::Md5(hashing) => hashing.update(data),
                Active::Sha1(hashing) => hashing.update(data),
                Active::Sha256(hashing) => hashing.update(data),
                Active::Sha384(hashing) => hashing.update(data),
                Active::Sha512(hashing) => hashing.update(data),
                Active::Sha512_256(hashing) => hashing.update(data),
                Active::Sha3_256(hashing) => hashing.update(data),
                Active::Sha3_384(hashing) => hashing.update(data),
                Active::Sha3_512(hashing) => hashing.update(data),
            },
        }
    }

    #[inline]
    fn finish(&self, algorithm: &Algorithm) -> Digest {
        match self {
            Self::Fresh => (algorithm.hash)(&[]),
            Self::Started(active) => match active {
                Active::Md5(hashing) => hashing.finish(),
                Active::Sha1(hashing) => hashing.finish(),
                Active::Sha256(hashing) => hashing.finish(),
                Active::Sha384(hashing) => hashing.finish(),
                Active::Sha512(hashing) => hashing.finish(),
                Active::Sha512_256(hashing) => hashing.finish(),
                Active::Sha3_256(hashing) => hashing.finish(),
                Active::Sha3_384(hashing) => hashing.finish(),
                Active::Sha3_512(hashing) => hashing.finish(),
            },
        }
    }
}

struct Hashing<C: Variant> {
    ops: &'static Ops<C>,
    context: C,
}

struct Ops<C> {
    update: fn(&mut C, &[u8]),
    finish: fn(&C) -> Digest,
}

impl<C: Variant> Hashing<C> {
    fn start(data: &[u8]) -> Active {
        let mut context = C::NEW;
        context.update(data);
        C::state(Self {
            ops: const {
                &Ops {
                    update: C::update,
                    finish: C::finish,
                }
            },
            context,
        })
    }

    fn update(&mut self, data: &[u8]) {
        (self.ops.update)(&mut self.context, data)
    }

    fn finish(&self) -> Digest {
        (self.ops.finish)(&self.context)
    }
}

fn one_shot<C: Variant>(data: &[u8]) -> Digest {
    let mut context = C::NEW;
    context.update(data);
    context.finish()
}

trait Variant: HashContext + Copy + 'static {
    /// A context before any input.
    // A constant rather than a function, so starting a context copies it
    // from read-only memory instead of building it on the stack.
    const NEW: Self;

    fn state(hashing: Hashing<Self>) -> Active;
}

```

The model departs from the Rust in two ways, and adds no axiom:

- `Ops<C>` holds nothing, and `Hashing`'s methods call `C`'s `HashContext`
  `update` and `finish` directly: `Ops` is private to
  `high::digest`, whose only value of one is `Hashing::start`'s, of those two.
  `admin/prove` checks that the quote holds every mention of `Ops` there.
- `Algorithm`'s `id`, `hash` and `start` are functions of which static it is,
  as `Rind.X86_64.DigestAlgorithm` models `Algorithm`, each what that static
  holds there.

`admin/prove` generates the armv7 model with the SHA-1, SHA-2 and MD5
branches. A context created with one of them reaches only its own branches.
-/

namespace rind.x86_64

/-- `Hashing::<C>::start` updates the concrete context before wrapping it. -/
def high.digest.Hashing.start {C : Type} (VariantInst : high.digest.Variant C)
    (data : Slice Std.U8) : Result high.digest.Active := do
  let context ← VariantInst.NEW
  let context ← VariantInst.hashHashContextInst.update context data
  VariantInst.state { context, ops := () }

/-- `Hashing::<C>::update`, whose `ops.update` is `C::update`. -/
def high.digest.Hashing.update {C : Type} (VariantInst : high.digest.Variant C)
    (self : high.digest.Hashing C) (data : Slice Std.U8) : Result (high.digest.Hashing C) := do
  let context ← VariantInst.hashHashContextInst.update self.context data
  ok { self with context }

/-- `Hashing::<C>::finish`, whose `ops.finish` is `C::finish`. -/
def high.digest.Hashing.finish {C : Type} (VariantInst : high.digest.Variant C)
    (self : high.digest.Hashing C) : Result high.digest.Digest :=
  VariantInst.hashHashContextInst.finish self.context

-- BEGIN other digests
/-- `one_shot::<C>`. -/
def high.digest.one_shot {C : Type} (VariantInst : high.digest.Variant C) (data : Slice Std.U8) :
    Result high.digest.Digest := do
  let context ← VariantInst.NEW
  let context ← VariantInst.hashHashContextInst.update context data
  VariantInst.hashHashContextInst.finish context
-- END other digests

/-- The hash each static holds as `id`. -/
def high.digest.Algorithm.id : high.digest.Algorithm → high.digest.Id
  | .MD5 => .Md5
  | .SHA1 => .Sha1
  | .SHA256 => .Sha256
  | .SHA384 => .Sha384
  | .SHA512 => .Sha512
  | .SHA512_256 => .Sha512_256
  | .SHA3_256 => .Sha3_256
  | .SHA3_384 => .Sha3_384
  | .SHA3_512 => .Sha3_512

/-- The function each static holds as `hash`. -/
def high.digest.Algorithm.hash (algorithm : high.digest.Algorithm) (data : Slice Std.U8) :
    Result high.digest.Digest :=
  match algorithm with
  | .SHA256 => high.hash.Hash.hash.default
      high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State data
  | .SHA1 => high.hash.Hash.hash.default
      high.hash.LegacySha1.Insts.RindHighHashHashSha1ContextSha1State data
  | .MD5 => do
      let initial ← mid.md5.Md5State.new
      let output ← mid.md5.Md5State.finish_with initial data
      high.digest.Digest.new .Md5 (Array.to_slice output)
  | .SHA384 => do
      let initial ← high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.initial
      high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.finish_with initial data
  | .SHA512 => do
      let initial ← high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.initial
      high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.finish_with initial data
  | .SHA512_256 => do
      let initial ← mid.sha2.Sha512_256Context.INITIAL
      let output ← mid.sha2.Sha512State.finish_with initial data
      let truncated ← mid.sha2.Sha512_256Context.truncate output
      high.digest.Digest.new .Sha512_256 (Array.to_slice truncated)
-- BEGIN other digests
  | .SHA3_256 => high.digest.one_shot high.digest.Sha3_256Context.Insts.RindHighDigestVariant data
  | .SHA3_384 => high.digest.one_shot high.digest.Sha3_384Context.Insts.RindHighDigestVariant data
  | .SHA3_512 => high.digest.one_shot high.digest.Sha3_512Context.Insts.RindHighDigestVariant data
-- END other digests
  -- armv7: | _ => fail .panic

/-! `hash` writes the SHA-384 and SHA-512 arms as `Hash::hash`'s body, because
`Hash.hash.default` takes the whole `Hash` instance. That instance also holds
`hmac_states`, so every digest proof through `hash`, SHA-3's too, would rest on
the HMAC setup's assembly model. These check that each arm is that call. -/

theorem high.digest.Algorithm.hash_sha384 (data : Slice Std.U8) :
    high.digest.Algorithm.hash .SHA384 data = high.hash.Hash.hash.default
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State data := rfl

theorem high.digest.Algorithm.hash_sha512 (data : Slice Std.U8) :
    high.digest.Algorithm.hash .SHA512 data = high.hash.Hash.hash.default
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State data := rfl

/-- The function each static holds as `start`. -/
def high.digest.Algorithm.start :
    high.digest.Algorithm → Slice Std.U8 → Result high.digest.Active
  | .SHA256 => high.digest.Hashing.start high.hash.Sha256Context.Insts.RindHighDigestVariant
  | .SHA1 => high.digest.Hashing.start high.hash.Sha1Context.Insts.RindHighDigestVariant
  | .MD5 => high.digest.Hashing.start high.digest.Md5Context.Insts.RindHighDigestVariant
  | .SHA384 => high.digest.Hashing.start high.hash.Sha384Context.Insts.RindHighDigestVariant
  | .SHA512 => high.digest.Hashing.start high.hash.Sha512Context.Insts.RindHighDigestVariant
  | .SHA512_256 =>
    high.digest.Hashing.start high.digest.Sha512_256Context.Insts.RindHighDigestVariant
-- BEGIN other digests
  | .SHA3_256 => high.digest.Hashing.start high.digest.Sha3_256Context.Insts.RindHighDigestVariant
  | .SHA3_384 => high.digest.Hashing.start high.digest.Sha3_384Context.Insts.RindHighDigestVariant
  | .SHA3_512 => high.digest.Hashing.start high.digest.Sha3_512Context.Insts.RindHighDigestVariant
-- END other digests
  -- armv7: | _ => fun _ => fail .panic

/-- `digest`. -/
def high.digest.digest (algorithm : high.digest.Algorithm) (data : Slice Std.U8) :
    Result high.digest.Digest := do
  let _ ← low.entry.Entry.new_secret
  algorithm.hash data

/-- `State::update`. -/
def high.digest.State.update (self : high.digest.State) (algorithm : high.digest.Algorithm)
    (data : Slice Std.U8) : Result high.digest.State :=
  match self with
  | .Fresh => do
    let active ← algorithm.start data
    ok (.Started active)
  | .Started (.Sha256 hashing) => do
    let hashing ← high.digest.Hashing.update high.hash.Sha256Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha256 hashing))
  | .Started (.Sha1 hashing) => do
    let hashing ← high.digest.Hashing.update high.hash.Sha1Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha1 hashing))
  | .Started (.Md5 hashing) => do
    let hashing ← high.digest.Hashing.update high.digest.Md5Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Md5 hashing))
  | .Started (.Sha384 hashing) => do
    let hashing ← high.digest.Hashing.update high.hash.Sha384Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha384 hashing))
  | .Started (.Sha512 hashing) => do
    let hashing ← high.digest.Hashing.update high.hash.Sha512Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha512 hashing))
  | .Started (.Sha512_256 hashing) => do
    let hashing ← high.digest.Hashing.update
      high.digest.Sha512_256Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha512_256 hashing))
-- BEGIN other digests
  | .Started (.Sha3_256 hashing) => do
    let hashing ← high.digest.Hashing.update
      high.digest.Sha3_256Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha3_256 hashing))
  | .Started (.Sha3_384 hashing) => do
    let hashing ← high.digest.Hashing.update
      high.digest.Sha3_384Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha3_384 hashing))
  | .Started (.Sha3_512 hashing) => do
    let hashing ← high.digest.Hashing.update
      high.digest.Sha3_512Context.Insts.RindHighDigestVariant hashing data
    ok (.Started (.Sha3_512 hashing))
-- END other digests
  -- armv7: | _ => fail .panic

/-- `State::finish`. -/
def high.digest.State.finish (self : high.digest.State) (algorithm : high.digest.Algorithm) :
    Result high.digest.Digest :=
  match self with
  | .Fresh => algorithm.hash (Array.to_slice (Std.Array.empty Std.U8))
  | .Started (.Sha256 hashing) =>
    high.digest.Hashing.finish high.hash.Sha256Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha1 hashing) =>
    high.digest.Hashing.finish high.hash.Sha1Context.Insts.RindHighDigestVariant hashing
  | .Started (.Md5 hashing) =>
    high.digest.Hashing.finish high.digest.Md5Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha384 hashing) =>
    high.digest.Hashing.finish high.hash.Sha384Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha512 hashing) =>
    high.digest.Hashing.finish high.hash.Sha512Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha512_256 hashing) =>
    high.digest.Hashing.finish high.digest.Sha512_256Context.Insts.RindHighDigestVariant hashing
-- BEGIN other digests
  | .Started (.Sha3_256 hashing) =>
    high.digest.Hashing.finish high.digest.Sha3_256Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha3_384 hashing) =>
    high.digest.Hashing.finish high.digest.Sha3_384Context.Insts.RindHighDigestVariant hashing
  | .Started (.Sha3_512 hashing) =>
    high.digest.Hashing.finish high.digest.Sha3_512Context.Insts.RindHighDigestVariant hashing
-- END other digests
  -- armv7: | _ => fail .panic

/-- `Context::new`. -/
def high.digest.Context.new (algorithm : high.digest.Algorithm) : Result high.digest.Context :=
  ok { algorithm, state := .Fresh }

/-- `Context::update`. -/
def high.digest.Context.update (self : high.digest.Context) (data : Slice Std.U8) :
    Result high.digest.Context := do
  let state ← high.digest.State.update self.state self.algorithm data
  ok { self with state }

/-- `Context::finish`. -/
def high.digest.Context.finish (self : high.digest.Context) :
    Result high.digest.Digest := do
  let _ ← low.entry.Entry.new_secret
  high.digest.State.finish self.state self.algorithm

/-- `Context::finish_reset`. -/
def high.digest.Context.finish_reset (self : high.digest.Context) :
    Result (high.digest.Digest × high.digest.Context) := do
  let _ ← low.entry.Entry.new_secret
  let digest ← high.digest.State.finish self.state self.algorithm
  ok (digest, { self with state := .Fresh })

/-- Every consuming finish specification also holds in place, with a fresh context. -/
theorem high.digest.Context.finish_reset_spec (c : high.digest.Context)
    {P : high.digest.Digest → Prop} (h : high.digest.Context.finish c ⦃ P ⦄) :
    high.digest.Context.finish_reset c ⦃ r =>
      P r.1 ∧ r.2 = { c with state := .Fresh } ⦄ := by
  have heq : high.digest.Context.finish_reset c =
      Std.bind (high.digest.Context.finish c)
        (fun d => ok (d, { c with state := .Fresh })) := by
    simp [high.digest.Context.finish_reset, high.digest.Context.finish]
  rw [heq]
  exact WP.spec_bind h fun d hd => by simpa using hd

/-- The empty message `State::finish` hashes for a fresh context. -/
@[simp] theorem high.digest.empty_slice_val :
    (Array.to_slice (Std.Array.empty Std.U8)).val = [] := rfl

@[simp] theorem high.digest.empty_array_val : (Std.Array.empty Std.U8).val = [] := rfl

/-- A context finished before any update returns `digest` of the empty message. -/
theorem high.digest.Context.finish_fresh (a : high.digest.Algorithm)
    {P : high.digest.Digest → Prop}
    (h : high.digest.digest a (Array.to_slice (Std.Array.empty Std.U8)) ⦃ P ⦄) :
    high.digest.Context.finish { algorithm := a, state := .Fresh } ⦃ P ⦄ := by
  simpa [high.digest.digest, high.digest.Context.finish, high.digest.State.finish] using h

end rind.x86_64
