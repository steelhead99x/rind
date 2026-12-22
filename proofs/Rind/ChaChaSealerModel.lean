module
public import Rind.ChaChaCursor
public import Rind.VgCurve25519
@[expose] public section

/-! The incremental ChaCha20-Poly1305 sealer. The cursor stores the unused
suffix of block instead of its already-consumed prefix. The translated
apply_keystream wrapper constructs the same counter and nonce. We model the
second cipher call at the incremented counter, quoting both backends' updates
below. Entry guards and public_slice do not change bytes. The replacement
zero key is dead after the consuming public finish.

```rust
const MAX_LEN: u64 = (1 << 38) - 64;

pub(crate) struct ChaCha20Poly1305Sealer<'a> {
    key: ZeroableBorrow<'a, ChaCha20Poly1305>,
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    poly: Poly1305,
    /// The keystream of the block the message so far ends in, when it is not
    /// whole blocks; its first `len % 64` bytes are used.
    block: [u8; 64],
    aad_len: u64,
    len: u64,
}

impl<'a> ChaCha20Poly1305Sealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, after hashing `aad`.
    pub(crate) fn new(key: &'a ChaCha20Poly1305, nonce: &[u8; 12], aad: &[u8]) -> Self {
        let _entry = Entry::new_secret();
        // Block 0's first half keys Poly1305.
        let mut poly_key = [0u8; 32];
        chacha20(key, nonce, 0).cipher(&mut poly_key);
        let mut poly = Poly1305::new(&poly_key);
        poly.add_bytes(aad);
        poly.add_bytes(padding(aad.len() as u64));

        Self {
            key: ZeroableBorrow::new(key),
            nonce: *nonce,
            counter: 1,
            poly,
            block: [0; 64],
            aad_len: aad.len() as u64,
            len: 0,
        }
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^38 - 64 bytes.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "len % 64 < 64, so 64 - pos does not wrap"
    )]
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        let len = self
            .len
            .checked_add(inout.len() as u64)
            .filter(|&len| len <= MAX_LEN)
            .ok_or(Error::WrongLength)?;
        let _entry = Entry::new_secret();

        // First, the rest of a block the last piece ended in.
        let pos = (self.len % 64) as usize;
        let (head, rest) = inout.split_at_mut(((64 - pos) % 64).min(inout.len()));
        for (byte, stream) in head.iter_mut().zip(self.block.iter().skip(pos)) {
            *byte ^= *stream;
        }

        if !rest.is_empty() {
            let mut chacha = chacha20(self.key.get(), &self.nonce, self.counter);
            let (blocks, tail) = rest.split_at_mut(rest.len() / 64 * 64);
            chacha.cipher(blocks);
            // A partial block keeps the rest of its keystream for the next
            // piece.
            if !tail.is_empty() {
                self.block = [0; 64];
                chacha.cipher(&mut self.block);
                for (byte, stream) in tail.iter_mut().zip(&self.block) {
                    *byte ^= *stream;
                }
            }
            self.counter = self.counter.wrapping_add(rest.len().div_ceil(64) as u32);
        }

        self.poly.add_bytes(inout);
        self.len = len;
        low::ct::public_slice(inout);
        Ok(())
    }

    /// Pads the message, hashes the lengths, and returns the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        let _entry = Entry::new_secret();
        self.poly.add_bytes(padding(self.len));
        self.poly.add_bytes(&self.aad_len.to_le_bytes());
        self.poly.add_bytes(&self.len.to_le_bytes());
        // A placeholder takes the state's place, so the sealer can still wipe
        // what it holds.
        let poly = core::mem::replace(&mut self.poly, Poly1305::new(&[0; 32]));
        let mut tag = poly.finish();
        low::ct::public_slice(&mut tag);
        tag
    }
}

fn chacha20(key: &ChaCha20Poly1305, nonce: &[u8; 12], counter: u32) -> ChaCha20 {
    let mut counter_nonce = [0u8; 16];
    let (c, n) = counter_nonce.split_at_mut(4);
    c.copy_from_slice(&counter.to_le_bytes());
    n.copy_from_slice(nonce);
    ChaCha20::new(&key.key, &counter_nonce)
}

fn padding(len: u64) -> &'static [u8] {
    &[0u8; 16][..((16 - len % 16) % 16) as usize]
}

    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        match (self.vg, self.ssse3, buffer.len()) {
            (Some(vg), _, 65..) => cipher_vg(vg, &self.key, &self.counter_nonce, buffer),
            // SAFETY: the buffer is at least `SSSE3_4X_MIN_LEN` bytes.
            (None, Some(t), SSSE3_4X_MIN_LEN..) => unsafe {
                cipher_ssse3_4x(t, &self.key, &self.counter_nonce, buffer)
            },
            _ => chacha20::cipher(&self.key, &self.counter_nonce, buffer),
        }
        self.counter_nonce[0] =
            self.counter_nonce[0].wrapping_add(buffer.len().div_ceil(64) as u32);
    }

    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        // Below three blocks on SVE2 or four on NEON, the scalar loop
        // avoids setting up VG's 768-byte streaming state.
        match (self.sve2, buffer.len()) {
            (Some(_), 192..) | (None, 256..) => {
                cipher_vg(self.sve2, &self.key, &self.counter_nonce, buffer)
            }
            _ => cipher_scalar(&self.key, &self.counter_nonce, buffer),
        }
        self.counter_nonce[0] =
            self.counter_nonce[0].wrapping_add(buffer.len().div_ceil(64) as u32);
    }

```
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor
namespace rind.chacha_sealer

abbrev Cipher := BitVec 32 → Bytes → Result Bytes

/-- Whole blocks in place, then a single block of zeros for any tail. -/
def fresh (cipher : Cipher) (c : BitVec 32) (r : Bytes) : Result (Cursor × Bytes) := do
  let i := r.length / 64 * 64
  let t := r.drop i
  let out ← cipher c (r.take i)
  let counter := c + BitVec.ofNat 32 ((r.length+63)/64)
  if t.isEmpty then ok (⟨counter,[]⟩,out)
  else
    let stream ← cipher (c + BitVec.ofNat 32 (r.length/64)) (List.replicate 64 0)
    ok (⟨counter,stream.drop t.length⟩,out ++ xorBytes t stream)

def piece (cipher : Cipher) (s : Cursor) (x : Bytes) : Result (Cursor × Bytes) := do
  if x.length ≤ s.unused.length then
    ok ({s with unused := s.unused.drop x.length},xorBytes x s.unused)
  else
    let head := xorBytes (x.take s.unused.length) s.unused
    let (cur,out) ← fresh cipher s.counter (x.drop s.unused.length)
    ok (cur,head ++ out)

def accepted (len count : Nat) : Prop := len + count < 2^64 ∧ len + count ≤ limit

instance (len count : Nat) : Decidable (accepted len count) := by unfold accepted; infer_instance

def padding (len : Nat) : Bytes := List.replicate ((16 - len%16)%16) 0

def raw (xs : Bytes) : List U8 := xs.map fun x => ⟨x⟩

@[simp] theorem bvs_raw (xs : Bytes) : bvs (raw xs) = xs := by
  simp [raw,bvs,Function.comp_def]

@[simp] theorem length_raw (xs : Bytes) : (raw xs).length = xs.length := by simp [raw]

def Correct (k n : Bytes) (cipher : Cipher) : Prop :=
  ∀ c x, x.length ≤ Usize.max → c.toNat + (x.length+63)/64 ≤ 2^32 →
    cipher c x ⦃ out => out = chacha20.encrypt k c n x ⦄

theorem fresh_spec {k n cipher} (h : Correct k n cipher) (hk : k.length = 32) (hn : n.length = 12)
    (c : BitVec 32) (r : Bytes) (hu : r.length ≤ Usize.max)
    (hc : c.toNat + (r.length+63)/64 ≤ 2^32) :
    fresh cipher c r ⦃ s out => s = next k n c r ∧ out = chacha20.encrypt k c n r ⦄ := by
  let i := r.length/64*64
  let t := r.drop i
  let d := c + BitVec.ofNat 32 (r.length/64)
  have he := vg.encrypt_append k c n (r.take i) t (r.length/64) (by simp only [List.length_take,i]; omega)
  rw [show r.take i ++ t = r from List.take_append_drop _ _] at he
  have ht : t.length = r.length - i := List.length_drop
  unfold fresh
  simp only
  apply WP.spec_bind (h c (r.take i) (by simp; omega) (by simp only [List.length_take]; omega))
  rintro _ rfl
  rw [he]
  by_cases hz : t = []
  · have hnil : (r.drop (r.length/64*64)).isEmpty = true := by change t.isEmpty = _; rw [hz]; rfl
    simp only [hnil,↓reduceIte,WP.spec_ok,next,hz]
    exact ⟨rfl,(List.append_nil _).symm⟩
  · have hne : ¬ (r.drop (r.length/64*64)).isEmpty = true := by
      change ¬ t.isEmpty = true; simpa
    have hpos := List.length_pos_of_ne_nil hz
    have hd : d.toNat + 1 ≤ 2^32 := by
      unfold i at ht
      simp only [d,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    rw [ite_eq_right hne]
    apply WP.spec_bind (h d (List.replicate 64 0) (by simp; scalar_tac) (by simpa using hd))
    intro stream hstream
    have b := s2n.length_block k d n hk hn
    have z : chacha20.encrypt k d n (List.replicate 64 0) = chacha20.block k d n := by
      rw [short _ _ _ _ (by simp),zeros,List.take_of_length_le b.le]
    rw [z] at hstream
    subst stream
    rw [short k n t d (by unfold i at ht; omega)]
    simp only [WP.spec_ok,next,hne]
    exact ⟨rfl,rfl⟩

theorem piece_spec {k n cipher} (h : Correct k n cipher) (hk : k.length = 32) (hn : n.length = 12)
    {msg ct s} (hs : Valid k n msg ct s) (x : Bytes) (hu : x.length ≤ Usize.max)
    (hl : msg.length + x.length ≤ limit) :
    piece cipher s x ⦃ s' out => out.length = x.length ∧ Valid k n (msg ++ x) (ct ++ out) s' ⦄ := by
  have size {s' out} (v : Valid k n (msg ++ x) (ct ++ out) s') : out.length = x.length := by
    have e := congrArg List.length (output v)
    rw [vg.length_encrypt _ _ _ _ hk hn,List.length_append,List.length_append,← output hs,
      vg.length_encrypt _ _ _ _ hk hn] at e
    omega
  unfold piece
  split
  · rename_i hx
    have v := buffered hs x hx
    exact (WP.spec_ok _).2 ⟨size v,v⟩
  · rename_i hx
    have lt := Nat.lt_of_not_ge hx
    apply WP.spec_bind (fresh_spec h hk hn _ _ (by rw [List.length_drop]; omega) (room hs.1 x hl lt))
    rintro ⟨_,_⟩ ⟨rfl,rfl⟩
    have v := advanced hs x lt hk hn
    exact (WP.spec_ok _).2 ⟨size v,v⟩

end rind.chacha_sealer
