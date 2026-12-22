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

const GROUP: usize = 512;

pub(crate) struct ChaCha20Poly1305Sealer<'a> {
    key: ZeroableBorrow<'a, ChaCha20Poly1305>,
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    poly: Poly1305,
    /// The keystream of the block the message so far ends in, when it is not
    /// whole blocks, after `len % 64` bytes that are not read again.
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
            let groups = blocks.len() / GROUP * GROUP;
            if tail.is_empty() || groups == blocks.len() {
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
            } else {
                let (groups, last) = rest.split_at_mut(groups);
                chacha.cipher(groups);
                self.block = cipher_last(&mut chacha, last);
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

fn cipher_last(chacha: &mut ChaCha20, last: &mut [u8]) -> [u8; 64] {
    let end = last.len().div_ceil(64) * 64;
    let mut group = [0u8; GROUP];
    group[..last.len()].copy_from_slice(last);
    chacha.cipher(&mut group[..end]);
    last.copy_from_slice(&group[..last.len()]);
    let mut block = [0; 64];
    block.copy_from_slice(&group[end - 64..end]);
    block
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
def blockwise (cipher : Cipher) (c : BitVec 32) (r : Bytes) : Result (Cursor × Bytes) := do
  let i := r.length / 64 * 64
  let t := r.drop i
  let out ← cipher c (r.take i)
  let counter := c + BitVec.ofNat 32 ((r.length+63)/64)
  if t.isEmpty then ok (⟨counter,[]⟩,out)
  else
    let stream ← cipher (c + BitVec.ofNat 32 (r.length/64)) (List.replicate 64 0)
    ok (⟨counter,stream.drop t.length⟩,out ++ xorBytes t stream)

/-- The first `g` bytes in place, then the rest padded with zeros to whole
blocks, so its last block's unused keystream follows it. -/
def grouped (cipher : Cipher) (c : BitVec 32) (r : Bytes) (g : Nat) : Result (Cursor × Bytes) := do
  let t := r.drop g
  let out ← cipher c (r.take g)
  let group ← cipher (c + BitVec.ofNat 32 (g/64))
    (t ++ List.replicate ((t.length+63)/64*64 - t.length) 0)
  ok (⟨c + BitVec.ofNat 32 ((r.length+63)/64),group.drop t.length⟩,out ++ group.take t.length)

/-- Block by block, unless whole blocks and a partial one follow the last whole
group of 512 bytes, which is `GROUP` on the two backends this models. -/
def fresh (cipher : Cipher) (c : BitVec 32) (r : Bytes) : Result (Cursor × Bytes) :=
  let blocks := r.length / 64 * 64
  let groups := blocks / 512 * 512
  if r.length = blocks ∨ groups = blocks then blockwise cipher c r else grouped cipher c r groups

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

theorem blockwise_spec {k n cipher} (h : Correct k n cipher) (hk : k.length = 32) (hn : n.length = 12)
    (c : BitVec 32) (r : Bytes) (hu : r.length ≤ Usize.max)
    (hc : c.toNat + (r.length+63)/64 ≤ 2^32) :
    blockwise cipher c r ⦃ s out => s = next k n c r ∧ out = chacha20.encrypt k c n r ⦄ := by
  let i := r.length/64*64
  let t := r.drop i
  let d := c + BitVec.ofNat 32 (r.length/64)
  have he := vg.encrypt_append k c n (r.take i) t (r.length/64) (by simp only [List.length_take,i]; omega)
  rw [show r.take i ++ t = r from List.take_append_drop _ _] at he
  have ht : t.length = r.length - i := List.length_drop
  unfold blockwise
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

/-- Encrypting zeros after `t`, to the end of its last block, encrypts `t` and
gives the keystream `next` keeps. -/
theorem padded (k n : Bytes) (c : BitVec 32) (t : Bytes) (hk : k.length = 32) (hn : n.length = 12) :
    chacha20.encrypt k c n (t ++ List.replicate ((t.length+63)/64*64 - t.length) 0) =
      chacha20.encrypt k c n t ++ (next k n c t).unused := by
  have h := resume k n t (List.replicate ((t.length+63)/64*64 - t.length) 0) c hk hn
  have hu : (next k n c t).unused.length = (t.length+63)/64*64 - t.length := by
    simp only [next]
    split
    · rename_i hz
      simp only [List.isEmpty_iff,List.drop_eq_nil_iff] at hz
      simp only [List.length_nil]; omega
    · rename_i hz
      simp only [List.isEmpty_iff,List.drop_eq_nil_iff] at hz
      rw [List.length_drop,s2n.length_block _ _ _ hk hn,List.length_drop]
      omega
  rw [h,future,zeros,List.take_of_length_le hu.le,
    List.drop_eq_nil_of_le (by rw [List.length_replicate]; exact hu.ge)]
  exact congrArg (chacha20.encrypt k c n t ++ ·) (List.append_nil _)

theorem grouped_spec {k n cipher} (h : Correct k n cipher) (hk : k.length = 32) (hn : n.length = 12)
    (c : BitVec 32) (r : Bytes) (g : Nat) (hg : g < r.length) (ha : g % 64 = 0)
    (hb : r.length - g ≤ 512) (hu : r.length ≤ Usize.max)
    (hc : c.toNat + (r.length+63)/64 ≤ 2^32) :
    grouped cipher c r g ⦃ s out => s = next k n c r ∧ out = chacha20.encrypt k c n r ⦄ := by
  have ht : (r.drop g).length = r.length - g := List.length_drop
  have hi : (r.take g).length = 64 * (g/64) := by rw [List.length_take]; omega
  have he := vg.encrypt_append k c n (r.take g) (r.drop g) (g/64) hi
  rw [List.take_append_drop] at he
  -- The rest, from its own counter, leaves the keystream the whole piece does.
  have hnext : next k n (c + BitVec.ofNat 32 (g/64)) (r.drop g) = next k n c r := by
    have hdrop : r.drop (r.length/64*64) = (r.drop g).drop ((r.drop g).length/64*64) := by
      rw [List.drop_drop,ht]
      exact congrArg (r.drop ·) (by omega)
    have h1 : (r.length+63)/64 = g/64 + ((r.drop g).length+63)/64 := by omega
    have h2 : r.length/64 = g/64 + (r.drop g).length/64 := by omega
    simp only [next]
    rw [hdrop,h1,h2]
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
  have hlen : (r.drop g ++ List.replicate (((r.drop g).length+63)/64*64 - (r.drop g).length)
      (0 : BitVec 8)).length = ((r.drop g).length+63)/64*64 := by
    rw [List.length_append,List.length_replicate]; omega
  have hd : (c + BitVec.ofNat 32 (g/64)).toNat + ((r.drop g).length+63)/64 ≤ 2^32 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have hmax : 512 ≤ Usize.max := by scalar_tac
  unfold grouped
  simp only
  apply WP.spec_bind (h c (r.take g) (by rw [hi]; omega) (by rw [hi]; omega))
  rintro _ rfl
  apply WP.spec_bind (h (c + BitVec.ofNat 32 (g/64)) (r.drop g ++ List.replicate
    (((r.drop g).length+63)/64*64 - (r.drop g).length) 0) (by rw [hlen]; omega) (by rw [hlen]; omega))
  intro group hgroup
  rw [padded _ _ _ _ hk hn,hnext] at hgroup
  subst group
  have hel : (chacha20.encrypt k (c + BitVec.ofNat 32 (g/64)) n (r.drop g)).length =
    (r.drop g).length := vg.length_encrypt _ _ _ _ hk hn
  simp only [WP.spec_ok]
  rw [List.drop_left' hel,List.take_left' hel]
  exact ⟨rfl,he.symm⟩

theorem fresh_spec {k n cipher} (h : Correct k n cipher) (hk : k.length = 32) (hn : n.length = 12)
    (c : BitVec 32) (r : Bytes) (hu : r.length ≤ Usize.max)
    (hc : c.toNat + (r.length+63)/64 ≤ 2^32) :
    fresh cipher c r ⦃ s out => s = next k n c r ∧ out = chacha20.encrypt k c n r ⦄ := by
  unfold fresh
  simp only
  split
  · exact blockwise_spec h hk hn c r hu hc
  · exact grouped_spec h hk hn c r _ (by omega) (by omega) (by omega) hu hc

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
