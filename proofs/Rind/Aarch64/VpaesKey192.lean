module
public import Rind.Aarch64.VpaesKey256
@[expose] public section

/-! Each pair of six-word steps yields three round keys. In v6 the
last two words occupy the high half. The low half is zero for smear. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale rind.simd
open rind.aarch64.gcm8x192 (byte_ofVBytes)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def encWord (w : BitVec 32) := lane32 (encode (broadcast w)) 0

theorem enc_byte (x : BitVec 32) (i : Nat) (hi : i < 4) :
    wbyte (encWord x) i = basis (wbyte x i) := by
  simp only [encWord, broadcast, wbyte_lane32 _ _ hi, Nat.mul_zero, Nat.zero_add, encode,
    byte_ofVBytes _ (show i < 16 by omega), byte_mkfour _ _ _ _ (show i < 16 by omega), ite_self,
    Nat.mod_eq_of_lt hi]

theorem enc_lane (x : Quad32) (j : Nat) (hj : j < 4) :
    lane32 (encode x) j = encWord (lane32 x j) := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [enc_byte _ _ hi, wbyte_lane32 _ _ hi, wbyte_lane32 _ _ hi, encode, byte_ofVBytes _ (by omega)]

theorem enc_pack (a b c d : BitVec 32) :
    encode (mkfour a b c d) = mkfour (encWord a) (encWord b) (encWord c) (encWord d) := by
  apply eq_of_byte_eq
  intro i hi
  rw [encode, byte_ofVBytes _ hi, byte_mkfour _ _ _ _ hi, byte_mkfour _ _ _ _ hi]
  split_ifs <;> rw [enc_byte _ _ (by omega)]

theorem enc_xor (x y : BitVec 32) : encWord (x ^^^ y) = encWord x ^^^ encWord y := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [enc_byte _ _ hi, wbyte_xor, wbyte_xor, enc_byte _ _ hi, enc_byte _ _ hi, basis_xor]

theorem enc_zero : encWord 0 = 0 := by decide +kernel

def carry192 (kw : Words) (j : Nat) := mkfour 0 0 (keyWord .AES_192 kw (6*j+4)) (keyWord .AES_192 kw (6*j+5))

def lastFour (kw : Words) (j : Nat) :=
  mkfour (lane32 (key192 kw j) 2) (lane32 (key192 kw j) 3)
    (keyWord .AES_192 kw (6*j+4)) (keyWord .AES_192 kw (6*j+5))

theorem full192 (kw : Words) (j : Nat) :
    full j (lastFour kw j) (key192 kw j) = key192 kw (j+1) := by
  rw [full, key192_succ]
  have eq : vword (lastFour kw j) 3 = keyWord .AES_192 kw (6*j+5) := (lane32_mkfour _ _ _ _).2.2.2
  rw [eq]

theorem word192 (kw : Words) (j : Nat) :
    keyWord .AES_192 kw (6*(j+1)+4) = keyWord .AES_192 kw (6*j+4) ^^^ lane32 (key192 kw (j+1)) 3 ∧
    keyWord .AES_192 kw (6*(j+1)+5) = keyWord .AES_192 kw (6*j+5) ^^^ keyWord .AES_192 kw (6*(j+1)+4) := by
  rw [key192, (lane32_mkfour _ _ _ _).2.2.2, show 6*(j+1)+3 = 6*j+9 by omega,
    show 6*(j+1)+4 = 6*j+10 by omega, show 6*(j+1)+5 = 6*j+11 by omega]
  exact ⟨keyWord192_4 kw j, keyWord192_5 kw j⟩

variable {k : Setup} {s : S} {j i : Nat}

theorem Written.smear (h : Written k i s)
    (v6 : s.vg.v .v6 = encode (carry192 k.kw j)) (v7 : s.vg.v .v7 = encode (key192 k.kw (j+1))) :
    ∃ t u, Exec I smearCall s t u ∧ Written k i u ∧ u.vg.gpr .x0 = s.vg.gpr .x0 ∧
      u.vg.v .v0 = encode (lastFour k.kw (j+1)) ∧ u.vg.v .v6 = encode (carry192 k.kw (j+1)) ∧
      u.vg.v .v7 = s.vg.v .v7 ∧ u.vg.v .v8 = s.vg.v .v8 := by
  rw [carry192, enc_pack, enc_zero] at v6
  have hi (l : Nat) (hl : l < 4) :
      vword ((jump s).vg.v .v7) l = encWord (lane32 (key192 k.kw (j+1)) l) := by
    change lane32 (s.vg.v .v7) l = _
    rw [v7, enc_lane _ _ hl]
  obtain ⟨u, e, x, y, m, f⟩ := smear_correct (jump s) _ _ _ _ (hi 2 (by decide)) (hi 3 (by decide)) v6
  obtain ⟨a, b⟩ := word192 k.kw j
  refine ⟨_, u, called _ (.block e) (f.gpr _ (by decide)), h.call.step m f (by decide) (by decide),
    f.gpr .x0 (by decide), ?_, ?_, f.v .v7 (by decide), f.v .v8 (by decide)⟩
  · rw [x, lastFour, b, a, enc_pack]; simp only [enc_xor]
  · rw [y, carry192, b, a, enc_pack, enc_zero]; simp only [enc_xor]

theorem join192 (kw : Words) (j : Nat) :
    ((encode (key192 kw (2*j+1)) ++ encode (carry192 kw (2*j))) >>> 64).extractLsb' 0 128 =
      encode (roundKey .AES_192 kw (3*j+1)) := by
  have hi (x : BitVec 256) : x.extractLsb' 0 128 = x.setWidth 128 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [hi, ext_hi, enc_lane _ 2 (by decide), enc_lane _ 3 (by decide), enc_lane _ 0 (by decide),
    enc_lane _ 1 (by decide), carry192, (lane32_mkfour _ _ _ _).2.2.1, (lane32_mkfour _ _ _ _).2.2.2,
    roundKey192_odd1, enc_pack]

theorem clear192 (kw : Words) (j : Nat) :
    VG.AArch64.setLane (encode (lastFour kw j)) 64 0 0 = encode (carry192 kw j) := by
  rw [lastFour, carry192, enc_pack, enc_pack, enc_zero]
  generalize encWord _ = a
  simp only [VG.AArch64.setLane, mkfour]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  split_ifs <;> simp_all <;> omega

structure Before192 (k : Setup) (j : Nat) (s : S) : Prop extends Written k (3*j) s where
  count : s.vg.gpr .x0 = left 4 j
  v0 : s.vg.v .v0 = encode (lastFour k.kw (2*j))
  v6 : s.vg.v .v6 = encode (carry192 k.kw (2*j))
  v7 : s.vg.v .v7 = encode (key192 k.kw (2*j))
  rc : s.vg.v .v8 = rcon (2*j)

structure After192 (k : Setup) (j : Nat) (s : S) : Prop extends Written k (3*j-1) s where
  count : s.vg.gpr .x0 = left 4 j
  v0 : s.vg.v .v0 = encode (k.key (3*j))
  v6 : s.vg.v .v6 = encode (carry192 k.kw (2*j-1))
  v7 : s.vg.v .v7 = encode (key192 k.kw (2*j))
  rc : s.vg.v .v8 = rcon (2*j)

def head192 := seqs [decrement, roundCall, .block [vop (.ext .v0 .v6 .v0 8)], mangleCall,
  smearCall, mangleCall, roundCall]

theorem step192 (a : k.alg = .AES_192) (b : Buffers k) (hj : j < 4) (h : Before192 k j s) :
    ∃ t u, Exec I head192 s t u ∧ After192 k (j+1) u := by
  have hn : nr k.alg = 12 := by rw [a]; rfl
  obtain ⟨e, w, c⟩ := h.toWritten.dec h.count hj (by decide)
  obtain ⟨_, v, f, p, cv, x, y, rc, keep⟩ := w.round (by omega) h.v0 h.v7 h.rc (full192 _ _)
  have v6 : v.vg.v .v6 = encode (carry192 k.kw (2*j)) := keep.trans h.v6
  let z : S := {v with vg := v.vg.setV .v0 (((v.vg.v .v0 ++ v.vg.v .v6) >>> 64).extractLsb' 0 128)}
  have ext : Exec I (.block [vop (.ext .v0 .v6 .v0 8)]) v [] z := .block rfl
  have frame : Frame v z [.v0] [] := by unfold z; a64_out
  have q := p.step (u := z) rfl frame (by decide) (by decide)
  have key : z.vg.v .v0 = encode (k.key (3*j+1)) := by
    simp only [z, v_setV, ↓reduceIte, x, v6, Setup.key, a, join192]
  obtain ⟨_, u, g, r, cu, vu⟩ := q.store b (by omega) key
  obtain ⟨_, t, l, r', ct, x', y', t7, t8⟩ :=
    r.smear ((vu .v6 (by decide)).trans v6) ((vu .v7 (by decide)).trans y)
  have key' : t.vg.v .v0 = encode (k.key (3*j+2)) := by
    rw [x', lastFour, Setup.key, a, roundKey192_odd2]
  obtain ⟨_, o, m, r'', co, vo⟩ := r'.store b (by omega) key'
  have a0 := (vo .v0 (by decide)).trans x'
  have a7 := (vo .v7 (by decide)).trans (t7.trans ((vu .v7 (by decide)).trans y))
  have a8 := (vo .v8 (by decide)).trans (t8.trans ((vu .v8 (by decide)).trans rc))
  obtain ⟨_, out, n, done, count, k0, k7, k8, k6⟩ := r''.round (by omega) a0 a7 a8 (full192 _ _)
  refine ⟨_, out, .seq e (.seq f (.seq ext (.seq g (.seq l (.seq m n))))), ?_⟩
  refine ⟨by rw [show 3*(j+1)-1 = 3*j+1+1 by omega]; exact done,
    count.trans (co.trans (ct.trans (cu.trans (cv.trans c)))), ?_, ?_, ?_, ?_⟩
  · rw [Setup.key, a, show 3*(j+1) = 3*j+3 by omega, roundKey192_even]; exact k0
  · rw [show 2*(j+1)-1 = 2*j+1 by omega]; exact k6.trans ((vo .v6 (by decide)).trans y')
  · rw [show 2*(j+1) = 2*j+2 by omega]; exact k7
  · rw [show 2*(j+1) = 2*j+2 by omega]; exact k8

theorem next192 (a : k.alg = .AES_192) (b : Buffers k) (hj : 0 < j) (hl : j < 4)
    (h : After192 k j s) : ∃ t u, Exec I (.seq mangleCall smearCall) s t u ∧ Before192 k j u := by
  have hn : nr k.alg = 12 := by rw [a]; rfl
  have sub : 3*j-1+1 = 3*j := by omega
  obtain ⟨_, v, e, q, cv, keep⟩ := h.toWritten.store b (by omega) (by rw [sub]; exact h.v0)
  rw [sub] at q
  have h7 := (keep .v7 (by decide)).trans h.v7
  have eq : 2*j-1+1 = 2*j := by omega
  have y : v.vg.v .v7 = encode (key192 k.kw (2*j-1+1)) := by rw [eq, h7]
  obtain ⟨_, u, f, w, c, x, y6, y7, r⟩ := q.smear ((keep .v6 (by decide)).trans h.v6) y
  rw [eq] at x y6
  exact ⟨_, u, .seq e f, w, c.trans (cv.trans h.count), x, y6, y7.trans h7,
    r.trans ((keep .v8 (by decide)).trans h.rc)⟩

def init192 : List Ins := [vop (.mov .v6 .v0), vop (.logic .eor .v4 .v4 .v4),
  vop (.insE .d2 .v6 0 .v4 0), .vg (.movz .x .x0 4 0)]

theorem init192_run (s : S) (kw : Words) (h : s.vg.v .v0 = encode (lastFour kw 0)) :
    ∃ u, execBlock I init192 s = some (u, []) ∧ u.vg.gpr .x0 = left 4 0 ∧
      u.vg.v .v6 = encode (carry192 kw 0) ∧ u.vg.mem = s.vg.mem ∧ Frame s u [.v4,.v6] [.x0] := by
  apply ex_of_eq
  · rw [execBlock_acc, init192]
    a64_run [vop, VArr.esize, BitVec.xor_self, h]
    rfl
  · rfl
  · refine ⟨rfl, ?_, ?_⟩
    · exact clear192 kw 0
    · a64_out

theorem run192 (a : k.alg = .AES_192) (b : Buffers k) (h : Written k 0 s)
    (input : TailInput s true (lastFour k.kw 0)) (v7 : s.vg.v .v7 = encode (k.key 0))
    (rc : s.vg.v .v8 = rcon 0) : ∃ t u, Exec I schedule192 s t u ∧ FinalKey k u := by
  have hn : nr k.alg = 12 := by rw [a]; rfl
  suffices ∃ t u, Exec I schedule192 s t u ∧ After192 k 4 u by
    obtain ⟨_, u, e, z⟩ := this
    exact ⟨_, u, e, ⟨by rw [hn]; exact z.toWritten, z.count, by rw [hn]; exact z.v0⟩⟩
  apply schedule_loop (n := 4) (head := head192) (tail := .seq mangleCall smearCall) (init :=
    seqs [.block (tailCode true), transformCall, .block init192])
    (Before192 k) (After192 k) (by decide) (by decide) _ (fun _ hj _ => step192 a b hj)
    (fun _ hj hl _ => next192 a b hj hl) (fun _ _ h => h.count)
  obtain ⟨_, v, e, q, x, y, r⟩ := loadTail h input
  obtain ⟨_, u, f, p, x', y', r'⟩ := encodeTail q
  rw [x] at x'
  obtain ⟨z, g, c, v6, m, fr⟩ := init192_run u k.kw x'
  rw [Setup.key, a, roundKey192_zero] at v7
  exact ⟨_, z, .seq e (.seq f (.block g)), p.step m fr (by decide) (by decide), c,
    (fr.v .v0 (by decide)).trans x', v6, (fr.v .v7 (by decide)).trans (y'.trans (y.trans v7)),
    (fr.v .v8 (by decide)).trans (r'.trans (r.trans rc))⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.run192' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.run192
