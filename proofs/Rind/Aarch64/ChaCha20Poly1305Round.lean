import Rind.Aarch64.Asm
import Rind.Aarch64.ChaCha20Poly1305Vec
import RindIsa.AArch64
import Rind.ChaCha20Spec

open VG VG.AArch64 Rind.AArch64 rind.spec.chacha20

/-!
# One ChaCha20 double round on NEON

`doubleRound1` is the one-block double round in aws-lc's aarch64
ChaCha20-Poly1305 (`v0`, `v5`, `v10`, `v15`, scratch `v20`, and `v26` the
rotate-left-8 table). `doubleRound1_inner` runs that block on the model: those
four registers become RFC 8439's `inner_block` (`chacha20.innerBlock`) of the
sixteen words they held, lane `j` of row `k` being word `4k + j`.
-/

namespace rind.aarch64.chacha20poly1305asm

/-- Column quarter round of `doubleRound1`, then the diagonal shuffle. -/
def colOps : List VOp :=
  [.add .s4 .v0 .v0 .v5, .logic .eor .v15 .v15 .v0, .rev .rev32h .v15 .v15,
   .add .s4 .v10 .v10 .v15, .logic .eor .v5 .v5 .v10,
   .shift .ushr .s4 .v20 .v5 20, .shift .sli .s4 .v20 .v5 12,
   .add .s4 .v0 .v0 .v20, .logic .eor .v15 .v15 .v0, .tbl .v15 .v15 .v26,
   .add .s4 .v10 .v10 .v15, .logic .eor .v20 .v20 .v10,
   .shift .ushr .s4 .v5 .v20 25, .shift .sli .s4 .v5 .v20 7,
   .ext .v5 .v5 .v5 4, .ext .v10 .v10 .v10 8, .ext .v15 .v15 .v15 12]

/-- Diagonal quarter round of `doubleRound1`, then the shuffle back. -/
def diagOps : List VOp :=
  [.add .s4 .v0 .v0 .v5, .logic .eor .v15 .v15 .v0, .rev .rev32h .v15 .v15,
   .add .s4 .v10 .v10 .v15, .logic .eor .v5 .v5 .v10,
   .shift .ushr .s4 .v20 .v5 20, .shift .sli .s4 .v20 .v5 12,
   .add .s4 .v0 .v0 .v20, .logic .eor .v15 .v15 .v0, .tbl .v15 .v15 .v26,
   .add .s4 .v10 .v10 .v15, .logic .eor .v20 .v20 .v10,
   .shift .ushr .s4 .v5 .v20 25, .shift .sli .s4 .v5 .v20 7,
   .ext .v5 .v5 .v5 12, .ext .v10 .v10 .v10 8, .ext .v15 .v15 .v15 4]

/-- `doubleRound1`, one instruction at a time, as `VOp`s. -/
def doubleRound1Ops : List VOp := colOps ++ diagOps

/-- ChaCha20's double round over one block: `v0`, `v5`, `v10`, `v15`. -/
def doubleRound1 : List Rind.AArch64.Instr :=
  doubleRound1Ops.map fun op => Rind.AArch64.Instr.vg (VG.AArch64.Instr.vop op)

/-- The sixteen words, lane `j` of row `k` at index `4k + j`. -/
def wordsOf (a b c d : BitVec 128) : List Word :=
  [vword a 0, vword a 1, vword a 2, vword a 3,
   vword b 0, vword b 1, vword b 2, vword b 3,
   vword c 0, vword c 1, vword c 2, vword c 3,
   vword d 0, vword d 1, vword d 2, vword d 3]

theorem wordsOf_len (a b c d : BitVec 128) : (wordsOf a b c d).length = 16 := rfl

/-! ## Quarter rounds on a list of sixteen words -/

theorem get!_set_self {α} [Inhabited α] (l : List α) {i : Nat} {a : α} (h : i < l.length) :
    (l.set i a)[i]! = a := by
  simp [h]

theorem get!_set_ne {α} [Inhabited α] (l : List α) {i j : Nat} {a : α} (h : i ≠ j) :
    (l.set i a)[j]! = l[j]! := by
  simp [h]

theorem quarterRound_len (s : List Word) (x y z w : Nat) :
    (quarterRound s x y z w).length = s.length := by
  unfold quarterRound
  split <;> simp [List.length_set]

theorem quarterRound_skip (s : List Word) (x y z w i : Nat)
    (hx : i ≠ x) (hy : i ≠ y) (hz : i ≠ z) (hw : i ≠ w) :
    (quarterRound s x y z w)[i]! = s[i]! := by
  unfold quarterRound
  split
  rw [get!_set_ne (h := hw.symm), get!_set_ne (h := hz.symm),
    get!_set_ne (h := hy.symm), get!_set_ne (h := hx.symm)]

theorem quarterRound_at (s : List Word) (x y z w : Nat)
    (hx : x < s.length) (hy : y < s.length) (hz : z < s.length) (hw : w < s.length)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    let q := qr s[x]! s[y]! s[z]! s[w]!
    (quarterRound s x y z w)[x]! = q.1 ∧
    (quarterRound s x y z w)[y]! = q.2.1 ∧
    (quarterRound s x y z w)[z]! = q.2.2.1 ∧
    (quarterRound s x y z w)[w]! = q.2.2.2 := by
  intro q
  unfold quarterRound
  match hq : qr s[x]! s[y]! s[z]! s[w]! with
  | (a, b, c, d) =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [get!_set_ne (h := hxw.symm), get!_set_ne (h := hxz.symm), get!_set_ne (h := hxy.symm),
        get!_set_self _ hx]
      exact congrArg Prod.fst hq.symm
    · rw [get!_set_ne (h := hyw.symm), get!_set_ne (h := hyz.symm),
        get!_set_self _ (by simpa [List.length_set] using hy)]
      exact congrArg (fun t : Word × Word × Word × Word => t.2.1) hq.symm
    · rw [get!_set_ne (h := hzw.symm),
        get!_set_self _ (by simpa [List.length_set] using hz)]
      exact congrArg (fun t : Word × Word × Word × Word => t.2.2.1) hq.symm
    · rw [get!_set_self _ (by simpa [List.length_set] using hw)]
      exact congrArg (fun t : Word × Word × Word × Word => t.2.2.2) hq.symm

/-- The first `n` column quarter rounds. -/
def colN : Nat → List Word → List Word
  | 0, s => s
  | n + 1, s => quarterRound (colN n s) n (4 + n) (8 + n) (12 + n)

def colQR (s : List Word) : List Word := colN 4 s

theorem colN_len (s : List Word) (n : Nat) (hs : s.length = 16) : (colN n s).length = 16 := by
  induction n generalizing s with
  | zero => simpa [colN] using hs
  | succ n ih =>
    rw [colN, quarterRound_len]
    exact ih s hs

theorem colN_4 (s : List Word) : colN 4 s = colQR s := rfl

theorem colN_spec (s : List Word) (hs : s.length = 16) (n j : Nat) (hn : n ≤ 4) (hj : j < 4) :
    (j < n →
      (colN n s)[j]! = (qr s[j]! s[4 + j]! s[8 + j]! s[12 + j]!).1 ∧
      (colN n s)[4 + j]! = (qr s[j]! s[4 + j]! s[8 + j]! s[12 + j]!).2.1 ∧
      (colN n s)[8 + j]! = (qr s[j]! s[4 + j]! s[8 + j]! s[12 + j]!).2.2.1 ∧
      (colN n s)[12 + j]! = (qr s[j]! s[4 + j]! s[8 + j]! s[12 + j]!).2.2.2) ∧
    (n ≤ j →
      (colN n s)[j]! = s[j]! ∧
      (colN n s)[4 + j]! = s[4 + j]! ∧
      (colN n s)[8 + j]! = s[8 + j]! ∧
      (colN n s)[12 + j]! = s[12 + j]!) := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · omega
    · simp [colN]
  | succ n ih =>
    have hn' : n < 4 := by omega
    have ih := ih s hs (by omega : n ≤ 4)
    simp only [colN]
    have hlen : (colN n s).length = 16 := colN_len s n hs
    by_cases hjn : j = n
    · have hprev := ih.2 (by omega)
      rw [hjn] at hprev
      rw [hjn]
      have hx : n < (colN n s).length := by rw [hlen]; omega
      have hy : 4 + n < (colN n s).length := by rw [hlen]; omega
      have hz : 8 + n < (colN n s).length := by rw [hlen]; omega
      have hw : 12 + n < (colN n s).length := by rw [hlen]; omega
      have hat := quarterRound_at (colN n s) n (4 + n) (8 + n) (12 + n)
        hx hy hz hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2] at hat
      dsimp at hat
      refine ⟨fun _ => hat, fun h => ?_⟩
      omega
    · have hskip (i : Nat) (hi : i ≠ n) (hi4 : i ≠ 4 + n) (hi8 : i ≠ 8 + n) (hi12 : i ≠ 12 + n) :
          (quarterRound (colN n s) n (4 + n) (8 + n) (12 + n))[i]! = (colN n s)[i]! :=
        quarterRound_skip _ _ _ _ _ _ hi hi4 hi8 hi12
      by_cases hlt : j < n
      · have hdone := ih.1 hlt
        refine ⟨fun _ => ?_, fun h => ?_⟩
        · exact ⟨(hskip j (by omega) (by omega) (by omega) (by omega)).trans hdone.1,
            (hskip (4 + j) (by omega) (by omega) (by omega) (by omega)).trans hdone.2.1,
            (hskip (8 + j) (by omega) (by omega) (by omega) (by omega)).trans hdone.2.2.1,
            (hskip (12 + j) (by omega) (by omega) (by omega) (by omega)).trans hdone.2.2.2⟩
        · omega
      · have hprev := ih.2 (by omega)
        refine ⟨fun h => ?_, fun _ => ?_⟩
        · omega
        · exact ⟨(hskip j (by omega) (by omega) (by omega) (by omega)).trans hprev.1,
            (hskip (4 + j) (by omega) (by omega) (by omega) (by omega)).trans hprev.2.1,
            (hskip (8 + j) (by omega) (by omega) (by omega) (by omega)).trans hprev.2.2.1,
            (hskip (12 + j) (by omega) (by omega) (by omega) (by omega)).trans hprev.2.2.2⟩

def dA (j : Nat) : Nat := j
def dB (j : Nat) : Nat := 4 + (j + 1) % 4
def dC (j : Nat) : Nat := 8 + (j + 2) % 4
def dD (j : Nat) : Nat := 12 + (j + 3) % 4

/-- The first `n` diagonal quarter rounds. -/
def diagN : Nat → List Word → List Word
  | 0, s => s
  | n + 1, s => quarterRound (diagN n s) (dA n) (dB n) (dC n) (dD n)

def diagQR (s : List Word) : List Word := diagN 4 s

theorem diagN_len (s : List Word) (n : Nat) (hs : s.length = 16) : (diagN n s).length = 16 := by
  induction n generalizing s with
  | zero => simpa [diagN] using hs
  | succ n ih =>
    rw [diagN, quarterRound_len]
    exact ih s hs

theorem diag_lt (j : Nat) (_hj : j < 4) :
    dA j < 16 ∧ dB j < 16 ∧ dC j < 16 ∧ dD j < 16 := by
  match j with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => omega

theorem diag_dist (j : Nat) (_hj : j < 4) :
    dA j ≠ dB j ∧ dA j ≠ dC j ∧ dA j ≠ dD j ∧
      dB j ≠ dC j ∧ dB j ≠ dD j ∧ dC j ≠ dD j := by
  match j with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => omega

theorem diag_disj (j n : Nat) (hj : j < 4) (hn : n < 4) (hne : j ≠ n) :
    dA j ≠ dA n ∧ dA j ≠ dB n ∧ dA j ≠ dC n ∧ dA j ≠ dD n ∧
    dB j ≠ dA n ∧ dB j ≠ dB n ∧ dB j ≠ dC n ∧ dB j ≠ dD n ∧
    dC j ≠ dA n ∧ dC j ≠ dB n ∧ dC j ≠ dC n ∧ dC j ≠ dD n ∧
    dD j ≠ dA n ∧ dD j ≠ dB n ∧ dD j ≠ dC n ∧ dD j ≠ dD n := by
  match j, n with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => decide
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => omega
  | _ + 4, _ => omega
  | _, _ + 4 => omega

theorem diagN_spec (s : List Word) (hs : s.length = 16) (n j : Nat) (hn : n ≤ 4) (hj : j < 4) :
    (j < n →
      (diagN n s)[dA j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).1 ∧
      (diagN n s)[dB j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.1 ∧
      (diagN n s)[dC j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.2.1 ∧
      (diagN n s)[dD j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.2.2) ∧
    (n ≤ j →
      (diagN n s)[dA j]! = s[dA j]! ∧
      (diagN n s)[dB j]! = s[dB j]! ∧
      (diagN n s)[dC j]! = s[dC j]! ∧
      (diagN n s)[dD j]! = s[dD j]!) := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · omega
    · simp [diagN]
  | succ n ih =>
    have ih := ih s hs (by omega : n ≤ 4)
    simp only [diagN]
    have hlen : (diagN n s).length = 16 := diagN_len s n hs
    have hltn := diag_lt n (by omega)
    have hdist := diag_dist n (by omega)
    by_cases hjn : j = n
    · have hprev := ih.2 (by omega)
      rw [hjn] at hprev
      rw [hjn]
      have hat := quarterRound_at (diagN n s) (dA n) (dB n) (dC n) (dD n)
        (by rw [hlen]; exact hltn.1) (by rw [hlen]; exact hltn.2.1)
        (by rw [hlen]; exact hltn.2.2.1) (by rw [hlen]; exact hltn.2.2.2)
        hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2
      rw [hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2] at hat
      dsimp at hat
      refine ⟨fun _ => hat, fun h => ?_⟩
      omega
    · have hd := diag_disj j n hj (by omega) hjn
      have hskip (i : Nat) (h1 h2 h3 h4 : _) :
          (quarterRound (diagN n s) (dA n) (dB n) (dC n) (dD n))[i]! = (diagN n s)[i]! :=
        quarterRound_skip _ _ _ _ _ _ h1 h2 h3 h4
      by_cases hlt : j < n
      · have hdone := ih.1 hlt
        refine ⟨fun _ => ?_, fun h => ?_⟩
        · exact ⟨(hskip (dA j) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1).trans hdone.1,
            (hskip (dB j) hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1).trans hdone.2.1,
            (hskip (dC j) hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.1
              hd.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.1).trans hdone.2.2.1,
            (hskip (dD j) hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hdone.2.2.2⟩
        · omega
      · have hprev := ih.2 (Nat.not_lt.mp hlt)
        refine ⟨fun h => ?_, fun _ => ?_⟩
        · exfalso
          exact Nat.lt_irrefl j <| Nat.lt_of_lt_of_le h <|
            Nat.succ_le_of_lt <| Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h' => hjn h'.symm)
        · exact ⟨(hskip (dA j) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1).trans hprev.1,
            (hskip (dB j) hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1).trans hprev.2.1,
            (hskip (dC j) hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.1
              hd.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.1).trans hprev.2.2.1,
            (hskip (dD j) hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hprev.2.2.2⟩

theorem diagN_4 (s : List Word) : diagN 4 s = diagQR s := rfl

theorem innerBlock_split (s : List Word) : innerBlock s = diagQR (colQR s) := by
  rfl

theorem list_ext_get! {α} [Inhabited α] {l₁ l₂ : List α} (hl : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁[i]! = l₂[i]!) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i hi₁ hi₂
  have hi := h i hi₁
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.getD_some] at hi
  exact hi

theorem innerBlock_len (s : List Word) : (innerBlock s).length = s.length := by
  simp [innerBlock, quarterRound_len]

/-- Component `k` of a quarter-round result. -/
def laneWord (k : Nat) (q : Word × Word × Word × Word) : Word :=
  match k with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

theorem col_lane (s : List Word) (hs : s.length = 16) (k j : Nat) (hk : k < 4) (hj : j < 4) :
    (colQR s)[4 * k + j]! = laneWord k (qr s[j]! s[4 + j]! s[8 + j]! s[12 + j]!) := by
  have h := (colN_spec s hs 4 j (by decide) hj).1 (by omega)
  rw [colN_4] at h
  match k with
  | 0 => simpa [laneWord] using h.1
  | 1 => simpa [laneWord, show 4 * 1 + j = 4 + j by omega] using h.2.1
  | 2 => simpa [laneWord, show 4 * 2 + j = 8 + j by omega] using h.2.2.1
  | 3 => simpa [laneWord, show 4 * 3 + j = 12 + j by omega] using h.2.2.2
  | _ + 4 => omega

theorem words_at (a b c d : BitVec 128) (k j : Nat) (hk : k < 4) (hj : j < 4) :
    (wordsOf a b c d)[4 * k + j]! =
      laneWord k (vword a j, vword b j, vword c j, vword d j) := by
  match k, j with
  | 0, 0 => simp [wordsOf, laneWord]
  | 0, 1 => simp [wordsOf, laneWord]
  | 0, 2 => simp [wordsOf, laneWord]
  | 0, 3 => simp [wordsOf, laneWord]
  | 1, 0 => simp [wordsOf, laneWord]
  | 1, 1 => simp [wordsOf, laneWord]
  | 1, 2 => simp [wordsOf, laneWord]
  | 1, 3 => simp [wordsOf, laneWord]
  | 2, 0 => simp [wordsOf, laneWord]
  | 2, 1 => simp [wordsOf, laneWord]
  | 2, 2 => simp [wordsOf, laneWord]
  | 2, 3 => simp [wordsOf, laneWord]
  | 3, 0 => simp [wordsOf, laneWord]
  | 3, 1 => simp [wordsOf, laneWord]
  | 3, 2 => simp [wordsOf, laneWord]
  | 3, 3 => simp [wordsOf, laneWord]
  | _ + 4, _ => omega
  | _, _ + 4 => omega

theorem colQR_len (s : List Word) (hs : s.length = 16) : (colQR s).length = 16 := by
  rw [← colN_4]; exact colN_len s 4 hs

theorem diagQR_len (s : List Word) (hs : s.length = 16) : (diagQR s).length = 16 := by
  rw [← diagN_4]; exact diagN_len s 4 hs

/-- One column of `wordsOf`: lane `j` of each row. -/
theorem words_col (a b c d : BitVec 128) (j : Nat) (hj : j < 4) :
    (wordsOf a b c d)[j]! = vword a j ∧
    (wordsOf a b c d)[4 + j]! = vword b j ∧
    (wordsOf a b c d)[8 + j]! = vword c j ∧
    (wordsOf a b c d)[12 + j]! = vword d j := by
  match j with
  | 0 | 1 | 2 | 3 =>
    simp [wordsOf]
  | _ + 4 => omega

theorem words_qrVec (a b c d : BitVec 128) :
    wordsOf (qrVec a b c d).a (qrVec a b c d).b (qrVec a b c d).c (qrVec a b c d).d =
      colQR (wordsOf a b c d) := by
  apply list_ext_get!
  · rw [wordsOf_len, colQR_len (wordsOf a b c d) (wordsOf_len a b c d)]
  intro i hi
  have hi16 : i < 16 := by simpa [wordsOf_len] using hi
  have hj : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hk : i / 4 < 4 := by omega
  rw [← Nat.div_add_mod i 4]
  have hsrc := words_col a b c d (i % 4) hj
  have hq := qrVec_lane a b c d (i % 4) hj
  rw [words_at (qrVec a b c d).a (qrVec a b c d).b (qrVec a b c d).c (qrVec a b c d).d
      (i / 4) (i % 4) hk hj,
    col_lane (wordsOf a b c d) (wordsOf_len a b c d) (i / 4) (i % 4) hk hj,
    hsrc.1, hsrc.2.1, hsrc.2.2.1, hsrc.2.2.2]
  match hdiv : i / 4 with
  | 0 =>
    simp only [laneWord]
    exact hq.1
  | 1 =>
    simp only [laneWord]
    exact hq.2.1
  | 2 =>
    simp only [laneWord]
    exact hq.2.2.1
  | 3 =>
    simp only [laneWord]
    exact hq.2.2.2
  | n + 4 => omega

/-- Where the unshuffle puts diagonal `j`'s `b`/`c`/`d` output. -/
theorem unshufB (j : Nat) (hj : j < 4) : dB ((j + 3) % 4) = 4 + j := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

theorem unshufC (j : Nat) (hj : j < 4) : dC ((j + 2) % 4) = 8 + j := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

theorem unshufD (j : Nat) (hj : j < 4) : dD ((j + 1) % 4) = 12 + j := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

theorem diag_at (s : List Word) (hs : s.length = 16) (j : Nat) (hj : j < 4) :
    (diagQR s)[dA j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).1 ∧
    (diagQR s)[dB j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.1 ∧
    (diagQR s)[dC j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.2.1 ∧
    (diagQR s)[dD j]! = (qr s[dA j]! s[dB j]! s[dC j]! s[dD j]!).2.2.2 := by
  have h := diagN_spec s hs 4 j (by decide) hj
  have h := h.1 hj
  simpa only [diagN_4] using h

/-- After the column round, `ext #4/#8/#12` lines each diagonal up in one lane. -/
theorem diagInputs (a b c d : BitVec 128) (t : Nat) (ht : t < 4) :
    let r := qrVec a b c d
    let col := colQR (wordsOf a b c d)
    vword r.a t = col[dA t]! ∧
    vword (extSelf 4 r.b) t = col[dB t]! ∧
    vword (extSelf 8 r.c) t = col[dC t]! ∧
    vword (extSelf 12 r.d) t = col[dD t]! := by
  intro r col
  have hcol : wordsOf r.a r.b r.c r.d = col := words_qrVec a b c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hw := words_at r.a r.b r.c r.d 0 t (by decide) ht
    have hw' : (wordsOf r.a r.b r.c r.d)[t]! = vword r.a t := by
      simpa [laneWord, show 4 * 0 + t = t by omega] using hw
    rw [← hw', hcol]
    rfl
  · rw [vword_ext4 _ t ht]
    have ht1 : (t + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hw := words_at r.a r.b r.c r.d 1 ((t + 1) % 4) (by decide) ht1
    have hw' : (wordsOf r.a r.b r.c r.d)[dB t]! = vword r.b ((t + 1) % 4) := by
      simpa [laneWord, dB, show 4 * 1 + (t + 1) % 4 = 4 + (t + 1) % 4 by omega] using hw
    rw [← hw', hcol]
  · rw [vword_ext8 _ t ht]
    have ht2 : (t + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hw := words_at r.a r.b r.c r.d 2 ((t + 2) % 4) (by decide) ht2
    have hw' : (wordsOf r.a r.b r.c r.d)[dC t]! = vword r.c ((t + 2) % 4) := by
      simpa [laneWord, dC, show 4 * 2 + (t + 2) % 4 = 8 + (t + 2) % 4 by omega] using hw
    rw [← hw', hcol]
  · rw [vword_ext12 _ t ht]
    have ht3 : (t + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hw := words_at r.a r.b r.c r.d 3 ((t + 3) % 4) (by decide) ht3
    have hw' : (wordsOf r.a r.b r.c r.d)[dD t]! = vword r.d ((t + 3) % 4) := by
      simpa [laneWord, dD, show 4 * 3 + (t + 3) % 4 = 12 + (t + 3) % 4 by omega] using hw
    rw [← hw', hcol]

/-- Lane `j` of `doubleVec` is the diagonal quarter round, unshuffled. -/
theorem doubleVec_lane (a b c d : BitVec 128) (j : Nat) (hj : j < 4) :
    let col := colQR (wordsOf a b c d)
    vword (doubleVec a b c d).a j = (qr col[dA j]! col[dB j]! col[dC j]! col[dD j]!).1 ∧
    vword (doubleVec a b c d).b j =
      (qr col[dA ((j + 3) % 4)]! col[dB ((j + 3) % 4)]! col[dC ((j + 3) % 4)]!
        col[dD ((j + 3) % 4)]!).2.1 ∧
    vword (doubleVec a b c d).c j =
      (qr col[dA ((j + 2) % 4)]! col[dB ((j + 2) % 4)]! col[dC ((j + 2) % 4)]!
        col[dD ((j + 2) % 4)]!).2.2.1 ∧
    vword (doubleVec a b c d).d j =
      (qr col[dA ((j + 1) % 4)]! col[dB ((j + 1) % 4)]! col[dC ((j + 1) % 4)]!
        col[dD ((j + 1) % 4)]!).2.2.2 := by
  intro col
  let r1 := qrVec a b c d
  let sa := r1.a
  let sb := extSelf 4 r1.b
  let sc := extSelf 8 r1.c
  let sd := extSelf 12 r1.d
  have ha : (doubleVec a b c d).a = (qrVec sa sb sc sd).a := rfl
  have hb : (doubleVec a b c d).b = extSelf 12 (qrVec sa sb sc sd).b := rfl
  have hc : (doubleVec a b c d).c = extSelf 8 (qrVec sa sb sc sd).c := rfl
  have hd : (doubleVec a b c d).d = extSelf 4 (qrVec sa sb sc sd).d := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha]
    have hin := diagInputs a b c d j hj
    have h := (qrVec_lane sa sb sc sd j hj).1
    rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2] at h
    exact h
  · have ht : (j + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [hb, vword_ext12 _ j hj]
    have hin := diagInputs a b c d ((j + 3) % 4) ht
    have h := (qrVec_lane sa sb sc sd ((j + 3) % 4) ht).2.1
    rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2] at h
    exact h
  · have ht : (j + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [hc, vword_ext8 _ j hj]
    have hin := diagInputs a b c d ((j + 2) % 4) ht
    have h := (qrVec_lane sa sb sc sd ((j + 2) % 4) ht).2.2.1
    rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2] at h
    exact h
  · have ht : (j + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [hd, vword_ext4 _ j hj]
    have hin := diagInputs a b c d ((j + 1) % 4) ht
    have h := (qrVec_lane sa sb sc sd ((j + 1) % 4) ht).2.2.2
    rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2] at h
    exact h

theorem doubleVec_inner (a b c d : BitVec 128) :
    wordsOf (doubleVec a b c d).a (doubleVec a b c d).b
      (doubleVec a b c d).c (doubleVec a b c d).d =
      innerBlock (wordsOf a b c d) := by
  rw [innerBlock_split]
  apply list_ext_get!
  · rw [wordsOf_len, diagQR_len _ (colQR_len _ (wordsOf_len a b c d))]
  intro i hi
  have hi16 : i < 16 := by simpa [wordsOf_len] using hi
  have hj : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hk : i / 4 < 4 := by omega
  rw [← Nat.div_add_mod i 4]
  have hlane := doubleVec_lane a b c d (i % 4) hj
  have hcol : (colQR (wordsOf a b c d)).length = 16 :=
    colQR_len _ (wordsOf_len a b c d)
  match hdiv : i / 4 with
  | 0 =>
    rw [show 4 * 0 + i % 4 = i % 4 by omega]
    have hw := words_at (doubleVec a b c d).a (doubleVec a b c d).b
      (doubleVec a b c d).c (doubleVec a b c d).d 0 (i % 4) (by decide) hj
    simp only [laneWord] at hw
    rw [show 4 * 0 + i % 4 = i % 4 by omega] at hw
    rw [hw, hlane.1]
    have hd := (diag_at (colQR (wordsOf a b c d)) hcol (i % 4) hj).1
    simpa only [dA] using hd.symm
  | 1 =>
    have hw := words_at (doubleVec a b c d).a (doubleVec a b c d).b
      (doubleVec a b c d).c (doubleVec a b c d).d 1 (i % 4) (by decide) hj
    simp only [laneWord] at hw
    rw [hw, hlane.2.1]
    have ht : (i % 4 + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd := (diag_at (colQR (wordsOf a b c d)) hcol ((i % 4 + 3) % 4) ht).2.1
    have hu := unshufB (i % 4) hj
    have hidx : dB ((i % 4 + 3) % 4) = 4 * 1 + i % 4 := by rw [hu]
    simpa only [hidx] using hd.symm
  | 2 =>
    have hw := words_at (doubleVec a b c d).a (doubleVec a b c d).b
      (doubleVec a b c d).c (doubleVec a b c d).d 2 (i % 4) (by decide) hj
    simp only [laneWord] at hw
    rw [hw, hlane.2.2.1]
    have ht : (i % 4 + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd := (diag_at (colQR (wordsOf a b c d)) hcol ((i % 4 + 2) % 4) ht).2.2.1
    have hu := unshufC (i % 4) hj
    have hidx : dC ((i % 4 + 2) % 4) = 4 * 2 + i % 4 := by rw [hu]
    simpa only [hidx] using hd.symm
  | 3 =>
    have hw := words_at (doubleVec a b c d).a (doubleVec a b c d).b
      (doubleVec a b c d).c (doubleVec a b c d).d 3 (i % 4) (by decide) hj
    simp only [laneWord] at hw
    rw [hw, hlane.2.2.2]
    have ht : (i % 4 + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd := (diag_at (colQR (wordsOf a b c d)) hcol ((i % 4 + 1) % 4) ht).2.2.2
    have hu := unshufD (i % 4) hj
    have hidx : dD ((i % 4 + 1) % 4) = 4 * 3 + i % 4 := by rw [hu]
    simpa only [hidx] using hd.symm
  | n + 4 => omega

/-! ## Running `doubleRound1` -/

def putV (s : Rind.AArch64.State) (r : VReg) (x : BitVec 128) : Rind.AArch64.State :=
  { s with vg := s.vg.setV r x }

/-- Column quarter round, then the diagonal shuffle `ext #4/#8/#12`. -/
def colHead (s : Rind.AArch64.State) : Rind.AArch64.State :=
  let s := putV s .v0 (add4 (s.vg.v .v0) (s.vg.v .v5))
  let s := putV s .v15 (s.vg.v .v15 ^^^ s.vg.v .v0)
  let s := putV s .v15 (rev16 (s.vg.v .v15))
  let s := putV s .v10 (add4 (s.vg.v .v10) (s.vg.v .v15))
  let s := putV s .v5 (s.vg.v .v5 ^^^ s.vg.v .v10)
  let s := putV s .v20 (ushr4 20 (s.vg.v .v5))
  let s := putV s .v20 (sli4 12 (s.vg.v .v20) (s.vg.v .v5))
  let s := putV s .v0 (add4 (s.vg.v .v0) (s.vg.v .v20))
  let s := putV s .v15 (s.vg.v .v15 ^^^ s.vg.v .v0)
  let s := putV s .v15 (rot8 (s.vg.v .v15))
  let s := putV s .v10 (add4 (s.vg.v .v10) (s.vg.v .v15))
  let s := putV s .v20 (s.vg.v .v20 ^^^ s.vg.v .v10)
  let s := putV s .v5 (ushr4 25 (s.vg.v .v20))
  let s := putV s .v5 (sli4 7 (s.vg.v .v5) (s.vg.v .v20))
  let s := putV s .v5 (extSelf 4 (s.vg.v .v5))
  let s := putV s .v10 (extSelf 8 (s.vg.v .v10))
  let s := putV s .v15 (extSelf 12 (s.vg.v .v15))
  s

/-- Diagonal quarter round, then the unshuffle `ext #12/#8/#4`. -/
def diagTail (s : Rind.AArch64.State) : Rind.AArch64.State :=
  let s := putV s .v0 (add4 (s.vg.v .v0) (s.vg.v .v5))
  let s := putV s .v15 (s.vg.v .v15 ^^^ s.vg.v .v0)
  let s := putV s .v15 (rev16 (s.vg.v .v15))
  let s := putV s .v10 (add4 (s.vg.v .v10) (s.vg.v .v15))
  let s := putV s .v5 (s.vg.v .v5 ^^^ s.vg.v .v10)
  let s := putV s .v20 (ushr4 20 (s.vg.v .v5))
  let s := putV s .v20 (sli4 12 (s.vg.v .v20) (s.vg.v .v5))
  let s := putV s .v0 (add4 (s.vg.v .v0) (s.vg.v .v20))
  let s := putV s .v15 (s.vg.v .v15 ^^^ s.vg.v .v0)
  let s := putV s .v15 (rot8 (s.vg.v .v15))
  let s := putV s .v10 (add4 (s.vg.v .v10) (s.vg.v .v15))
  let s := putV s .v20 (s.vg.v .v20 ^^^ s.vg.v .v10)
  let s := putV s .v5 (ushr4 25 (s.vg.v .v20))
  let s := putV s .v5 (sli4 7 (s.vg.v .v5) (s.vg.v .v20))
  let s := putV s .v5 (extSelf 12 (s.vg.v .v5))
  let s := putV s .v10 (extSelf 8 (s.vg.v .v10))
  let s := putV s .v15 (extSelf 4 (s.vg.v .v15))
  s

/-- `doubleRound1`, as writes of `v0`, `v5`, `v10`, `v15`, and the scratch `v20`. -/
def doubleState (s : Rind.AArch64.State) : Rind.AArch64.State :=
  diagTail (colHead s)

def runOps (s : Rind.AArch64.State) : List VOp → Option Rind.AArch64.State
  | [] => some s
  | op :: ops =>
    match VOp.eval s.vg op with
    | none => none
    | some (d, x) => runOps (putV s d x) ops

theorem runOps_cons (s : Rind.AArch64.State) (op : VOp) (ops : List VOp)
    (d : VReg) (x : BitVec 128) (h : VOp.eval s.vg op = some (d, x)) :
    runOps s (op :: ops) = runOps (putV s d x) ops := by
  simp only [runOps, h]

theorem runOps_nil (s : Rind.AArch64.State) : runOps s [] = some s := rfl

theorem eval_add (g : VG.AArch64.State) (d n m : VReg) :
    VOp.eval g (.add .s4 d n m) = some (d, add4 (g.v n) (g.v m)) := rfl

theorem eval_eor (g : VG.AArch64.State) (d n m : VReg) :
    VOp.eval g (.logic .eor d n m) = some (d, g.v n ^^^ g.v m) := rfl

theorem eval_rev (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.rev .rev32h d n) = some (d, rev16 (g.v n)) := rfl

theorem eval_ushr20 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.shift .ushr .s4 d n 20) = some (d, ushr4 20 (g.v n)) := by
  unfold VOp.eval
  simp only [VArr.esize, VShiftOp.ok, VShiftOp.eval, ushr4, VArr.map2]
  rfl

theorem eval_ushr25 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.shift .ushr .s4 d n 25) = some (d, ushr4 25 (g.v n)) := by
  unfold VOp.eval
  simp only [VArr.esize, VShiftOp.ok, VShiftOp.eval, ushr4, VArr.map2]
  rfl

theorem eval_sli12 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.shift .sli .s4 d n 12) = some (d, sli4 12 (g.v d) (g.v n)) := by
  unfold VOp.eval
  simp only [VArr.esize, VShiftOp.ok, VShiftOp.eval, sli4, VArr.map2]
  rfl

theorem eval_sli7 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.shift .sli .s4 d n 7) = some (d, sli4 7 (g.v d) (g.v n)) := by
  unfold VOp.eval
  simp only [VArr.esize, VShiftOp.ok, VShiftOp.eval, sli4, VArr.map2]
  rfl

theorem eval_ext4 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.ext d n n 4) = some (d, extSelf 4 (g.v n)) := by
  unfold VOp.eval extSelf
  rfl

theorem eval_ext8 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.ext d n n 8) = some (d, extSelf 8 (g.v n)) := by
  unfold VOp.eval extSelf
  rfl

theorem eval_ext12 (g : VG.AArch64.State) (d n : VReg) :
    VOp.eval g (.ext d n n 12) = some (d, extSelf 12 (g.v n)) := by
  unfold VOp.eval extSelf
  rfl

theorem eval_tbl (g : VG.AArch64.State) (d n : VReg) (hv : g.v .v26 = rol8Idx) :
    VOp.eval g (.tbl d n .v26) = some (d, rot8 (g.v n)) := by
  unfold VOp.eval
  simp only [hv, rot8]

theorem setV_ne (s : VG.AArch64.State) {r d : VReg} (x : BitVec 128) (h : r ≠ d) :
    (s.setV d x).v r = s.v r := by
  simp only [VG.AArch64.State.setV, ite_eq_right h]

theorem exec_runOps (ops : List VOp) (s : Rind.AArch64.State) :
    VG.execBlock Rind.AArch64.isa
      (ops.map fun op => Rind.AArch64.Instr.vg (VG.AArch64.Instr.vop op)) s =
      (runOps s ops).map fun s' => (s', []) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, VG.execBlock, runOps]
    cases he : VOp.eval s.vg op with
    | none =>
      simp only [Rind.AArch64.exec, VG.AArch64.exec, he, Option.map]
    | some p =>
      obtain ⟨d, x⟩ := p
      simp only [Rind.AArch64.exec, VG.AArch64.exec, he, Option.map,
        Rind.AArch64.addrs, VG.AArch64.addrs, List.map_nil]
      rw [← show putV s d x = { vg := s.vg.setV d x, x29 := s.x29 } by rfl]
      rw [ih (putV s d x)]
      cases runOps (putV s d x) ops with
      | none => rfl
      | some _ => rfl

/-- A write of some register other than `d` leaves `d` alone. -/
theorem putV_keep (s : Rind.AArch64.State) (r d : VReg) (x : BitVec 128) (h : d ≠ r) :
    (putV s r x).vg.v d = s.vg.v d := by
  simp only [putV, VG.AArch64.State.setV, ite_eq_right h]

/-- `colHead` writes `v0`, `v5`, `v10`, `v15`, and `v20` only. -/
theorem colHead_keep (s : Rind.AArch64.State) (d : VReg)
    (h0 : d ≠ VReg.v0) (h5 : d ≠ VReg.v5) (h10 : d ≠ VReg.v10)
    (h15 : d ≠ VReg.v15) (h20 : d ≠ VReg.v20) :
    (colHead s).vg.v d = s.vg.v d := by
  simp only [colHead, putV, VG.AArch64.State.setV,
    ite_eq_right h0, ite_eq_right h5, ite_eq_right h10, ite_eq_right h15, ite_eq_right h20]

/-- `diagTail` writes `v0`, `v5`, `v10`, `v15`, and `v20` only. -/
theorem diagTail_keep (s : Rind.AArch64.State) (d : VReg)
    (h0 : d ≠ VReg.v0) (h5 : d ≠ VReg.v5) (h10 : d ≠ VReg.v10)
    (h15 : d ≠ VReg.v15) (h20 : d ≠ VReg.v20) :
    (diagTail s).vg.v d = s.vg.v d := by
  simp only [diagTail, putV, VG.AArch64.State.setV,
    ite_eq_right h0, ite_eq_right h5, ite_eq_right h10, ite_eq_right h15, ite_eq_right h20]

theorem colHead_frame (s : Rind.AArch64.State) :
    (colHead s).vg.gpr = s.vg.gpr ∧ (colHead s).vg.mem = s.vg.mem ∧
      (colHead s).vg.sp = s.vg.sp ∧ (colHead s).x29 = s.x29 := by
  simp only [colHead, putV, VG.AArch64.State.setV]
  exact ⟨trivial, trivial, trivial, trivial⟩

theorem diagTail_frame (s : Rind.AArch64.State) :
    (diagTail s).vg.gpr = s.vg.gpr ∧ (diagTail s).vg.mem = s.vg.mem ∧
      (diagTail s).vg.sp = s.vg.sp ∧ (diagTail s).x29 = s.x29 := by
  simp only [diagTail, putV, VG.AArch64.State.setV]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Peel `v26` back through the writes that precede `TBL`. -/
private theorem v26_here (s : Rind.AArch64.State) (hv : s.vg.v VReg.v26 = rol8Idx) :
    VOp.eval s.vg (.tbl .v15 .v15 .v26) = some (.v15, rot8 (s.vg.v .v15)) :=
  eval_tbl _ _ _ hv

theorem runOps_append_some (xs ys : List VOp) (s s' : Rind.AArch64.State)
    (h : runOps s xs = some s') : runOps s (xs ++ ys) = runOps s' ys := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append]
    rw [show s = s' from Option.some.inj (by simpa [runOps] using h)]
  | cons op ops ih =>
    rw [List.cons_append]
    simp only [runOps] at h ⊢
    cases he : VOp.eval s.vg op with
    | none =>
      simp only [he] at h
      cases h
    | some p =>
      obtain ⟨d, x⟩ := p
      simp only [he] at h ⊢
      exact ih (putV s d x) h

theorem runOps_colHead (s : Rind.AArch64.State) (hv : s.vg.v VReg.v26 = rol8Idx) :
    runOps s colOps = some (colHead s) := by
  simp only [colOps]
  unfold colHead
  rw [runOps_cons (h := eval_add _ .v0 .v0 .v5)]
  rw [runOps_cons (h := eval_eor _ .v15 .v15 .v0)]
  rw [runOps_cons (h := eval_rev _ .v15 .v15)]
  rw [runOps_cons (h := eval_add _ .v10 .v10 .v15)]
  rw [runOps_cons (h := eval_eor _ .v5 .v5 .v10)]
  rw [runOps_cons (h := eval_ushr20 _ .v20 .v5)]
  rw [runOps_cons (h := eval_sli12 _ .v20 .v5)]
  rw [runOps_cons (h := eval_add _ .v0 .v0 .v20)]
  rw [runOps_cons (h := eval_eor _ .v15 .v15 .v0)]
  rw [runOps_cons (h := v26_here _ (by
    repeat rw [putV_keep _ _ VReg.v26 _ (by decide)]
    exact hv))]
  rw [runOps_cons (h := eval_add _ .v10 .v10 .v15)]
  rw [runOps_cons (h := eval_eor _ .v20 .v20 .v10)]
  rw [runOps_cons (h := eval_ushr25 _ .v5 .v20)]
  rw [runOps_cons (h := eval_sli7 _ .v5 .v20)]
  rw [runOps_cons (h := eval_ext4 _ .v5 .v5)]
  rw [runOps_cons (h := eval_ext8 _ .v10 .v10)]
  rw [runOps_cons (h := eval_ext12 _ .v15 .v15)]
  rw [runOps_nil]

theorem runOps_diagTail (s : Rind.AArch64.State) (hv : s.vg.v VReg.v26 = rol8Idx) :
    runOps s diagOps = some (diagTail s) := by
  simp only [diagOps]
  unfold diagTail
  rw [runOps_cons (h := eval_add _ .v0 .v0 .v5)]
  rw [runOps_cons (h := eval_eor _ .v15 .v15 .v0)]
  rw [runOps_cons (h := eval_rev _ .v15 .v15)]
  rw [runOps_cons (h := eval_add _ .v10 .v10 .v15)]
  rw [runOps_cons (h := eval_eor _ .v5 .v5 .v10)]
  rw [runOps_cons (h := eval_ushr20 _ .v20 .v5)]
  rw [runOps_cons (h := eval_sli12 _ .v20 .v5)]
  rw [runOps_cons (h := eval_add _ .v0 .v0 .v20)]
  rw [runOps_cons (h := eval_eor _ .v15 .v15 .v0)]
  rw [runOps_cons (h := v26_here _ (by
    repeat rw [putV_keep _ _ VReg.v26 _ (by decide)]
    exact hv))]
  rw [runOps_cons (h := eval_add _ .v10 .v10 .v15)]
  rw [runOps_cons (h := eval_eor _ .v20 .v20 .v10)]
  rw [runOps_cons (h := eval_ushr25 _ .v5 .v20)]
  rw [runOps_cons (h := eval_sli7 _ .v5 .v20)]
  rw [runOps_cons (h := eval_ext12 _ .v5 .v5)]
  rw [runOps_cons (h := eval_ext8 _ .v10 .v10)]
  rw [runOps_cons (h := eval_ext4 _ .v15 .v15)]
  rw [runOps_nil]

theorem runOps_double (s : Rind.AArch64.State) (hv : s.vg.v VReg.v26 = rol8Idx) :
    runOps s doubleRound1Ops = some (doubleState s) := by
  rw [doubleRound1Ops, doubleState,
    runOps_append_some colOps diagOps s (colHead s) (runOps_colHead s hv)]
  exact runOps_diagTail (colHead s)
    (colHead_keep s VReg.v26 (by decide) (by decide) (by decide) (by decide) (by decide) |>.symm ▸ hv)

theorem colHead_rows (s : Rind.AArch64.State) :
    let q := qrVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)
    (colHead s).vg.v .v0 = q.a ∧
      (colHead s).vg.v .v5 = extSelf 4 q.b ∧
      (colHead s).vg.v .v10 = extSelf 8 q.c ∧
      (colHead s).vg.v .v15 = extSelf 12 q.d := by
  intro q
  simp only [colHead, putV, VG.AArch64.State.setV, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem diagTail_rows (s : Rind.AArch64.State) :
    let q := qrVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)
    (diagTail s).vg.v .v0 = q.a ∧
      (diagTail s).vg.v .v5 = extSelf 12 q.b ∧
      (diagTail s).vg.v .v10 = extSelf 8 q.c ∧
      (diagTail s).vg.v .v15 = extSelf 4 q.d := by
  intro q
  simp only [diagTail, putV, VG.AArch64.State.setV, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem doubleState_rows (s : Rind.AArch64.State) :
    (doubleState s).vg.v .v0 =
        (doubleVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)).a ∧
      (doubleState s).vg.v .v5 =
        (doubleVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)).b ∧
      (doubleState s).vg.v .v10 =
        (doubleVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)).c ∧
      (doubleState s).vg.v .v15 =
        (doubleVec (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)).d := by
  have hc := colHead_rows s
  dsimp at hc
  have hd := diagTail_rows (colHead s)
  dsimp at hd
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hd
  simpa only [doubleState, doubleVec] using hd

/-- `doubleRound1` on the model is RFC 8439's `inner_block` on the one block in
`v0`, `v5`, `v10`, and `v15`. `v26` must be the rotate-left-8 table. The block
writes those four registers and the scratch `v20`, and it reads no memory.
The frame is what a later hash step needs: read and write permission, and
every register but those five, stay put. -/
theorem doubleRound1_inner (s : Rind.AArch64.State) (hv : s.vg.v .v26 = rol8Idx) :
    ∃ s', VG.execBlock Rind.AArch64.isa doubleRound1 s = some (s', []) ∧
      wordsOf (s'.vg.v .v0) (s'.vg.v .v5) (s'.vg.v .v10) (s'.vg.v .v15) =
        innerBlock (wordsOf (s.vg.v .v0) (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v15)) ∧
      rind.aarch64.asm.Frame s s' [.v0, .v5, .v10, .v15, .v20] [] ∧
      (∀ r, r ≠ .v0 → r ≠ .v5 → r ≠ .v10 → r ≠ .v15 → r ≠ .v20 →
        s'.vg.v r = s.vg.v r) ∧
      s'.vg.gpr = s.vg.gpr ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.sp = s.vg.sp ∧
      s'.x29 = s.x29 := by
  refine ⟨doubleState s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := exec_runOps doubleRound1Ops s
    unfold doubleRound1 at h
    rw [runOps_double s hv, Option.map_some] at h
    exact h
  · have hr := doubleState_rows s
    rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    exact doubleVec_inner _ _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r _
      rw [doubleState, (diagTail_frame (colHead s)).1, (colHead_frame s).1]
    · intro r hr
      simp only [List.mem_cons, List.mem_singleton, not_or] at hr
      obtain ⟨h0, h5, h10, h15, h20⟩ := hr
      rw [doubleState, diagTail_keep (colHead s) r h0 h5 h10 h15 h20,
        colHead_keep s r h0 h5 h10 h15 h20]
    · rw [doubleState, (diagTail_frame (colHead s)).2.2.1, (colHead_frame s).2.2.1]
    · simp only [doubleState, diagTail, colHead, putV, VG.AArch64.State.setV,
        rind.aarch64.asm.others]
    · rw [doubleState, (diagTail_frame (colHead s)).2.2.2, (colHead_frame s).2.2.2]
  · intro r h0 h5 h10 h15 h20
    rw [doubleState, diagTail_keep _ _ h0 h5 h10 h15 h20, colHead_keep _ _ h0 h5 h10 h15 h20]
  · rw [doubleState, (diagTail_frame (colHead s)).1, (colHead_frame s).1]
  · rw [doubleState, (diagTail_frame (colHead s)).2.1, (colHead_frame s).2.1]
  · rw [doubleState, (diagTail_frame (colHead s)).2.2.1, (colHead_frame s).2.2.1]
  · rw [doubleState, (diagTail_frame (colHead s)).2.2.2, (colHead_frame s).2.2.2]

end rind.aarch64.chacha20poly1305asm
