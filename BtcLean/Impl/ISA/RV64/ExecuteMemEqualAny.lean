import BtcLean.Impl.ISA.RV64.ExecuteMemEqual

/-!
  # The RV64 runtime byte comparison at any length

  Script signatures and public keys are longer than the 31 bytes covered by
  the short comparison. The runtime then aligns both pointers and compares
  groups of 32, 16, 4 and 1 bytes. It uses vector instructions only if the
  processor flag is set, which the hypothesis excludes.

  Checked claims:
  * For every length below 2^31 the routine returns one exactly if all bytes
    agree, and zero otherwise. Equal pointers take the same return.
  * Word loads are aligned, stay within the two ranges and leave memory
    unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {a b : Word} {s t u : State}
  {k n rest : Nat}

/-- The bytes of the two ranges agree. -/
def SameBytes (m : Memory) (a b : Word) (n : Nat) : Prop :=
  ∀ j : Nat, j < n → m (a + word j) = m (b + word j)

/-- The routine is at its exit with a zero counter exactly if the ranges
agree. The caller's registers and memory are unchanged. -/
def EqualEnd (s : State) (a b : Word) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64MemEqualBase + 354 ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
    t.regs 27 = s.regs 27 ∧ t.mem = s.mem ∧ (t.regs 12 = 0 ↔ SameBytes s.mem a b n)

private theorem word_step (x : Word) (i j : Nat) : x + word i + word j = x + word (i + j) := by
  rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]

/-- Two ranges agree if and only if a prefix and the remainder do. -/
theorem sameBytes_split :
    SameBytes m a b (k + n) ↔
      SameBytes m a b k ∧ SameBytes m (a + word k) (b + word k) n := by
  constructor
  · intro all
    refine ⟨fun j hj => all j (by omega), fun j hj => ?_⟩
    rw [word_step, word_step]
    exact all _ (by omega)
  rintro ⟨first, last⟩ j hj
  by_cases lt : j < k
  · exact first j lt
  have eq := last (j - k) (by omega)
  rwa [word_step, word_step, Nat.add_sub_of_le (by omega)] at eq

private theorem read_bit (n i : Nat) : (readLE m a (n + 1)).getLsbD i =
    ((readLE m a n).getLsbD i ||
      (decide (i < 64) && !decide (i < 8 * n) && (m (a + word n)).getLsbD (i - 8 * n))) := by
  rw [readLE, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth]
  by_cases inside : i < 64
  · simp [inside, show i - 8 * n < 64 by omega]
  simp [inside]

private theorem read_high (n i : Nat) (high : 8 * n ≤ i) :
    (readLE m a n).getLsbD i = false := by
  induction n with
  | zero => simp [readLE]
  | succ n ih =>
    rw [read_bit, ih (by omega), BitVec.getLsbD_of_ge (m (a + word n)) _ (by omega)]
    simp

/-- Little-endian reads of one width agree exactly if their bytes do. -/
theorem read_sameBytes (width : n ≤ 8) :
    readLE m a n = readLE m b n ↔ SameBytes m a b n := by
  induction n with
  | zero => exact iff_of_true rfl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    specialize ih (by omega)
    constructor
    · intro same
      have bits (i : Nat) := congrArg (BitVec.getLsbD · i) same
      simp only [read_bit] at bits
      have front : readLE m a n = readLE m b n := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        by_cases low : i < 8 * n
        · simpa [low] using bits i
        rw [read_high n i (by omega), read_high n i (by omega)]
      intro j hj
      by_cases last : j = n
      · subst j
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have eq := bits (8 * n + i)
        rw [read_high n _ (by omega), read_high n _ (by omega)] at eq
        simpa [show 8 * n + i < 64 by omega] using eq
      exact ih.mp front j (by omega)
    intro all
    rw [readLE, readLE, ih.mpr (fun j hj => all j (by omega))]
    exact congrArg (fun x : BitVec 8 => _ ||| x.zeroExtend 64 <<< (8 * n)) (all n (by omega))

/-- After a checked prefix that agrees, comparing the remainder decides the
whole range. -/
theorem EqualEnd.skip (path : CheckedTrace p s u) (link : u.regs 1 = s.regs 1)
    (top : u.regs 2 = s.regs 2) (thread : u.regs 27 = s.regs 27) (mem : u.mem = s.mem)
    (same : SameBytes s.mem a b k)
    (more : CheckedArrives p u (EqualEnd u (a + word k) (b + word k) n)) :
    CheckedArrives p s (EqualEnd s a b (k + n)) := by
  obtain ⟨t, run, pc, l, sp, g, eq, zero⟩ := more
  refine ⟨t, path.trans run, pc, l.trans link, sp.trans top, g.trans thread, eq.trans mem, ?_⟩
  rw [zero, mem, sameBytes_split]
  exact (and_iff_right same).symm

/-- A mismatch exit has a nonzero counter. -/
theorem EqualEnd.differ (path : CheckedTrace p s t)
    (pc : t.pc = btcdRV64MemEqualBase + 354) (link : t.regs 1 = s.regs 1)
    (top : t.regs 2 = s.regs 2) (thread : t.regs 27 = s.regs 27) (mem : t.mem = s.mem)
    (count : t.regs 12 = word n) (pos : 0 < n) (small : n < 2 ^ 31) (fit : k ≤ rest)
    (bad : ¬SameBytes s.mem a b k) : CheckedArrives p s (EqualEnd s a b rest) := by
  refine ⟨t, path, pc, link, top, thread, mem, ?_⟩
  rw [count]
  refine ⟨fun zero => ?_, fun all => (bad fun j hj => all j (by omega)).elim⟩
  have value := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
  exact absurd value (Nat.ne_of_gt pos)

private theorem zeroOffset (x : Word) : x + word 0 = x := BitVec.add_zero x

private theorem prefix_span {x : Word} (live : Span p.readable x n) (fit : k ≤ n) :
    Span p.readable x k := by
  simpa [word] using live.field 0 k (by omega)

private theorem count_ne (pos : 0 < n) (small : n < 2 ^ 31) : word n ≠ 0 := by
  intro zero
  have value := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
  exact absurd value (Nat.ne_of_gt pos)

/-! ## Groups of four bytes and the tail -/

/-- With four-byte groups, the comparison of any remaining length ends with
the right counter. -/
theorem equalFours (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 2 ^ 31) (left : Span p.readable a n) (right : Span p.readable b n)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) (stride : r 23 = 4) :
    CheckedArrives p
      ⟨btcdRV64MemEqualBase + BitVec.ofNat 64 (if n < 4 then 328 else 270), r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + BitVec.ofNat 64 (if n < 4 then 328 else 270), r, m⟩
        a b n) := by
  induction n using Nat.strong_induction_on generalizing r a b with
  | h n ih =>
  by_cases short : n < 4
  · rw [ite_eq_left short]
    exact equalTail (s := ⟨btcdRV64MemEqualBase + 328, r, m⟩) mapped ex short left right rfl
      fst snd count
  rw [ite_eq_right short]
  obtain ⟨v, run, link, top, g, mem, x, y, c, w, choice⟩ :=
    equalFour mapped ex (prefix_span left (by omega)) (prefix_span right (by omega)) fst snd
  rcases choice with ⟨next, same⟩ | ⟨done, bad⟩
  swap
  · exact EqualEnd.differ run done link top g mem (c.trans count) (by omega) small (by omega) bad
  obtain ⟨n, rfl⟩ : ∃ q, n = 4 + q := ⟨n - 4, by omega⟩
  obtain ⟨pc, q, h⟩ := v
  dsimp only at next link top g mem x y c w
  subst next mem
  have step : CheckedArrives p ⟨btcdRV64MemEqualBase + 318, q, h⟩ (fun u =>
      u.pc = btcdRV64MemEqualBase + BitVec.ofNat 64 (if n < 4 then 328 else 270) ∧
      u.regs 1 = q 1 ∧ u.regs 2 = q 2 ∧ u.regs 27 = q 27 ∧ u.mem = h ∧
      u.regs 10 = a + word 4 ∧ u.regs 11 = b + word 4 ∧ u.regs 12 = word n ∧
      u.regs 23 = 4) := by
    rv_block mapped
    have left : word (4 + n) + (-4) = word n := by
      rw [word, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [c, count, w, stride, left, word_signed (by omega)]
    refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, congrArg (· + 4) x, congrArg (· + 4) y, rfl,
      w.trans stride⟩
    by_cases last : n < 4
    · rw [ite_eq_left last, ite_eq_right (by
        change ¬decide ((4 : Int) ≤ _) = true
        simp; omega)]
      rfl
    rw [ite_eq_right last, ite_eq_left (by
      change decide ((4 : Int) ≤ _) = true
      simp; omega)]
    rfl
  obtain ⟨⟨pc, q', h'⟩, more, site, l, t, g', same', x', y', c', w'⟩ := step
  dsimp only at site l t g' same' x' y' c' w'
  subst site same'
  exact EqualEnd.skip (run.trans more) (l.trans link) (t.trans top) (g'.trans g) rfl same
    (ih n (by omega) (by omega) (left.field 4 n (by omega)) (right.field 4 n (by omega))
      x' y' c' w')

/-- An empty remainder ends the comparison with a zero counter. -/
private theorem equalNone (count : r 12 = word 0) :
    EqualEnd ⟨btcdRV64MemEqualBase + 354, r, m⟩ a b 0 ⟨btcdRV64MemEqualBase + 354, r, m⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => absurd h (by omega), fun _ => count⟩

/-- Below sixteen bytes, or with pointers of different alignment, the
routine continues with four-byte groups. -/
theorem equalUnaligned (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 2 ^ 31) (left : Span p.readable a n) (right : Span p.readable b n)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 264, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 264, r, m⟩ a b n) := by
  have start : CheckedArrives p ⟨btcdRV64MemEqualBase + 264, r, m⟩ (fun u =>
      u.pc = btcdRV64MemEqualBase + BitVec.ofNat 64 (if n < 4 then 328 else 270) ∧
      u.regs 1 = r 1 ∧ u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.mem = m ∧
      u.regs 10 = a ∧ u.regs 11 = b ∧ u.regs 12 = word n ∧ u.regs 23 = 4) := by
    rv_block mapped
    rw [count, word_signed (by omega)]
    refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, fst, snd, count, rfl⟩
    by_cases last : n < 4
    · rw [ite_eq_left last, ite_eq_left (by
        change decide (_ < (4 : Int)) = true
        simp; omega)]
      rfl
    rw [ite_eq_right last, ite_eq_right (by
      change ¬decide (_ < (4 : Int)) = true
      simp; omega)]
    rfl
  obtain ⟨⟨pc, q, h⟩, run, site, l, t, g, same, x, y, c, w⟩ := start
  dsimp only at site l t g same x y c w
  subst site same
  obtain ⟨t', more, pc, l', sp, g', eq, zero⟩ := equalFours mapped ex small left right x y c w
  exact ⟨t', run.trans more, pc, l'.trans l, sp.trans t, g'.trans g, eq, zero⟩

/-! ## Aligned groups of sixteen and thirty-two bytes -/

private theorem aligned_field {x : Word} (even : x.toNat % 8 = 0) (live : Span p.readable x n)
    (off : Nat) (fit : off + 8 ≤ n) (step : off % 8 = 0) :
    DataAccess p.readable (x + BitVec.ofNat 64 off) 8 := by
  refine ⟨?_, live.field off 8 fit⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A group of two aligned words either reaches the increment or exits. -/
theorem equalSixteen (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (left : Span p.readable a 16) (right : Span p.readable b 16)
    (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0) (fst : r 10 = a) (snd : r 11 = b) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 226, r, m⟩ (fun t =>
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = r 12 ∧ t.regs 23 = r 23 ∧
      ((t.pc = btcdRV64MemEqualBase + 250 ∧ SameBytes m a b 16) ∨
       (t.pc = btcdRV64MemEqualBase + 354 ∧ ¬SameBytes m a b 16))) := by
  have parts : SameBytes m a b 16 ↔ readLE m a 8 = readLE m b 8 ∧
      readLE m (a + 8) 8 = readLE m (b + 8) 8 := by
    rw [read_sameBytes (by decide), read_sameBytes (by decide)]
    exact sameBytes_split (k := 8) (n := 8)
  have zero (x : Word) (even : x.toNat % 8 = 0) (live : Span p.readable x 16) :
      DataAccess p.readable x 8 := by
    simpa [word] using aligned_field even live 0 (by decide) (by decide)
  rv_block mapped
  rw [fst, snd]
  refine ⟨zero a evenA left, zero b evenB right,
    aligned_field evenA left 8 (by decide) (by decide),
    aligned_field evenB right 8 (by decide) (by decide), ?_⟩
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).1⟩⟩
  rename_i same
  rv_block mapped
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).2⟩⟩
  rename_i more
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
    .inl ⟨rfl, parts.mpr ⟨not_not.mp same, not_not.mp more⟩⟩⟩

private theorem count_drop (k n : Nat) : word (k + n) + -word k = word n := by
  rw [word, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_right_neg]
  exact BitVec.add_zero _

private theorem word_even {x : Word} (even : x.toNat % 8 = 0) (k : Nat) (step : k % 8 = 0) :
    (x + word k).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- Sixteen-byte groups of aligned ranges, with at least one full group. -/
theorem equalSixteens (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (enough : 16 ≤ n) (small : n < 2 ^ 31) (left : Span p.readable a n)
    (right : Span p.readable b n) (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) (stride : r 23 = 16) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 226, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 226, r, m⟩ a b n) := by
  induction n using Nat.strong_induction_on generalizing r a b with
  | h n ih =>
  obtain ⟨v, run, link, top, g, mem, x, y, c, w, choice⟩ :=
    equalSixteen mapped ex (prefix_span left enough) (prefix_span right enough) evenA evenB
      fst snd
  rcases choice with ⟨next, same⟩ | ⟨done, bad⟩
  swap
  · exact EqualEnd.differ run done link top g mem (c.trans count) (by omega) small enough bad
  obtain ⟨n, rfl⟩ : ∃ q, n = 16 + q := ⟨n - 16, by omega⟩
  obtain ⟨pc, q, h⟩ := v
  dsimp only at next link top g mem x y c w
  subst next mem
  have more : CheckedArrives p ⟨btcdRV64MemEqualBase + 250, q, h⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 250, q, h⟩ (a + word 16) (b + word 16) n) := by
    have dropped : word (16 + n) + (-16) = word n := count_drop 16 n
    rv_block mapped
    rw [c, count, w, stride, dropped, word_signed (by omega)]
    by_cases again : 16 ≤ n
    · rw [ite_eq_left (by
        change decide ((16 : Int) ≤ _) = true
        simp; omega)]
      exact ih n (by omega) again (by omega) (left.field 16 n (by omega))
        (right.field 16 n (by omega)) (word_even evenA 16 rfl) (word_even evenB 16 rfl)
        (congrArg (· + 16) x) (congrArg (· + 16) y) rfl (w.trans stride)
    rw [ite_eq_right (by
      change ¬decide ((16 : Int) ≤ _) = true
      simp; omega)]
    rv_block mapped
    by_cases last : n = 0
    · subst n
      rw [ite_eq_left (by decide)]
      exact ⟨_, .refl, equalNone rfl⟩
    rw [ite_eq_right (by simpa using count_ne (by omega) (by omega : n < 2 ^ 31))]
    exact equalUnaligned mapped ex (by omega) (left.field 16 n (by omega))
      (right.field 16 n (by omega)) (congrArg (· + 16) x) (congrArg (· + 16) y) rfl
  exact EqualEnd.skip run link top g rfl same more

/-- After the thirty-two byte groups, fewer than thirty-two bytes remain. -/
theorem equalRest (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size) (small : n < 2 ^ 31)
    (left : Span p.readable a n) (right : Span p.readable b n)
    (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 220, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 220, r, m⟩ a b n) := by
  rv_block mapped
  rw [count, word_signed (by omega)]
  by_cases short : n < 16
  · rw [ite_eq_left (by
      change decide (_ < (16 : Int)) = true
      simp; omega)]
    exact equalUnaligned mapped ex small left right fst snd count
  rw [ite_eq_right (by
    change ¬decide (_ < (16 : Int)) = true
    simp; omega)]
  exact equalSixteens mapped ex (by omega) small left right evenA evenB fst snd count rfl

/-- A group of four aligned words either reaches the increment or exits. -/
theorem equalThirtyTwo (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (left : Span p.readable a 32) (right : Span p.readable b 32)
    (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0) (fst : r 10 = a) (snd : r 11 = b) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 158, r, m⟩ (fun t =>
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = r 12 ∧ t.regs 9 = r 9 ∧
      ((t.pc = btcdRV64MemEqualBase + 202 ∧ SameBytes m a b 32) ∨
       (t.pc = btcdRV64MemEqualBase + 354 ∧ ¬SameBytes m a b 32))) := by
  have parts : SameBytes m a b 32 ↔ readLE m a 8 = readLE m b 8 ∧
      readLE m (a + 8) 8 = readLE m (b + 8) 8 ∧ readLE m (a + 16) 8 = readLE m (b + 16) 8 ∧
      readLE m (a + 24) 8 = readLE m (b + 24) 8 := by
    rw [sameBytes_split (k := 8) (n := 24), sameBytes_split (k := 8) (n := 16),
      sameBytes_split (k := 8) (n := 8), word_step, word_step, word_step, word_step]
    iterate 4 rw [read_sameBytes (by decide)]
    rfl
  have zero (x : Word) (even : x.toNat % 8 = 0) (live : Span p.readable x 32) :
      DataAccess p.readable x 8 := by
    simpa [word] using aligned_field even live 0 (by decide) (by decide)
  rv_block mapped
  rw [fst, snd]
  refine ⟨zero a evenA left, zero b evenB right,
    aligned_field evenA left 8 (by decide) (by decide),
    aligned_field evenB right 8 (by decide) (by decide), ?_⟩
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).1⟩⟩
  rename_i one
  rv_block mapped
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).2.1⟩⟩
  rename_i two
  rv_block mapped
  rw [fst, snd]
  refine ⟨aligned_field evenA left 16 (by decide) (by decide),
    aligned_field evenB right 16 (by decide) (by decide),
    aligned_field evenA left 24 (by decide) (by decide),
    aligned_field evenB right 24 (by decide) (by decide), ?_⟩
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).2.2.1⟩⟩
  rename_i three
  rv_block mapped
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (parts.mp all).2.2.2⟩⟩
  rename_i four
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl, .inl ⟨rfl, parts.mpr
    ⟨not_not.mp one, not_not.mp two, not_not.mp three, not_not.mp four⟩⟩⟩

/-- Thirty-two byte groups of aligned ranges, with at least one full group. -/
theorem equalThirtyTwos (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (enough : 32 ≤ n) (small : n < 2 ^ 31) (left : Span p.readable a n)
    (right : Span p.readable b n) (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) (stride : r 9 = 32) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 158, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 158, r, m⟩ a b n) := by
  induction n using Nat.strong_induction_on generalizing r a b with
  | h n ih =>
  obtain ⟨v, run, link, top, g, mem, x, y, c, w, choice⟩ :=
    equalThirtyTwo mapped ex (prefix_span left enough) (prefix_span right enough) evenA evenB
      fst snd
  rcases choice with ⟨next, same⟩ | ⟨done, bad⟩
  swap
  · exact EqualEnd.differ run done link top g mem (c.trans count) (by omega) small enough bad
  obtain ⟨n, rfl⟩ : ∃ q, n = 32 + q := ⟨n - 32, by omega⟩
  obtain ⟨pc, q, h⟩ := v
  dsimp only at next link top g mem x y c w
  subst next mem
  have more : CheckedArrives p ⟨btcdRV64MemEqualBase + 202, q, h⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 202, q, h⟩ (a + word 32) (b + word 32) n) := by
    have dropped : word (32 + n) + (-32) = word n := count_drop 32 n
    rv_block mapped
    rw [c, count, w, stride, dropped, word_signed (by omega)]
    by_cases again : 32 ≤ n
    · rw [ite_eq_left (by
        change decide ((32 : Int) ≤ _) = true
        simp; omega)]
      exact ih n (by omega) again (by omega) (left.field 32 n (by omega))
        (right.field 32 n (by omega)) (word_even evenA 32 rfl) (word_even evenB 32 rfl)
        (congrArg (· + 32) x) (congrArg (· + 32) y) rfl (w.trans stride)
    rw [ite_eq_right (by
      change ¬decide ((32 : Int) ≤ _) = true
      simp; omega)]
    rv_block mapped
    by_cases last : n = 0
    · subst n
      rw [ite_eq_left (by decide)]
      exact ⟨_, .refl, equalNone rfl⟩
    rw [ite_eq_right (by simpa using count_ne (by omega) (by omega : n < 2 ^ 31))]
    exact equalRest mapped ex (by omega) (left.field 32 n (by omega))
      (right.field 32 n (by omega)) (word_even evenA 32 rfl) (word_even evenB 32 rfl)
      (congrArg (· + 32) x) (congrArg (· + 32) y) rfl
  exact EqualEnd.skip run link top g rfl same more

/-- Two ranges with aligned starts are compared in words. -/
theorem equalAligned (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size) (small : n < 2 ^ 31)
    (left : Span p.readable a n) (right : Span p.readable b n)
    (evenA : a.toNat % 8 = 0) (evenB : b.toNat % 8 = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 150, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 150, r, m⟩ a b n) := by
  rv_block mapped
  rw [count, word_signed (by omega)]
  by_cases short : n < 32
  · rw [ite_eq_left (by
      change decide (_ < (32 : Int)) = true
      simp; omega)]
    exact equalRest mapped ex small left right evenA evenB fst snd count
  rw [ite_eq_right (by
    change ¬decide (_ < (32 : Int)) = true
    simp; omega)]
  exact equalThirtyTwos mapped ex (by omega) small left right evenA evenB fst snd count rfl

/-! ## Reaching an aligned address -/

private theorem byte_same (x y : Word) :
    readLE m x 1 = readLE m y 1 ↔ SameBytes m x y 1 := read_sameBytes (by decide)

private theorem byte_access {x : Word} (live : Span p.readable x 1) :
    DataAccess p.readable x 1 := ⟨Nat.mod_one _, live⟩

/-- One byte of the alignment prefix is compared. -/
private theorem headByte (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size) (near : k < 8)
    (left : Span p.readable a 1) (right : Span p.readable b 1)
    (fst : r 10 = a) (snd : r 11 = b) (head : r 9 = word (k + 1)) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 128, r, m⟩ (fun t =>
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.regs 12 = r 12 ∧
      ((t.pc = btcdRV64MemEqualBase + BitVec.ofNat 64 (if k = 0 then 150 else 128) ∧
          SameBytes m a b 1 ∧ t.regs 10 = a + word 1 ∧ t.regs 11 = b + word 1 ∧
          t.regs 9 = word k) ∨
       (t.pc = btcdRV64MemEqualBase + 354 ∧ ¬SameBytes m a b 1))) := by
  have less : r 9 + -1 = word k := by
    rw [head, Nat.add_comm]
    exact count_drop 1 k
  rv_block mapped
  rw [fst, snd]
  refine ⟨byte_access left, byte_access right, ?_⟩
  simp only [bne_iff_ne, ne_eq]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl,
      .inr ⟨rfl, fun all => bad ((byte_same a b).mpr all)⟩⟩
  rename_i same
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl,
    .inl ⟨?_, (byte_same a b).mp (not_not.mp same), congrArg (· + 1) fst,
      congrArg (· + 1) snd, less⟩⟩
  rw [less]
  interval_cases k <;> rfl

/-- With `k + 1` bytes before the next aligned address, the routine compares
them one at a time and continues in words. The counter already excludes
them. -/
theorem equalHead (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (near : k < 8) (pos : 0 < n) (small : n < 2 ^ 31)
    (left : Span p.readable a (1 + (k + n))) (right : Span p.readable b (1 + (k + n)))
    (evenA : (a + word (1 + k)).toNat % 8 = 0) (evenB : (b + word (1 + k)).toNat % 8 = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) (head : r 9 = word (k + 1)) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 128, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 128, r, m⟩ a b (1 + (k + n))) := by
  induction k generalizing r a b with
  | zero =>
    obtain ⟨⟨pc, q, h⟩, run, link, top, g, mem, c, choice⟩ := headByte mapped ex near
      (prefix_span left (by omega)) (prefix_span right (by omega)) fst snd head
    dsimp only at link top g mem c choice
    rcases choice with ⟨next, same, x, y, w⟩ | ⟨done, bad⟩
    · subst next mem
      refine EqualEnd.skip run link top g rfl same ?_
      rw [Nat.zero_add]
      exact equalAligned mapped ex small (left.field 1 n (by omega)) (right.field 1 n (by omega))
        evenA evenB x y (c.trans count)
    · exact EqualEnd.differ run done link top g mem (c.trans count) pos small (by omega) bad
  | succ k ih =>
    obtain ⟨⟨pc, q, h⟩, run, link, top, g, mem, c, choice⟩ := headByte mapped ex near
      (prefix_span left (by omega)) (prefix_span right (by omega)) fst snd head
    dsimp only at link top g mem c choice
    rcases choice with ⟨next, same, x, y, w⟩ | ⟨done, bad⟩
    · subst next mem
      refine EqualEnd.skip run link top g rfl same ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_comm k 1, Nat.add_assoc]
      refine ih (by omega) (left.field 1 _ (by omega)) (right.field 1 _ (by omega)) ?_ ?_ x y
        (c.trans count) w
      · rwa [word_step, Nat.add_comm 1 k]
      · rwa [word_step, Nat.add_comm 1 k]
    · exact EqualEnd.differ run done link top g mem (c.trans count) pos small (by omega) bad

private theorem low_bits (x : Word) : x &&& 7 = word (x.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [word, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem word_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (eq : word i = word j) : i = j := by
  have value := congrArg BitVec.toNat eq
  rwa [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj] at value

/-- From the scalar path, the routine compares any two ranges of at least 32
bytes. -/
theorem equalScalar (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (enough : 32 ≤ n) (small : n < 2 ^ 31) (left : Span p.readable a n)
    (right : Span p.readable b n) (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 104, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase + 104, r, m⟩ a b n) := by
  rv_block mapped
  rw [fst, snd]
  by_cases apart : a &&& 7 = b &&& 7
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr apart)]
    exact equalUnaligned mapped ex small left right fst snd count
  rw [ite_eq_right (by simpa using apart)]
  rw [low_bits, low_bits] at apart
  have same : a.toNat % 8 = b.toNat % 8 := word_inj (by omega) (by omega) apart
  rv_block mapped
  rw [low_bits]
  by_cases even : a.toNat % 8 = 0
  · rw [even, ite_eq_left (by decide)]
    exact equalAligned mapped ex small left right even (same ▸ even) fst snd count
  rw [ite_eq_right (by
    simpa using fun zero => even (word_inj (by omega) (by decide) zero))]
  obtain ⟨k, gap⟩ : ∃ k, a.toNat % 8 + (k + 1) = 8 := ⟨7 - a.toNat % 8, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ q, n = 1 + (k + q) := ⟨n - (k + 1), by omega⟩
  have head : -word (a.toNat % 8) + 8 = word (k + 1) := by
    rw [show (8 : Word) = word (a.toNat % 8 + (k + 1)) by rw [gap]; rfl, BitVec.add_comm]
    exact count_drop _ _
  have next (x : Word) (eq : x.toNat % 8 = a.toNat % 8) :
      (x + word (1 + k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rv_block mapped 128
  refine equalHead mapped ex (by omega) (by omega) (by omega) left right (next a rfl)
    (next b same.symm) fst snd ?_ head
  change r 12 - (-word (a.toNat % 8) + 8) = _
  rw [count, head, show 1 + (k + n) = k + 1 + n by omega, BitVec.sub_eq_add_neg]
  exact count_drop _ _

/-! ## The whole routine -/

/-- The byte that says whether the processor has vector instructions. -/
def vectorFlag : Word := btcdRV64MemEqualBase + (18 + (0xa8a000 + -0x261))

/-- From its entry, the routine reaches its exit with a zero counter exactly
if the two ranges agree. -/
theorem equalAny (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 2 ^ 31) (left : Span p.readable a n) (right : Span p.readable b n)
    (flag : p.readable vectorFlag) (scalar : m vectorFlag = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MemEqualBase, r, m⟩
      (EqualEnd ⟨btcdRV64MemEqualBase, r, m⟩ a b n) := by
  rv_block mapped
  rw [fst, snd]
  by_cases distinct : a = b
  · rw [ite_eq_right (by simpa using distinct)]
    rv_block mapped 354
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => by rw [distinct], fun _ => rfl⟩
  rw [ite_eq_left (bne_iff_ne.mpr distinct)]
  rv_block mapped
  rw [count]
  by_cases empty : n = 0
  · subst n
    rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, equalNone count⟩
  rw [ite_eq_right (by simpa using count_ne (by omega) small)]
  rv_block mapped
  rw [count, word_signed (by omega)]
  by_cases short : n < 32
  · rw [ite_eq_left (by
      change decide (_ < (32 : Int)) = true
      simp; omega)]
    exact equalUnaligned mapped ex small left right fst snd count
  rw [ite_eq_right (by
    change ¬decide (_ < (32 : Int)) = true
    simp; omega)]
  rv_block mapped
  change DataAccess p.readable vectorFlag 1 ∧ _
  refine ⟨byte_access ⟨by decide, fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by omega
    rwa [show vectorFlag + BitVec.ofNat 64 0 = vectorFlag from zeroOffset _]
  change CheckedArrives p ⟨if (BitVec.signExtend 64 (m vectorFlag) == 0) = true then _ else _,
    _, m⟩ _
  rw [scalar, ite_eq_left (by decide)]
  exact equalScalar mapped ex (by omega) small left right fst snd count

/-- For every length below 2^31, the runtime comparison returns one exactly
if all bytes agree, and zero otherwise. -/
theorem memEqualAny (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 2 ^ 31) (left : Span p.readable a n) (right : Span p.readable b n)
    (flag : p.readable vectorFlag) (scalar : m vectorFlag = 0)
    (fst : r 10 = a) (snd : r 11 = b) (count : r 12 = word n) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧ (t.regs 10 = 1 ↔ SameBytes m a b n)) := by
  obtain ⟨⟨pc, q, h⟩, run, done, link, top, g, mem, zero⟩ :=
    equalAny mapped ex small left right flag scalar fst snd count
  dsimp only at done link top g mem zero
  subst done mem
  have last : RunToRet (some p) ⟨btcdRV64MemEqualBase + 354, q, h⟩ (fun t =>
      t.pc = q 1 ∧ t.regs 2 = q 2 ∧ t.regs 27 = q 27 ∧ t.mem = h ∧
      t.regs 10 = if q 12 = 0 then 1 else 0) := by
    have access : Need (some p)
        (fun p => TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size) :=
      Need.some.mpr ex
    rv_block mapped
    refine ⟨by rw [link]; exact even, trivial, trivial, trivial, ?_⟩
    have low : (q 12).toNat < (1 : Word).toNat ↔ q 12 = 0 := by
      rw [show (1 : Word).toNat = 1 from rfl, Nat.lt_one_iff]
      exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    simp only [low]
  obtain ⟨before, t, more, decoded, step, back, sp, thread, same, result⟩ := last
  refine ⟨before, t, run.trans more, decoded, step, back.trans link, sp.trans top,
    thread.trans g, same, ?_, ?_⟩
  · rw [result]
    split <;> simp
  rw [result, ← zero]
  split
  · rename_i yes
    exact iff_of_true rfl yes
  · rename_i no
    exact iff_of_false (by decide) no

end BtcLean.Impl.ISA.RV64.Execute
