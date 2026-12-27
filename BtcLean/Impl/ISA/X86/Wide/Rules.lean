import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.X86.Wide.Divide
import BtcLean.Impl.ISA.X86.Wide.Effects
import BtcLean.Impl.ISA.X86.Wide.StatusTests

/-!
  # Rewriting rules for the symbolic execution of x86-64 code

  The rules bring the state behind an instruction into a normal form. A
  register holds a word. A write of 32 bits is the widened value. A write of 8
  or 16 bits is the function `blend`, which disappears when the low bits are
  read back.

  Checked claims:
  * Reading a register of `n` bits returns the last write of `n` bits.
  * A load followed by an unsigned extension is the load.
  * The conditions after each group of instructions.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

variable {α β : Type} {n : Nat} {pc a : Word} {r : Nat → Word} {f : Flags} {m : Memory} {fs : Word}
  {i : Nat} {v w old : Word} {b c : Bool}

/-- An effect that the model gives. -/
theorem after_some {x : α} {k : α → Prop} : After (some x) k = k x :=
  propext <| .intro (fun ⟨_, h, ok⟩ => Option.some.inj h ▸ ok) fun ok => ⟨x, rfl, ok⟩

/-- An effect that the model does not give. -/
theorem after_none {k : α → Prop} : After none k = False :=
  propext <| .intro (fun ⟨_, h, _⟩ => nomatch h) False.elim

/-- An effect that depends on a flag. -/
theorem after_map {x : Option α} {g : α → β} {k : β → Prop} :
    After (x.map g) k = After x fun y => k (g y) := by
  cases x
  · rw [Option.map_none, after_none, after_none]
  · rw [Option.map_some, after_some, after_some]

/-- An effect under a condition. -/
theorem after_if {q : Prop} [Decidable q] {x : Option α} {k : α → Prop} :
    After (if q then x else none) k = (q ∧ After x k) := by
  split
  · simp only [*, true_and]
  · simp only [*, after_none, false_and]

/-- An effect that an exception prevents under a condition. -/
theorem after_unless {q : Prop} [Decidable q] {x : Option α} {k : α → Prop} :
    After (if q then none else x) k = (¬q ∧ After x k) := by
  split
  · simp only [*, not_true_eq_false, after_none, false_and]
  · simp only [*, not_false_eq_true, true_and]

/-- Rewriting looks at the effect first. -/
@[congr] theorem after_congr {x y : Option α} {k : α → Prop} (h : x = y) : After x k = After y k :=
  h ▸ rfl

/-- A conditional address is canonical if both of its values are. -/
theorem canonical_if {q : Prop} [Decidable q] {x y : Word} :
    Canonical (if q then x else y) = if q then Canonical x else Canonical y := by
  split <;> rfl

/-- A literal address is checked by comparison. -/
theorem canonical_literal {k : Nat} (h : k < 2 ^ 47) : Canonical (BitVec.ofNat 64 k) = True := by
  refine eq_true ?_
  rw [Canonical, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans (by decide))]
  exact h

/-- Read a register of 64 bits. -/
theorem read_64 : read ⟨pc, r, f, m, fs⟩ 64 (.reg i) = r i := by
  simp only [read, Nat.reduceEqDiff, false_and, ↓reduceIte, BitVec.setWidth_eq]

/-- Read the low half of a register. -/
theorem read_32 : read ⟨pc, r, f, m, fs⟩ 32 (.reg i) = (r i).setWidth 32 := by
  simp only [read, Nat.reduceEqDiff, false_and, ↓reduceIte]

/-- Read the low 16 bits of a register. -/
theorem read_16 : read ⟨pc, r, f, m, fs⟩ 16 (.reg i) = (r i).setWidth 16 := by
  simp only [read, Nat.reduceEqDiff, false_and, ↓reduceIte]

/-- Read a byte register. -/
theorem read_8 : read ⟨pc, r, f, m, fs⟩ 8 (.reg i) =
    if 16 ≤ i then (r (i - 16) >>> 8).setWidth 8 else (r i).setWidth 8 := by
  simp only [read, true_and]

/-- Write a register of 64 bits. -/
theorem putReg_64 : putReg r 64 i v = put r i v := by
  simp only [putReg, blend, Nat.reduceEqDiff, false_and, ↓reduceIte, Nat.reduceLeDiff,
    BitVec.setWidth_eq]

/-- Write the low half of a register. -/
theorem putReg_32 {x : BitVec 32} : putReg r 32 i x = put r i (x.setWidth 64) := by
  simp only [putReg, blend, Nat.reduceEqDiff, false_and, ↓reduceIte, le_refl]

/-- Write the low 16 bits of a register. -/
theorem putReg_16 {x : BitVec 16} : putReg r 16 i x = put r i (blend 16 (r i) x) := by
  simp only [putReg, Nat.reduceEqDiff, false_and, ↓reduceIte]

/-- Write a byte register. -/
theorem putReg_8 {x : BitVec 8} : putReg r 8 i x =
    if 16 ≤ i then put r (i - 16) (r (i - 16) &&& ~~~0xff00#64 ||| x.setWidth 64 <<< 8)
    else put r i (blend 8 (r i) x) := by
  simp only [putReg, true_and]

/-- Read back 8 bits. -/
theorem blend_read_8 {x : BitVec 8} : (blend 8 old x).setWidth 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [blend, Nat.reduceLeDiff, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  simp [h, show i < 64 by omega]

/-- Read back 16 bits. -/
theorem blend_read_16 {x : BitVec 16} : (blend 16 old x).setWidth 16 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [blend, Nat.reduceLeDiff, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  simp [h, show i < 64 by omega]

/-- A second write of 8 bits wins. -/
theorem blend_twice_8 {x y : BitVec 8} : blend 8 (blend 8 old y) x = blend 8 old x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [blend, Nat.reduceLeDiff, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h8 : i < 8
  · simp [h, h8]
  · simp [h, h8, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega)]

/-- A write of 8 bits to a cleared register. -/
theorem blend_zero_8 {x : BitVec 8} : blend 8 0#64 x = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [blend, Nat.reduceLeDiff, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h8 : i < 8
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x i (by omega)]

/-- A value of 8 bits in a wider register. -/
theorem narrow_8 {x : BitVec 8} : (x.setWidth 64).setWidth 8 = x := by simp

/-- A value of 16 bits in a wider register. -/
theorem narrow_16 {x : BitVec 16} : (x.setWidth 64).setWidth 16 = x := by simp

/-- A byte extended in two steps. -/
theorem widen_8 {x : BitVec 8} : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by simp

/-- Two bytes extended in two steps. -/
theorem widen_16 {x : BitVec 16} : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by simp

/-- A byte of an extended byte. -/
theorem narrow_8_32 {x : BitVec 8} : (x.setWidth 32).setWidth 8 = x := by simp

/-- The low half of an extended byte. -/
theorem widen_8_32 {x : BitVec 8} : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by simp

/-- A loaded word has no bits above its size. -/
theorem load_wide {k : Nat} (small : k ≤ 8) (h : 8 * k ≤ n) : 
    ((readLE m a k).setWidth n).setWidth 64 = readLE m a k := by
  apply BitVec.eq_of_toNat_eq
  have : (readLE m a k).toNat < 2 ^ n := by
    rw [Symbolic.readLE_toNat m a small]
    refine lt_of_lt_of_le (Symbolic.number_lt m a k) ?_
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt this,
    Nat.mod_eq_of_lt (readLE m a k).isLt]

/-- The compiler clears a vector register with an exclusive or. -/
theorem lanes_clear (a : Word × Word) : Lanes.apply a a Lanes.xor = (0#64, 0#64) :=
  Prod.ext BitVec.xor_self BitVec.xor_self

/-- A value has equal lanes with itself. This sets a register to all ones. -/
theorem lanes_equal (a : Word × Word) : Lanes.apply a a Lanes.equalD =
    (18446744073709551615#64, 18446744073709551615#64) := by
  simp only [Lanes.apply, perLane, ↓reduceIte]
  rfl

/-- An exclusive or of two vector registers. -/
theorem lanes_xor (a b c d : Word) :
    Lanes.apply (a, b) (c, d) Lanes.xor = (a ^^^ c, b ^^^ d) := rfl

/-- A bit scan of 64 bits. A source of zero leaves the destination. -/
theorem scan_64 {x : BitVec 64} {k : Nat} : scan ⟨pc, r, f, m, fs⟩ 64 i x k =
    some ⟨pc, put r i (if x = 0#64 then r i else BitVec.ofNat 64 k),
      .shift (if x = 0#64 then 0 else 1), m, fs⟩ := by
  by_cases h : x = 0#64
  · have same : put r i (r i) = r := by
      funext j
      rw [put]
      split_ifs with eq
      · rw [eq]
      · rfl
    rw [ite_eq_left h, ite_eq_left h, same]
    subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    refine Eq.trans (ite_eq_right h) ?_
    rw [finish, write, putReg_64]

/-- A bit scan of 32 bits needs a source that is not zero. -/
theorem scan_32 {x : BitVec 32} {k : Nat} : scan ⟨pc, r, f, m, fs⟩ 32 i x k =
    if ¬x = 0#32 then
      some ⟨pc, put r i ((BitVec.ofNat 32 k).setWidth 64), .shift 1, m, fs⟩
    else none := by
  by_cases h : x = 0#32
  · subst h
    rfl
  · rw [ite_eq_left h]
    refine Eq.trans (ite_eq_right h) ?_
    rw [finish, write, putReg_32]

/-- The number in a widened register. -/
theorem wide_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

private theorem load_field {k s w n : Nat} (small : k ≤ 8) (whole : s % 8 = 0)
    (fits : s + 8 * w ≤ 8 * k) (bits : n = 8 * w) :
    ((readLE m a k >>> s).setWidth n).setWidth 64 = readLE m (a + BitVec.ofNat 64 (s / 8)) w := by
  subst bits
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [Symbolic.readLE_bit m _ (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, Symbolic.readLE_bit m a small, decide_eq_true lt, Bool.true_and]
  by_cases inner : i < 8 * w
  · rw [decide_eq_true inner, decide_eq_true (by omega : s + i < 8 * k), Bool.true_and,
      Bool.true_and, Bool.true_and, Tokenizer.word, Tokenizer.word, BitVec.add_assoc,
      ← BitVec.ofNat_add, show (s + i) / 8 = s / 8 + i / 8 by omega,
      show (s + i) % 8 = i % 8 by omega]
  · rw [decide_eq_false inner, Bool.false_and, Bool.false_and]

/-- A byte of a loaded word is a load of that byte. -/
theorem load_part {k s : Nat} (small : k ≤ 8) (whole : s % 8 = 0) (fits : s + 8 ≤ 8 * k) :
    ((readLE m a k >>> s).setWidth 8).setWidth 64 = readLE m (a + BitVec.ofNat 64 (s / 8)) 1 :=
  load_field small whole fits rfl

/-- Two bytes of a loaded word. -/
theorem load_part_16 {k s : Nat} (small : k ≤ 8) (whole : s % 8 = 0) (fits : s + 16 ≤ 8 * k) :
    ((readLE m a k >>> s).setWidth 16).setWidth 64 = readLE m (a + BitVec.ofNat 64 (s / 8)) 2 :=
  load_field small whole fits rfl

/-- Four bytes of a loaded word. -/
theorem load_part_32 {k s : Nat} (small : k ≤ 8) (whole : s % 8 = 0) (fits : s + 32 ≤ 8 * k) :
    ((readLE m a k >>> s).setWidth 32).setWidth 64 = readLE m (a + BitVec.ofNat 64 (s / 8)) 4 :=
  load_field small whole fits rfl

private theorem load_start {k w n : Nat} (small : k ≤ 8) (fits : w ≤ k) (bits : n = 8 * w) :
    ((readLE m a k).setWidth n).setWidth 64 = readLE m a w := by
  simpa using load_field (m := m) (a := a) small (Nat.zero_mod 8) (by omega) bits

/-- The first byte of a loaded word is a load of that byte. -/
theorem load_first {k : Nat} (small : k ≤ 8) (some_ : 1 ≤ k) :
    ((readLE m a k).setWidth 8).setWidth 64 = readLE m a 1 := load_start small some_ rfl

/-- The first two bytes of a loaded word. -/
theorem load_first_16 {k : Nat} (small : k ≤ 8) (some_ : 2 ≤ k) :
    ((readLE m a k).setWidth 16).setWidth 64 = readLE m a 2 := load_start small some_ rfl

/-- The first four bytes of a loaded word. -/
theorem load_first_32 {k : Nat} (small : k ≤ 8) (some_ : 4 ≤ k) :
    ((readLE m a k).setWidth 32).setWidth 64 = readLE m a 4 := load_start small some_ rfl

/-- The conditions after an instruction that sets the carry and a zero flag. -/
theorem tested_tests : (Flags.tested c (some b)).test 2 = some c ∧
    (Flags.tested c (some b)).test 3 = some (!c) ∧
    (Flags.tested c (some b)).test 4 = some b ∧
    (Flags.tested c (some b)).test 5 = some (!b) ∧
    (Flags.tested c (some b)).test 6 = some (c || b) ∧
    (Flags.tested c (some b)).test 7 = some (!(c || b)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The conditions after an instruction that sets the carry and leaves the
zero flag open. -/
theorem carry_tests {z : Option Bool} : (Flags.tested c z).test 2 = some c ∧
    (Flags.tested c z).test 3 = some (!c) := ⟨rfl, rfl⟩

/-- The conditions after a product. -/
theorem bit_tests : (Flags.bit c).test 2 = some c ∧ (Flags.bit c).test 3 = some (!c) :=
  ⟨rfl, rfl⟩

/-- The conditions after INC and DEC. They keep the carry. -/
theorem counted_tests {x : BitVec n} (small : n ≤ 64) : (counted f x).test 2 = f.test 2 ∧
    (counted f x).test 3 = f.test 3 ∧ (counted f x).test 4 = some (decide (x = 0)) ∧
    (counted f x).test 5 = some (decide (x ≠ 0)) := by
  have zero : (x.setWidth 64 == 0#64) = decide (x = 0) := by
    rw [beq_eq_decide, decide_eq_decide, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
      BitVec.toNat_setWidth_of_le small]
    rfl
  have two : f.test 2 = f.below := rfl
  have three : f.test 3 = f.below.map (!·) := rfl
  rw [two, three]
  unfold counted
  cases f.below with
  | some c =>
    refine ⟨rfl, rfl, congrArg some (beq_eq_decide ..), ?_⟩
    exact congrArg some ((congrArg not (beq_eq_decide ..)).trans decide_not.symm)
  | none =>
    refine ⟨rfl, rfl, congrArg some zero, ?_⟩
    exact congrArg some ((congrArg not zero).trans decide_not.symm)

/-- The carry is a condition. -/
theorem below_test : f.below = f.test 2 := rfl

end BtcLean.Impl.ISA.X86.Wide
