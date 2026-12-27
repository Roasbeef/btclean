import Mathlib.Tactic.IntervalCases

/-!
  # Bitwise functions of rotated 32-bit words

  Hash functions mix words with shifts, rotations and bitwise operations. A
  compiler has many ways to write the same mix. A diagram gives each of them
  one normal form. A node tests, at every bit position at once, one input word
  rotated to the right. A leaf holds the result bits. The tests along a path
  increase, so equal functions have equal diagrams.

  All operations compute on numerals, so the kernel can run them.

  Checked claims:
  * The operations on diagrams compute the operations on words.
  * A diagram only depends on the words that it mentions.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- A bitwise function of rotated words. The test `32 * k + r` reads the word
`k` rotated to the right by `r`. -/
inductive Bits where
  /-- The same bits for every input. -/
  | leaf (mask : Nat)
  /-- Take the bits of `lo` where the tested word has a zero, and the bits of
  `hi` where it has a one. -/
  | node (test : Nat) (lo hi : Bits)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Choose bits of `hi` where `x` has a one and bits of `lo` elsewhere. -/
def choose (x lo hi : BitVec 32) : BitVec 32 := x &&& hi ||| ~~~x &&& lo

/-- The choice between equal words is that word. -/
theorem choose_same (x a : BitVec 32) : choose x a a = a := by
  ext i hi
  simp [choose]
  cases x[i] <;> simp

/-- An operation on numerals that computes a bitwise operation on words. -/
structure Bitwise (f : Nat → Nat → Nat) (g : BitVec 32 → BitVec 32 → BitVec 32) : Prop where
  /-- The low 32 bits of the result are the operation on the low 32 bits. -/
  hom : ∀ a b, BitVec.ofNat 32 (f a b) = g (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
  /-- Each bit of the result depends only on the bits at the same position. -/
  choose : ∀ x a b c d, g (choose x a b) (choose x c d) = choose x (g a c) (g b d)

/-- Conjunction is bitwise. -/
theorem Bitwise.and : Bitwise Nat.land (· &&& ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

/-- Disjunction is bitwise. -/
theorem Bitwise.or : Bitwise Nat.lor (· ||| ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

/-- Exclusive disjunction is bitwise. -/
theorem Bitwise.xor : Bitwise Nat.xor (· ^^^ ·) := by
  refine ⟨fun a b => ?_, fun x a b c d => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · ext i hi
    simp [Reflect.choose]
    cases x[i] <;> simp

namespace Bits

/-- The value of a diagram for given input words. -/
def den (ρ : Nat → BitVec 32) : Bits → BitVec 32
  | leaf a => BitVec.ofNat 32 a
  | node v l h => choose ((ρ (v / 32)).rotateRight (v % 32)) (l.den ρ) (h.den ρ)

/-- Compare two diagrams. -/
def beq : Bits → Bits → Bool
  | leaf a, leaf b => a.beq b
  | node v l h, node v' l' h' => match v.beq v' with
    | true => match beq l l' with
      | true => beq h h'
      | false => false
    | false => false
  | _, _ => false

/-- Diagrams that compare equal are equal. -/
theorem eq_of_beq : ∀ {a b : Bits}, beq a b = true → a = b
  | leaf a, leaf b, h => congrArg leaf (Nat.eq_of_beq_eq_true h)
  | leaf _, node .., h | node .., leaf _, h => by simp [beq] at h
  | node v l h, node v' l' h', eq => by
    unfold beq at eq
    split at eq
    · rename_i hv
      split at eq
      · rename_i hl
        rw [Nat.eq_of_beq_eq_true hv, eq_of_beq hl, eq_of_beq eq]
      · contradiction
    · contradiction

/-- A node, unless both branches agree. -/
def mk (v : Nat) (l h : Bits) : Bits := match beq l h with
  | true => l
  | false => node v l h

variable {ρ σ : Nat → BitVec 32} {f : Nat → Nat → Nat} {g : BitVec 32 → BitVec 32 → BitVec 32}

/-- Dropping a needless test keeps the value. -/
theorem den_mk (v : Nat) (l h : Bits) : (mk v l h).den ρ = (node v l h).den ρ := by
  unfold mk
  split
  · rename_i same
    rw [den, ← eq_of_beq same, choose_same]
  · rfl

/-- Apply a function to every leaf. -/
def map (f : Nat → Nat) : Bits → Bits
  | leaf a => leaf (f a)
  | node v l h => mk v (map f l) (map f h)

/-- Combining every leaf with a constant combines the value with it. -/
theorem den_map (op : Bitwise f g) (a : Nat) (b : Bits) :
    (b.map (f a)).den ρ = g (BitVec.ofNat 32 a) (b.den ρ) := by
  induction b with
  | leaf b => exact op.hom a b
  | node v l h left right =>
    rw [map, den_mk, den, den, left, right]
    conv_rhs => rw [← choose_same ((ρ (v / 32)).rotateRight (v % 32)) (BitVec.ofNat 32 a)]
    rw [op.choose]

/-- Combine a node with test `v` with another diagram. The functions combine
its two branches. -/
def join (v : Nat) (lo hi : Bits → Bits) : Bits → Bits
  | leaf b => mk v (lo (leaf b)) (hi (leaf b))
  | node v' l h => match Nat.blt v v' with
    | true => mk v (lo (node v' l h)) (hi (node v' l h))
    | false => match v.beq v' with
      | true => mk v (lo l) (hi h)
      | false => mk v' (join v lo hi l) (join v lo hi h)

/-- Combine two diagrams with a bitwise operation. -/
def apply (f : Nat → Nat → Nat) : Bits → Bits → Bits
  | leaf a => map (f a)
  | node v l h => join v (apply f l) (apply f h)

private theorem den_join (op : Bitwise f g) {lo hi : Bits → Bits} {x y : BitVec 32} (v : Nat)
    (left : ∀ b, (lo b).den ρ = g x (b.den ρ)) (right : ∀ b, (hi b).den ρ = g y (b.den ρ))
    (b : Bits) : (join v lo hi b).den ρ =
      g (choose ((ρ (v / 32)).rotateRight (v % 32)) x y) (b.den ρ) := by
  have split (b : Bits) : (mk v (lo b) (hi b)).den ρ =
      g (choose ((ρ (v / 32)).rotateRight (v % 32)) x y) (b.den ρ) := by
    rw [den_mk, den, left, right, ← op.choose, choose_same]
  induction b with
  | leaf b => exact split _
  | node v' l h one two =>
    unfold join
    split
    · exact split _
    · split
      · rename_i eq
        rw [den_mk, den, left, right, ← op.choose, ← Nat.eq_of_beq_eq_true eq, den]
      · rw [den_mk, den, one, two, den]
        conv_rhs => rw [← choose_same ((ρ (v' / 32)).rotateRight (v' % 32))
          (choose ((ρ (v / 32)).rotateRight (v % 32)) x y)]
        rw [op.choose]

/-- Combining two diagrams combines their values. -/
theorem den_apply (op : Bitwise f g) (a b : Bits) :
    (apply f a b).den ρ = g (a.den ρ) (b.den ρ) := by
  induction a generalizing b with
  | leaf a => exact den_map op a b
  | node v l h left right => exact den_join op v left right b

/-- The 32 one bits. -/
def ones : Nat := 0xffffffff

private theorem ones_word : BitVec.ofNat 32 ones = BitVec.allOnes 32 := by decide

/-- The word `v / 32` rotated to the right by `v % 32`. -/
def var (v : Nat) : Bits := node v (leaf 0) (leaf ones)

/-- A single test has the value of the tested word. -/
theorem den_var (v : Nat) : (var v).den ρ = (ρ (v / 32)).rotateRight (v % 32) := by
  rw [var, den, den, den, choose, ones_word, BitVec.and_allOnes]
  simp

/-- Choose between two diagrams by a test, in any order. -/
def test (v : Nat) (l h : Bits) : Bits :=
  apply Nat.lor (apply Nat.land (var v) h) (apply Nat.land (node v (leaf ones) (leaf 0)) l)

/-- The choice by a test has the value of the node. -/
theorem den_test (v : Nat) (l h : Bits) : (test v l h).den ρ = (node v l h).den ρ := by
  rw [test, den_apply .or, den_apply .and, den_apply .and, den_var, den, den, den, den, choose,
    choose, ones_word, BitVec.and_allOnes]
  simp

/-- Rotate a numeral of 32 bits to the right. -/
def turn (a n : Nat) : Nat := (a % 0x100000000) >>> n ||| a <<< (32 - n)

/-- The smallest test of a diagram. A leaf has none. -/
def root : Bits → Nat
  | leaf _ => 0x100000000000000
  | node v _ _ => v

/-- Rotate the value of a diagram to the right. -/
def rotate (n : Nat) : Bits → Bits
  | leaf a => leaf (turn a n % 0x100000000)
  | node v l h =>
    let v' := v / 32 * 32 + (v + n) % 32
    let l' := rotate n l
    let h' := rotate n h
    match Nat.blt v' (root l') && Nat.blt v' (root h') with
    | true => mk v' l' h'
    | false => test v' l' h'

private theorem turn_word (a n : Nat) (lt : n < 32) :
    BitVec.ofNat 32 (turn a n) = (BitVec.ofNat 32 a).rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt lt, BitVec.getLsbD_ofNat, turn, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, show 0x100000000 = 2 ^ 32 by decide,
    Nat.testBit_mod_two_pow, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  by_cases low : i < 32 - n
  · simp [low, hi, show n + i < 32 by omega, show ¬32 - n ≤ i by omega]
  · simp [low, hi, show ¬n + i < 32 by omega, show 32 - n ≤ i by omega,
      show i - (32 - n) < 32 by omega]

private theorem rotate_choose (x a b : BitVec 32) (n : Nat) : (choose x a b).rotateRight n =
    choose (x.rotateRight n) (a.rotateRight n) (b.rotateRight n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_rotateRight]
  have := Nat.mod_lt n (show 32 > 0 by decide)
  split
  · simp [hi, show n % 32 + i < 32 by omega]
  · simp [hi, show i - (32 - n % 32) < 32 by omega]

private theorem rotate_twice (x : BitVec 32) (a b : Nat) (la : a < 32) (lb : b < 32) :
    (x.rotateRight a).rotateRight b = x.rotateRight ((a + b) % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb,
    Nat.mod_eq_of_lt (Nat.mod_lt (a + b) (show 32 > 0 by decide))]
  by_cases h : a + b < 32
  · rw [Nat.mod_eq_of_lt h]
    by_cases h1 : i < 32 - b
    · by_cases h2 : b + i < 32 - a
      · simp [h1, h2, show i < 32 - (a + b) by omega, show a + (b + i) = a + b + i by omega]
      · simp [h1, h2, show ¬i < 32 - (a + b) by omega, show b + i < 32 by omega, hi,
          show b + i - (32 - a) = i - (32 - (a + b)) by omega]
    · simp [h1, show i - (32 - b) < 32 - a by omega, show ¬i < 32 - (a + b) by omega, hi,
        show a + (i - (32 - b)) = i - (32 - (a + b)) by omega]
  · rw [show (a + b) % 32 = a + b - 32 by omega]
    by_cases h1 : i < 32 - b
    · simp [h1, show ¬b + i < 32 - a by omega, show i < 32 - (a + b - 32) by omega,
        show b + i < 32 by omega, show b + i - (32 - a) = a + b - 32 + i by omega]
    · by_cases h2 : i - (32 - b) < 32 - a
      · simp [h1, h2, hi, show i < 32 - (a + b - 32) by omega,
          show a + (i - (32 - b)) = a + b - 32 + i by omega]
      · simp [h1, h2, hi, show ¬i < 32 - (a + b - 32) by omega, show i - (32 - b) < 32 by omega,
          show i - (32 - b) - (32 - a) = i - (32 - (a + b - 32)) by omega]

/-- Rotating a diagram rotates its value. -/
theorem den_rotate {n : Nat} (lt : n < 32) (b : Bits) :
    (b.rotate n).den ρ = (b.den ρ).rotateRight n := by
  induction b with
  | leaf a =>
    rw [rotate, den, den, ← turn_word a n lt]
    apply BitVec.eq_of_toNat_eq
    simp
  | node v l h left right =>
    have same : (node (v / 32 * 32 + (v + n) % 32) (rotate n l) (rotate n h)).den ρ =
        ((node v l h).den ρ).rotateRight n := by
      rw [den, den, rotate_choose, left, right,
        rotate_twice _ _ _ (Nat.mod_lt _ (by decide)) lt,
        show (v / 32 * 32 + (v + n) % 32) / 32 = v / 32 by omega,
        show (v / 32 * 32 + (v + n) % 32) % 32 = (v % 32 + n) % 32 by omega]
    unfold rotate
    dsimp only
    split
    · rw [den_mk, same]
    · rw [den_test, same]

/-- A number that differs for different diagrams in practice. It only speeds up
the search in a table. -/
def key : Bits → Nat
  | leaf a => a + 1
  | node v l h => ((key l * 0x10000000000 + key h) * 0x1000000 + v) % 0x1ffffffffffff6bb

/-- Some path has more than `n` tests. -/
def deep : Nat → Bits → Bool
  | _, leaf _ => false
  | 0, node .. => true
  | n + 1, node _ l h => match deep n l with
    | true => true
    | false => deep n h

/-- The number of a word that the diagram returns unchanged. -/
def word : Bits → Option Nat
  | node v (leaf a) (leaf b) => match a.beq 0 && b.beq ones && (v % 32).beq 0 with
    | true => some (v / 32)
    | false => none
  | _ => none

/-- A diagram that returns a word unchanged has the value of that word. -/
theorem den_word {b : Bits} {k : Nat} (h : b.word = some k) : b.den ρ = ρ k := by
  unfold word at h
  split at h
  · rename_i v a c
    split at h
    · rename_i eq
      cases Option.some.inj h
      simp only [Bool.and_eq_true] at eq
      obtain ⟨⟨ha, hc⟩, hv⟩ := eq
      have := den_var (ρ := ρ) v
      rw [var, ← Nat.eq_of_beq_eq_true ha, ← Nat.eq_of_beq_eq_true hc,
        Nat.eq_of_beq_eq_true hv] at this
      rw [this]
      exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]
    · contradiction
  · contradiction

/-- All tested words have a number below `k`. -/
def within (k : Nat) : Bits → Bool
  | leaf _ => true
  | node v l h => match Nat.blt v (32 * k) with
    | true => match within k l with
      | true => within k h
      | false => false
    | false => false

/-- The value only depends on the tested words. -/
theorem den_congr {k : Nat} (same : ∀ i < k, ρ i = σ i) :
    ∀ {b : Bits}, b.within k = true → b.den ρ = b.den σ
  | leaf _, _ => rfl
  | node v l h, ok => by
    unfold within at ok
    split at ok
    · rename_i lt
      split at ok
      · rename_i left
        rw [den, den, den_congr same left, den_congr same ok, same (v / 32) (by
          have := Nat.blt_eq.mp lt
          omega)]
      · contradiction
    · contradiction

end Bits

end BtcLean.Impl.ISA.Reflect
