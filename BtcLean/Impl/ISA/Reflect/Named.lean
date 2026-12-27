import BtcLean.Impl.ISA.Reflect.Renew
import BtcLean.Impl.ISA.Reflect.Reverse
import BtcLean.Impl.ISA.Reflect.Words

/-!
  # Named words in memory

  A run starts with names for the words that a function reads. Two consecutive
  words fill one cell of eight bytes.

  Checked claims:

  * cells with named words describe the memory if each name has the value of
    its word, and conversely
  * the same holds for words in big-endian order
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The expression for a named word. -/
def Expr.name (k : Nat) : Expr := .sum (1 <<< (64 * k))

/-- The expression for a named word with its bytes in reverse order. -/
def Expr.reversed (k : Nat) : Expr := .bits (Bits.var (32 * k)).reversed

/-- The expressions for some consecutive names. -/
def names (first count : Nat) : List Expr := (List.range count).map fun i => .name (first + i)

/-- Cells with two expressions each. -/
def pairs (f : Nat → Expr) (first count : Nat) : List Cell :=
  (List.range count).map fun i => .pair (.some (f (first + 2 * i))) (.some (f (first + 2 * i + 1)))

variable {t : Table} {A : Assignment} {n k first count : Nat} {m : Memory} {a : Word}

/-- The value of a named word. -/
theorem den_name (opens : t.opens n = true) (room : n < capacity) (pos : 0 < k) (le : k ≤ n) :
    A.den t (.name k) = A.free k := by
  rw [Table.opens, List.all_eq_true] at opens
  have h := opens (k - 1) (List.mem_range.mpr (by omega))
  rw [show k - 1 + 1 = k by omega] at h
  simp only [Assignment.den, Expr.name, Expr.den, sumValue]
  rw [laneSum_unit (by omega), Nat.zero_add]
  refine Table.value_free pos ?_
  split at h
  · assumption
  · contradiction

/-- The value of a named word with its bytes in reverse order. -/
theorem den_reversed_name (opens : t.opens n = true) (room : n < capacity) (pos : 0 < k)
    (le : k ≤ n) : A.den t (.reversed k) = reverse (A.free k) := by
  rw [← den_name (A := A) opens room pos le]
  simp only [Assignment.den, Expr.reversed, Expr.name, Expr.den, sumValue]
  rw [laneSum_unit (by omega), Nat.zero_add, Bits.den_reversed, Bits.den_var,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  congr 1
  exact BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

/-- An element of a mapped list. -/
theorem nth_map {α β : Type} (d : β) (f : α → β) : ∀ {l : List α} {i : Nat} {x : α},
    l[i]? = some x → nth d i (l.map f) = f x
  | [], i, _, h => by simp at h
  | b :: rest, 0, _, h => by
    obtain rfl : b = _ := by simpa using h
    rfl
  | b :: rest, i + 1, _, h => nth_map d f (l := rest) (by simpa using h)

private theorem nth_names (lt : k < count) :
    nth (.const 0) k (names first count) = .name (first + k) :=
  nth_map _ _ (by simp [lt])

/-- An element after the end of a list. -/
theorem length_nth {α : Type} (d : α) : ∀ {l : List α} {i : Nat},
    l.length ≤ i → nth d i l = d
  | [], i, _ => by cases i <;> rfl
  | _ :: rest, i + 1, h => length_nth d (l := rest) (by simpa using h)

/-- Named words describe an array if each name has the value of its element. -/
theorem names_words {ws : Array UInt32} (opens : t.opens n = true) (room : n < capacity)
    (pos : 0 < first) (le : first + count ≤ n + 1) (size : ws.size = count)
    (value : ∀ i < count, A.free (first + i) = ws[i]!.toBitVec) :
    Words t A ws (names first count) where
  size := by simp [names, size]
  den i := by
    by_cases lt : i < count
    · rw [nth_names lt, den_name opens room (by omega) (by omega), value i lt]
    · rw [length_nth _ (by simpa [names] using lt), getElem!_neg _ _ (by omega)]
      rfl

private theorem halves (m : Memory) (a : Word) :
    (readLE m a 8).truncate 32 = (readLE m a 4).truncate 32 ∧
      ((readLE m a 8) >>> 32).truncate 32 = (readLE m (a + 4) 4).truncate 32 := by
  have next (i j : Nat) :
      a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have four : a + 4 = a + BitVec.ofNat 64 4 := rfl
  simp only [readLE, four, next]
  constructor <;> bv_decide

/-- Cells with pairs of words describe the memory if each expression has the value of its
word, and conversely. -/
theorem pairs_holds {f : Nat → Expr} : (∀ j < count,
    (nth Cells.unknown j (pairs f first count)).Holds t A
      (readLE m (a + BitVec.ofNat 64 (8 * j)) 8)) ↔
    ∀ i < 2 * count, (readLE m (a + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
      A.den t (f (first + i)) := by
  have cell (j : Nat) (lt : j < count) :
      (nth Cells.unknown j (pairs f first count)).Holds t A
        (readLE m (a + BitVec.ofNat 64 (8 * j)) 8) ↔
      (readLE m (a + BitVec.ofNat 64 (4 * (2 * j))) 4).truncate 32 =
          A.den t (f (first + 2 * j)) ∧
        (readLE m (a + BitVec.ofNat 64 (4 * (2 * j + 1))) 4).truncate 32 =
          A.den t (f (first + (2 * j + 1))) := by
    rw [pairs, nth_map _ _ (x := j) (by simp [lt])]
    obtain ⟨low, high⟩ := halves m (a + BitVec.ofNat 64 (8 * j))
    have next : a + BitVec.ofNat 64 (8 * j) + 4 = a + BitVec.ofNat 64 (4 * (2 * j + 1)) := by
      rw [BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [next] at high
    rw [show 4 * (2 * j) = 8 * j by omega]
    simp only [Cell.Holds, Half.Holds, Cell.pick, low, high, Nat.add_assoc]
  constructor
  · intro h i lt
    have both := (cell (i / 2) (by omega)).mp (h (i / 2) (by omega))
    rcases Nat.mod_two_eq_zero_or_one i with even | odd
    · rw [show 2 * (i / 2) = i by omega] at both
      exact both.1
    · rw [show 2 * (i / 2) + 1 = i by omega] at both
      exact both.2
  · exact fun h j lt => (cell j lt).mpr ⟨h _ (by omega), h _ (by omega)⟩

end BtcLean.Impl.ISA.Reflect
