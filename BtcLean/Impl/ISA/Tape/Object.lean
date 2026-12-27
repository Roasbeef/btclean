import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Objects in memory
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- An object of some words of eight bytes. A register and an offset give its address. -/
structure Object where
  /-- The register. -/
  reg : Nat
  /-- The offset. -/
  offset : Nat := 0
  /-- The number of words of eight bytes. -/
  words : Nat
  /-- The number of bytes of a shorter word at the end. -/
  tail : Nat := 0
  /-- The bytes after the shorter word also belong to the object. They are not known. -/
  full : Bool := false
  /-- The alignment of the address. -/
  align : Nat := 8
  /-- The words are arguments of the function. -/
  read : Bool
  /-- The words are results of the function. -/
  written : Bool
  deriving Repr, Inhabited, Lean.ToExpr

namespace Object

/-- The number of words. -/
def count (o : Object) : Nat := match o.tail with
  | 0 => o.words
  | _ + 1 => o.words + 1

/-- The number of bytes after the whole words. -/
def rest (o : Object) : Nat := match o.tail with
  | 0 => 0
  | n + 1 => match o.full with
    | true => Nat.max (n + 1) 8
    | false => n + 1

/-- The number of bytes. -/
def size (o : Object) : Nat := 8 * o.words + o.rest

/-- The number of bytes of a word. -/
def width (o : Object) (k : Nat) : Nat := match Nat.blt k o.words with
  | true => 8
  | false => o.tail

variable {o : Object} {k : Nat}

theorem rest_le : o.tail ≤ o.rest := by
  unfold rest
  split
  · omega
  · split
    · rename_i eq _ _
      rw [eq]
      exact Nat.le_max_left _ _
    · omega

/-- A word lies inside the object. -/
theorem bound (lt : k < o.count) : 8 * k + o.width k ≤ o.size := by
  have := o.rest_le
  unfold width count size at *
  split at lt <;> rename_i tail <;> split <;> rename_i small <;>
    simp only [Nat.blt_eq, Bool.eq_false_iff, ne_eq] at small <;> omega

/-- A word has at least one byte. -/
theorem width_pos (lt : k < o.count) : 0 < o.width k := by
  unfold width count at *
  split at lt <;> rename_i tail <;> split <;> rename_i small <;>
    simp only [Nat.blt_eq, Bool.eq_false_iff, ne_eq] at small <;> omega

/-- The words cover the object. -/
theorem covers (short : o.tail ≤ 8) (lt : 8 * k < o.size) : k < o.count := by
  have most : o.rest ≤ 8 := by
    unfold rest
    split
    · omega
    · rename_i n eq
      split
      · exact Nat.max_le.mpr ⟨by omega, le_rfl⟩
      · omega
  have none : o.tail = 0 → o.rest = 0 := fun h => by
    unfold rest
    rw [h]
  unfold size at lt
  unfold count
  split
  · rename_i h
    have := none h
    omega
  · omega

/-- A word has at most eight bytes. -/
theorem width_le (short : o.tail ≤ 8) : o.width k ≤ 8 := by
  unfold width
  split
  · decide
  · exact short

/-- The address. -/
def address (o : Object) (r : Nat → Word) : Word := r o.reg + BitVec.ofNat 64 o.offset

/-- The first `n` words at an address. -/
def firstWords (o : Object) (m : Memory) (a : Word) (n : Nat) : List Word :=
  (List.range n).map fun k => readLE m (a + BitVec.ofNat 64 (8 * k)) (o.width k)

/-- The words at an address. A short word has no other bits. -/
def wordsAt (o : Object) (m : Memory) (a : Word) : List Word := o.firstWords m a o.count

@[simp] theorem wordsAt_length {m : Memory} {a : Word} : (o.wordsAt m a).length = o.count := by
  rw [wordsAt, firstWords, List.length_map, List.length_range]

/-- One word. -/
theorem wordsAt_get {m : Memory} {a : Word} (lt : k < o.count) : (o.wordsAt m a)[k]? =
    some (readLE m (a + BitVec.ofNat 64 (8 * k)) (o.width k)) := by
  rw [wordsAt, firstWords, List.getElem?_map, List.getElem?_range lt]
  rfl

end Object

end BtcLean.Impl.ISA.Tape
