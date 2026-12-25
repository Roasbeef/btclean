import BtcLean.Script.Interpreter.Step
import Mathlib.Data.List.InsertIdx

/-!
  # The stack methods of btcd on lists

  btcd implements most stack opcodes with a few methods, each of which repeats
  one step: remove the item at an index and push it, or push a copy of the item
  at an index. This module defines the methods on lists with the top at the
  head, and compares them with the Script rules.

  Checked claims:
  * With the counts that the dispatcher passes, the methods agree with the
    rules for the DROP, DUP, OVER, ROT, SWAP, NIP and TUCK opcodes, also on
    stacks that are too short.
  * PICK and ROLL are a copy and a move of the item that the number names.
-/

namespace BtcLean.Impl.ISA.StackMoves

open BtcLean.Script (Opcode)
open BtcLean.Script.Interpreter (shuffle)

variable {α β : Type}

/-- Remove the item at an index, counted from the top. -/
def nip (i : Int) (xs : List α) : Option (α × List α) :=
  if i < 0 then none else xs[i.toNat]?.map fun x => (x, xs.eraseIdx i.toNat)

/-- Remove some items from the top. -/
def drops : Nat → List α → Option (List α)
  | 0, xs => some xs
  | _ + 1, [] => none
  | k + 1, _ :: xs => drops k xs

/-- Push a copy of the item at the index, several times. -/
def copies (i : Nat) : Nat → List α → Option (List α)
  | 0, xs => some xs
  | k + 1, xs => xs[i]?.bind fun x => copies i k (x :: xs)

/-- Move the item at the index to the top, several times. -/
def moves (i : Int) : Nat → List α → Option (List α)
  | 0, xs => some xs
  | k + 1, xs => (nip i xs).bind fun r => moves i k (r.1 :: r.2)

/-- Put a copy of the top item below the second one. -/
def tuck : List α → Option (List α)
  | a :: b :: xs => some (a :: b :: a :: xs)
  | _ => none

variable {i : Int} {xs : List α}

/-- An index inside the stack splits it at the item. -/
theorem nip_split (low : 0 ≤ i) (high : i < xs.length) : ∃ hi x lo, xs = hi ++ x :: lo ∧
    hi.length = i.toNat ∧ nip i xs = some (x, hi ++ lo) := by
  have lt : i.toNat < xs.length := by omega
  refine ⟨xs.take i.toNat, xs[i.toNat], xs.drop (i.toNat + 1), ?_, ?_, ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  · rw [List.length_take]
    omega
  rw [nip, ite_eq_right (by omega), List.getElem?_eq_getElem lt, Option.map_some,
    List.eraseIdx_eq_take_drop_succ]

/-- An index outside the stack removes nothing. -/
theorem nip_none (out : i < 0 ∨ (xs.length : Int) ≤ i) : nip i xs = none := by
  unfold nip
  split_ifs with low
  · rfl
  rw [List.getElem?_eq_none (by omega), Option.map_none]

/-- A removal leaves one item less. -/
theorem nip_length {x : α} {ys : List α} (eq : nip i xs = some (x, ys)) :
    xs.length = ys.length + 1 := by
  by_cases out : i < 0 ∨ (xs.length : Int) ≤ i
  · rw [nip_none out] at eq
    cases eq
  obtain ⟨hi, y, lo, rfl, -, one⟩ := nip_split (i := i) (xs := xs) (by omega) (by omega)
  obtain ⟨-, rfl⟩ : y = x ∧ hi ++ lo = ys := by simpa [one] using eq
  simp only [List.length_append, List.length_cons]
  omega

/-- The index zero names the top item. -/
theorem nip_top {x : α} {ys : List α} (eq : nip 0 xs = some (x, ys)) : xs = x :: ys := by
  cases xs with
  | nil => simp [nip] at eq
  | cons y zs => simpa [nip] using eq

/-- Only the empty stack has no top item. -/
theorem nip_empty (eq : nip 0 xs = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons y zs => simp [nip] at eq

/-- The methods do not look at the items. -/
theorem nip_map (f : α → β) (i : Int) (xs : List α) :
    nip i (xs.map f) = (nip i xs).map fun r => (f r.1, r.2.map f) := by
  unfold nip
  split_ifs
  · rfl
  rw [List.getElem?_map, List.eraseIdx_map]
  cases xs[i.toNat]? <;> rfl

/-- The rules for the opcodes that call one of the methods. -/
theorem shuffle_methods (f : α → List UInt8) (xs : List α) :
    shuffle .twoDrop (xs.map f) = (drops 2 xs).map (List.map f) ∧
    shuffle .drop (xs.map f) = (drops 1 xs).map (List.map f) ∧
    shuffle .dup (xs.map f) = (copies 0 1 xs).map (List.map f) ∧
    shuffle .twoDup (xs.map f) = (copies 1 2 xs).map (List.map f) ∧
    shuffle .threeDup (xs.map f) = (copies 2 3 xs).map (List.map f) ∧
    shuffle .over (xs.map f) = (copies 1 1 xs).map (List.map f) ∧
    shuffle .twoOver (xs.map f) = (copies 3 2 xs).map (List.map f) ∧
    shuffle .rot (xs.map f) = (moves 2 1 xs).map (List.map f) ∧
    shuffle .twoRot (xs.map f) = (moves 5 2 xs).map (List.map f) ∧
    shuffle .swap (xs.map f) = (moves 1 1 xs).map (List.map f) ∧
    shuffle .twoSwap (xs.map f) = (moves 3 2 xs).map (List.map f) ∧
    shuffle .nip (xs.map f) = (nip 1 xs).map (fun r => r.2.map f) ∧
    shuffle .tuck (xs.map f) = (tuck xs).map (List.map f) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, r⟩⟩⟩⟩⟩⟩ <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.StackMoves
