import BtcLean.Impl.ISA.Tape.Binary
import BtcLean.Impl.ISA.Tape.Operand

/-!
  # Operations of a run

  Besides the operations on two words there are the carry and the borrow of long numbers, a choice
  between two words, and the results of functions that the code calls.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The functions that the code calls. The number selects the function, and the last argument
selects a word of its result. -/
abbrev Calls := Nat → List Word → Nat → Word

/-- One step of a run. -/
inductive Operation where
  /-- An operation on two words. -/
  | binary (op : Binary) (a b : Operand)
  /-- The carry of the sum of three words. -/
  | carry (a b c : Operand)
  /-- One if the first word is less than the sum of the others, and zero otherwise. -/
  | borrow (a b c : Operand)
  /-- The first word if the condition is not zero, and the second one otherwise. -/
  | choose (c a b : Operand)
  /-- A word of the result of a function. -/
  | call (f : Nat) (args : List Operand) (j : Nat)
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

/-- The values of a list of operands. -/
def Operand.values (words : List Word) : List Operand → Option (List Word)
  | [] => some []
  | a :: rest => match a.value words, values words rest with
    | some x, some xs => some (x :: xs)
    | _, _ => none

namespace Operation

/-- The result of an operation after the given words. -/
def value (F : Calls) (words : List Word) : Operation → Option Word
  | binary op a b => match a.value words, b.value words with
    | some x, some y => some (op.apply x y)
    | _, _ => none
  | carry a b c => match a.value words, b.value words, c.value words with
    | some x, some y, some z => some (BitVec.ofNat 64 ((x.toNat + y.toNat + z.toNat) / 2 ^ 64))
    | _, _, _ => none
  | borrow a b c => match a.value words, b.value words, c.value words with
    | some x, some y, some z => some (bit (Nat.blt x.toNat (y.toNat + z.toNat)))
    | _, _, _ => none
  | choose c a b => match c.value words with
    | some z => match z == 0 with
      | true => b.value words
      | false => a.value words
    | none => none
  | call f args j => match Operand.values words args with
    | some xs => some (F f xs j)
    | none => none

end Operation

/-- The words that a list of operations computes after the inputs. Both lists have the last
element first. -/
def words (F : Calls) (inputs : List Word) : List Operation → List Word
  | [] => inputs
  | op :: rest => ((op.value F (words F inputs rest)).getD 0) :: words F inputs rest

end BtcLean.Impl.ISA.Tape
