import BtcLean.Impl.ISA.RV64.Chain.Active.EntryVector
import BtcLean.Impl.ISA.RV64.Chain.Tip.HeldBlock

/-!
  # The list of connected blocks

  `ConnectTip` adds each new block to a list for other parts of the program. The list is a vector
  of records of 24 bytes. A record has the pointer to the block index entry, the pointer to the
  block and the pointer to the record that counts the references to the block. The last record is
  empty. This file describes the vector as a vector of words.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The words of the records. -/
def recordWords (xs : List HeldBlock) : List Word :=
  xs.flatMap fun h => [h.entry, h.block, h.control]

/-- A record has three words. -/
theorem recordWords_length (xs : List HeldBlock) : (recordWords xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [recordWords, List.flatMap_cons, List.length_append, ← recordWords, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The words with one more record. -/
theorem recordWords_append (xs : List HeldBlock) (h : HeldBlock) :
    recordWords (xs ++ [h]) = recordWords xs ++ [h.entry, h.block, h.control] := by
  simp [recordWords]

/-- The list at the address `a` has the records `xs` and one empty record. Its block starts at `b`
and has room for `cap` records. -/
def TraceAt (p : Permissions) (H : Heap (Data p)) (a b : Word) (cap : Nat) (xs : List HeldBlock)
    (m : Memory) : Prop :=
  EntryVector p H a b (3 * cap) (recordWords xs ++ [0#64, 0#64, 0#64]) m

/-- The ranges of the list. -/
abbrev traceParts (a b : Word) (cap : Nat) : List (Word × Nat) := [(a, 24), (b, 8 * (3 * cap))]

end BtcLean.Impl.ISA.RV64.Chain
