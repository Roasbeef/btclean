import BtcLean.Impl.ISA.RV64.Chain.Go.Stack

/-!
  # A running Go function

  A proof about a function follows its run from the entry. The caller cares
  about the difference between the memory at the entry and the memory at the
  return, so the proof has to remember the first one.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The entry of a function and what it promises to its caller. -/
structure Activation where
  /-- The stack pointer at the entry. -/
  base : Word
  /-- The ranges in use that the function may write. -/
  writes : List (Word × Nat)
  /-- The function takes at most this much from the heap. -/
  cost : Nat
  /-- The memory at the entry. -/
  mem : Memory

end BtcLean.Impl.ISA.RV64.Go
