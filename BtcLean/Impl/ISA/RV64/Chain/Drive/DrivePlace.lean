import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The addresses that `ActivateBestChain` of Core uses

  The addresses of the node objects that the function reads, and the two function pointers of the
  thread library that it calls.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses that stay the same while `ActivateBestChain` runs. -/
structure DrivePlace where
  /-- The `Chainstate`. -/
  state : Word
  /-- The `ChainstateManager`. -/
  chainman : Word
  /-- The pool of waiting transactions, or zero. -/
  waiting : Word
  /-- The queue of events for other parts of the program, or zero. -/
  signals : Word
  /-- The object that hears about a new tip. -/
  notices : Word
  /-- The table of the functions of this object. -/
  table : Word
  /-- The function `blockTip` of this object. -/
  notify : Word
  /-- The flag that asks the node to stop. -/
  interrupt : Word
  /-- The lock `cs_main`. -/
  main : Word
  /-- The function that takes a lock. -/
  lock : Word
  /-- The function that gives a lock back. -/
  unlock : Word

end BtcLean.Impl.ISA.RV64.Chain
