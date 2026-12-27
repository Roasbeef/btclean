import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The objects of one step of Core's chain activation
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses of the objects that a step of the chain activation passes on. -/
structure StepPlace where
  /-- The verdict on the blocks. -/
  verdict : Word
  /-- The entry of the best candidate. -/
  most : Word
  /-- The block of this entry if the caller has it, or zero. -/
  block : Word
  /-- The record that counts the references to this block, or zero. -/
  control : Word
  /-- The list of new blocks for other parts of the program. -/
  trace : Word
  /-- The pool of transactions of disconnected blocks. -/
  pool : Word
  /-- The pool of waiting transactions, or zero. -/
  waiting : Word
  /-- The set of coins. -/
  coins : Word

end BtcLean.Impl.ISA.RV64.Chain
