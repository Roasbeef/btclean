import BtcLean.Impl.ISA.LoopJob

/-!
  # One opcode on its way through btcd's script loop
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (ExecState)

/-- The variables of one opcode: what the script contains at this place, the
state of the rule before the opcode, and where btcd keeps it. -/
structure Visit where
  /-- The opcode byte. -/
  op : UInt8
  /-- The slice of the pushed bytes. It is empty for an opcode that is not a
  data push. -/
  data : Item
  /-- The position after the opcode and its pushed bytes. -/
  next : Nat
  /-- The state of the rule. The opcode is counted already. -/
  st : ExecState
  /-- The stack pointer at the function entry with the stack below it. -/
  a : StackArea
  /-- The goroutine. -/
  g : Word
  /-- The inputs. No opcode changes them. -/
  I : Word → Prop
  /-- The array of the open conditionals. -/
  conds : Word
  /-- The number of words in that array. -/
  room : Nat

end BtcLean.Impl.ISA.Loop
