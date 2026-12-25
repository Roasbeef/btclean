import BtcLean.Impl.ISA.X86.ExecuteSite

/-!
  # The place in a script on x86-64

  This module names the values that change from one opcode to the next. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The selected script, the place in it, and the counters of the engine. -/
structure Cursor where
  /-- The address of the script. -/
  data : Word
  /-- The capacity of its slice. -/
  cap : Word
  /-- The index of the script in the engine. -/
  index : Word
  /-- The script. -/
  bytes : List UInt8
  /-- The number of bytes before the next opcode. -/
  pos : Nat
  /-- The number of items on the main stack. -/
  items : Nat
  /-- The index of the opcode. -/
  ordinal : Word
  /-- The number of counted operations. -/
  count : Nat

end BtcLean.Impl.ISA.X86.Execute
