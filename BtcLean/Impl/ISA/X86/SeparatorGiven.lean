import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.Spend.ScriptSeparators
import BtcLean.Impl.ISA.X86.GoLayout

/-!
  # The script that removeOpcodeRaw reads on x86-64

  The caller passes a script code of any contents that parses. The script may
  be an input of the caller or a buffer that an earlier routine returned.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The script `code` lies at `src` in the memory `m`. -/
structure Given (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (src : Word)
    (code : List UInt8) (cap : Nat) : Prop where
  /-- The script lies outside the stack area. -/
  source : Source p H a m src code.length
  /-- The bytes of the script. -/
  stored : Stored src code m
  /-- The cursor of the tokenizer has 32 bits with a sign. -/
  bound : code.length < 2 ^ 31
  /-- The script fits in its slice. -/
  fits : code.length ≤ cap
  /-- The capacity of the slice is a signed integer. -/
  limit : cap < 2 ^ 63
  /-- The heap has room for a buffer as large as the script. -/
  room : H.charge code.length ≤ H.room m
  /-- Every opcode of the script can be read. -/
  parses : Spend.Parses code

end BtcLean.Impl.ISA.X86.Separators
