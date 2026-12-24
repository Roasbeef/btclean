import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.GetOpFresh
import BtcLean.Impl.ISA.X86.InterpreterReaderPublish

/-!
  # The state of the reader before it requests a larger block

  Checked claims:
  * This module only describes the state. The parser reaches it exactly when
    the payload does not fit in the old block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The reader's own stack pointer. -/
abbrev inner (sp : Word) : Word := sp + 18446744073709551520#64

/-- The reader has parsed a push that does not fit. The vector is empty
and nothing has been requested yet. -/
structure TooLarge (sp fs old ptr : Word) (cap : Nat) (u : State) (op : UInt8)
    (tail : List UInt8) (cap' n : Nat) (s : State) : Prop where
  /-- The registers at the request. -/
  selected : GetOp.Selected coreAMD64GetOpBase (sp + 288#64) (ptr + word (1 + cap')) old fs
    (tokenArea sp) s.mem op n cap s
  /-- The payload in the script. -/
  push : Payload op tail cap' n
  /-- It is complete. -/
  fit : n ≤ (tail.drop cap').length
  /-- It does not fit in the old block. -/
  large : cap < n
  /-- The frame. -/
  mid : Midway sp fs old (ptr + word (1 + cap')) cap u s.mem
  /-- Only the reader's frame and the three locals have changed. -/
  keep : Changes (spots sp tokenSlots) u.mem s.mem
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false

end BtcLean.Impl.ISA.X86.Interpreter
