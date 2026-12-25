import BtcLean.Impl.ISA.RV64.CoreEvalReaderPublish
import BtcLean.Impl.ISA.RV64.GetOpFresh
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The state of the reader before it requests a larger block on RV64

  Checked claims:
  * This module only describes the state. The parser reaches it exactly when
    the payload does not fit in the old block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The reader's own stack pointer. -/
abbrev inner (sp : Word) : Word := sp + 18446744073709551504#64

/-- The reader has parsed a push that does not fit. The vector is empty
and nothing has been requested yet. -/
structure TooLarge (sp old ptr : Word) (cap : Nat) (u : State) (op : UInt8)
    (tail : List UInt8) (cap' n : Nat) (s : State) : Prop where
  /-- The registers at the request. -/
  selected : GetOp.Selected coreRV64GetOpBase (sp + 312#64) (ptr + word (1 + cap')) old
    (tokenArea sp) (tokenRegs u) s.mem op n cap s
  /-- The payload in the script. -/
  push : Payload op tail cap' n
  /-- It is complete. -/
  fit : n ≤ (tail.drop cap').length
  /-- It does not fit in the old block. -/
  large : cap < n
  /-- The frame. -/
  mid : Midway sp old (ptr + word (1 + cap')) cap u s.mem
  /-- Only the reader's frame and the three locals have changed. -/
  keep : Changes (spots sp tokenSlots) u.mem s.mem

end BtcLean.Impl.ISA.RV64.CoreEval
