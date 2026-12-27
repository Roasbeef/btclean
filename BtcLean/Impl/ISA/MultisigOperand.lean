import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.StackPush

/-!
  # One operand of btcd's opcodeCheckMultiSig on the main stack

  The opcode takes its operands one by one, and each time it knows only that
  one more item is on the stack. So the facts about one item stand alone. They
  also hold for the items of a stack that is too short for the opcode.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The item `x` lies on the main stack above `d` other items. -/
structure Operand (p : Permissions) (I : Word → Prop) (main : Word) (start : Memory) (d : Nat)
    (x : Item) : Prop where
  /-- The bound for the rows of the main stack. -/
  few : d + 1 < 2 ^ 31
  /-- The slot of the item. -/
  slot : Span (Seen p I) (StackPush.slot main d) 24
  /-- The slot holds the slice of the item. -/
  slice : SliceAt start (StackPush.slot main d) x.ptr (word x.bytes.length) (word x.cap)
  /-- The bytes of the item. -/
  item : x.At p I start

end BtcLean.Impl.ISA.Multisig
