import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.MultisigItem

/-!
  # The registers of OP_IFDUP on x86-64

  The function keeps the record of the top item in registers while it looks at
  the bytes of the item.
-/

namespace BtcLean.Impl.ISA.X86.IfDup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers hold the item and the engine. -/
structure Loaded (vm : Word) (x : Item) (r : Nat → Word) : Prop where
  /-- The address of the item. -/
  ptr : r 9 = x.ptr
  /-- Its length. -/
  size : r 10 = word x.bytes.length
  /-- Its capacity. -/
  room : r 2 = word x.cap
  /-- The engine. -/
  engine : r 6 = vm

end BtcLean.Impl.ISA.X86.IfDup
