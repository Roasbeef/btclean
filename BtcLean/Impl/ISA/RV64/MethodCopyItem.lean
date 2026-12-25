import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.RV64.MethodCopyTest

/-!
  # The registers of DupN and OverN with the item to copy on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Method.Copy

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers that hold the item, together with those of the loop. -/
structure Loaded (stk : Word) (w k : Nat) (x : Item) (r : Nat → Word) : Prop
    extends Test stk w k r where
  /-- The address of the item. -/
  ptr : r 7 = x.ptr
  /-- Its length. -/
  size : r 9 = word x.bytes.length
  /-- Its capacity. -/
  room : r 6 = word x.cap
  /-- There is no error. -/
  fine : r 12 = 0
  /-- The size of a record. -/
  step : r 8 = 24

end BtcLean.Impl.ISA.RV64.Method.Copy
