import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.X86.OverTest

/-!
  # The registers of OverN that hold an item on x86-64

  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Over

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers that hold the item, together with those of the loop. -/
structure Loaded (stk : Word) (i k : Nat) (x : Item) (r : Nat → Word) : Prop
    extends Test stk i k r where
  /-- The address of the item. -/
  ptr : r 10 = x.ptr
  /-- Its length. -/
  size : r 11 = word x.bytes.length
  /-- Its capacity. -/
  room : r 8 = word x.cap
  /-- There is no error. -/
  fine : r 1 = 0

end BtcLean.Impl.ISA.X86.Over
