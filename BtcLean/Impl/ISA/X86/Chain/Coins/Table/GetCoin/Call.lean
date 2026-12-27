import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Source
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# What the copy of `GetCoin` needs on x86-64

The copy gets the coin object of an entry. It writes the caller's object, and `malloc` uses the
stack under the frame.

Checked claims:

* `GiveCall`: the memory of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The ranges that the copy changes: the stack under the frame, and the caller's object. -/
abbrev giveRanges (r : Nat → Word) : List (Word × Nat) := [(r 4 - 4192#64, 4112), (r 2, 48)]

/-- What the copy needs. -/
structure GiveCall (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4120)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 4200#64) 4208
  /-- The program may use the caller's object. -/
  object : Owned (reads p) (writes p) 8 (r 2, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 2) 48
  /-- It is apart from the stack. -/
  apart : Apart (r 4 - 4200#64, 4208) (r 2, 48)
  /-- There is room for the script. -/
  room : ∃ j, H.room m (j + 1)

end BtcLean.Impl.ISA.X86.Chain
