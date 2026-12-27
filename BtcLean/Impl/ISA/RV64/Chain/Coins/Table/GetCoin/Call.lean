import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Source

/-!
# What the copy of a coin object needs

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The ranges that the copy changes. -/
abbrev giveRanges (r : Nat → Word) : List (Word × Nat) := [(r 2 - 4208#64, 4096), (r 12, 48)]

/-- What the copy needs. -/
structure GiveCall (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4208#64) 4208
  /-- The program may use the caller's object. -/
  object : Owned p.readable p.writable 8 (r 12, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 12) 48
  /-- It is apart from the stack. -/
  apart : Apart (r 2 - 4208#64, 4208) (r 12, 48)
  /-- There is room for the script. -/
  room : ∃ j, H.room m (j + 1)

end BtcLean.Impl.ISA.RV64.Chain
