import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore
import BtcLean.Impl.ISA.RV64.Chain.TextLength

/-!
  # The type `TextSite`

  This type belongs to `StringOf.lean`:
  building a string from a text constant in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller of the constructor provides. -/
structure TextSite (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The place for the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- So is the place for the string. -/
  taken : H.Owned m (r 10) 32
  /-- The place is not on the stack. -/
  gap : Apart (r 2 - 4160#64, 4160) (r 10, 32)
  /-- The text. -/
  text : TextAt p (r 11) n m
  /-- It is not too long. -/
  small : n + 1 ≤ largeLimit
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + units (n + 1))

end BtcLean.Impl.ISA.RV64.Chain
