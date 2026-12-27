import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `CopySite`

  This type belongs to `StringCopy.lean`:
  copying a string in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller of the constructor provides. -/
structure CopySite (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- The place for the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 10) 32
  /-- The place is not on the stack. -/
  gap : Apart (r 2 - 4160#64, 4160) (r 10, 32)
  /-- The source. -/
  source : Owned p.readable p.writable 8 (r 11, 32)
  /-- It is in use. -/
  sourceTaken : H.Owned m (r 11) 32
  /-- The source is not on the stack. -/
  sourceGap : Apart (r 2 - 4160#64, 4160) (r 11, 32)
  /-- The two objects are apart. -/
  apart : Apart (r 10, 32) (r 11, 32)
  /-- The source is a string. -/
  string : ∃ bs, StringAt p H (r 11) n bs m ∧
    ∀ q ∈ bs, Apart (r 2 - 4160#64, 4160) q ∧ Apart (r 10, 32) q
  /-- It is not too long. -/
  small : n + 1 ≤ 57344
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.RV64.Chain
