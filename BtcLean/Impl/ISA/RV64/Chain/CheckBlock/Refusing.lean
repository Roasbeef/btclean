import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame

/-!
  # The type `Refusing`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The ranges of a rejection. -/
abbrev desk (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 72), (r 2 - 224#64, 32), (r 2 - 192#64, 32), below (r 2 - 368#64)]

/-- What a rejection starts with. The state has no verdict yet. -/
structure Refusing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The functions of the library. -/
  cover : CheckCover p lib H
  /-- The places. -/
  places : Desk p H (desk r) (r 2 - 368#64) (r 11) (r 2 - 224#64) (r 2 - 192#64) m
  /-- The state. -/
  fresh : FreshState p H (r 11) m
  /-- The texts. -/
  texts : Constant p coreRV64BlockTextsBase coreRV64BlockTexts m
  /-- There is room for four requests. -/
  room : ∃ k, H.room m (k + 4)
  /-- The registers. -/
  regs : Regs cell r u

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
