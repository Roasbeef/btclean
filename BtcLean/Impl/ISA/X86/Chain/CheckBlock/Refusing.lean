import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Regs
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # The type `Refusing`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Desk FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Invalid
open Wide

/-- The ranges of a rejection: the state, the two strings, and the stack with the lowest slot of
the frame. -/
abbrev desk (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 72), (r 4 - 136#64, 32), (r 4 - 168#64, 32), (r 4 - 4632#64, 4296)]

/-- What a rejection starts with. The state has no verdict yet. -/
structure Refusing (p : Permissions) (H : Heap (UserData p)) (r u : Nat → Word) (m : Memory) :
    Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image m
  /-- The places. The message is built first. -/
  places : Desk (user p) H (desk r) (r 4 - 344#64) (r 6) (r 4 - 136#64) (r 4 - 168#64) m
  /-- The places with the reason first. -/
  turned : Desk (user p) H (desk r) (r 4 - 344#64) (r 6) (r 4 - 168#64) (r 4 - 136#64) m
  /-- The stack for the function that records the rejection. -/
  deep : Deep p H (desk r) (r 4 - 344#64) (r 6) (r 4 - 168#64) (r 4 - 136#64) m
  /-- The lowest slot of the frame. -/
  low : Owned (reads p) (writes p) 8 (r 4 - 344#64, 8)
  /-- It is in use. -/
  lowTaken : H.Owned m (r 4 - 344#64) 8
  /-- It is not in the state. -/
  lowGap : Apart (r 4 - 344#64, 8) (r 6, 72)
  /-- The state. -/
  fresh : FreshState (user p) H (r 6) m
  /-- The texts. -/
  texts : Literals p coreAMD64BlockTextsBase coreAMD64BlockTexts m
  /-- There is room for four requests. -/
  room : ∃ k, H.room m (k + 4)
  /-- The registers. -/
  regs : Regs r u

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
