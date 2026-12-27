import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Frame

/-!
  # The type `Refusing`

  This type belongs to `Reject.lean`:
  the rejections of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The ranges that the rejections may change. The saved registers are not among them. -/
abbrev lower (r : Nat → Word) : List (Word × Nat) := [(r 2, 72), (r 4 - 16728#64, 16664)]

/-- What a rejection starts with. -/
structure Refusing (p : Permissions) (H : Heap (UserData p)) (r u : Nat → Word) (m : Memory) :
    Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image m
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 16728#64, 16728)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 4 - 16728#64) 16736
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 16728#64, 16736) (r 2, 72)
  /-- The state. -/
  fresh : FreshState (user p) H (r 2) m
  /-- The texts for the reasons. -/
  texts : Literals p coreAMD64CommitmentTextsBase coreAMD64CommitmentTexts m
  /-- The formats for the messages. -/
  formats : Literals p coreAMD64CommitmentFormatsBase coreAMD64CommitmentFormats m
  /-- There is room for seven requests. -/
  room : ∃ k, H.room m (k + 7)
  /-- The registers. -/
  regs : Regs r u

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
