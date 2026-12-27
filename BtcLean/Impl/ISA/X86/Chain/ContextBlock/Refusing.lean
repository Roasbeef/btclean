import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame

/-!
  # The type `Refusing`

  This type belongs to `Reject.lean`:
  the rejections of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The ranges that the rejections may change. The saved registers are not among them. -/
abbrev lower (r : Nat → Word) : List (Word × Nat) := [(r 6, 72), (r 4 - 17544#64, 17480)]

/-- What a rejection starts with. -/
structure Refusing (p : Permissions) (H : Heap (UserData p)) (r u : Nat → Word) (m : Memory) :
    Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image m
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 4 - 17544#64) 17552
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)
  /-- The state. -/
  fresh : FreshState (user p) H (r 6) m
  /-- The reason for the rejection of a lock time. -/
  finality : Literals p coreAMD64FinalityTextBase coreAMD64FinalityText m
  /-- The message for a wrong height. -/
  height : Literals p coreAMD64HeightTextBase coreAMD64HeightText m
  /-- The other texts for the rejections. -/
  body : Literals p coreAMD64BodyTextsBase coreAMD64BodyTexts m
  /-- There is room for four requests. -/
  room : ∃ k, H.room m (k + 4)
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 808#64
  /-- The state. -/
  u5 : u 5 = r 6
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
