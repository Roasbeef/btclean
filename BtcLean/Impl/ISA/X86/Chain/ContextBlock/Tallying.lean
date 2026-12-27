import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Closing

/-!
  # The type `Tallying`

  This type belongs to `Tally.lean`:
  the sizes of the transactions in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The start of the loop over the sizes with or without witnesses. -/
def tallyHead : Bool → Word
  | false => coreAMD64ContextualCheckBlockBase + 808#64
  | true => coreAMD64ContextualCheckBlockBase + 896#64

/-- The end of the loop. -/
def tallyExit : Bool → Word
  | false => coreAMD64ContextualCheckBlockBase + 830#64
  | true => coreAMD64ContextualCheckBlockBase + 921#64

/-- The registers that the loop keeps. -/
abbrev tallyKept : List Nat := [12, 13, 14, 15]

/-- The counting stream. -/
def tallyStream (r : Nat → Word) : Bool → Word
  | false => r 4 - 680#64
  | true => r 4 - 696#64

/-- Its counter. -/
def tallyCounter (r : Nat → Word) : Bool → Word
  | false => r 4 - 712#64
  | true => r 4 - 704#64

/-- The state in the loop. The counting stream is on the stack. -/
structure Tallying (allow : Bool) (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop
    extends Closing p H fs c r m u heap where
  /-- The stream. -/
  stream : u 13 = tallyStream r allow
  /-- The stream leads to its counter. -/
  target : readLE heap (tallyStream r allow + 8#64) 8 = tallyCounter r allow

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
