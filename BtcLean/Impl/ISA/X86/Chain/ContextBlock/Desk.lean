import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Stage

/-!
  # The type `Desk`

  This type belongs to `PushByte.lean`:
  one more byte of the height in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the function needs from its frame while it builds the script for the height. RBX is
free. -/
structure Desk (p : Permissions) (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The entry of the previous block is on the stack. -/
  index : readLE heap (r 4 - 800#64) 8 = r 1
  /-- So is the manager. -/
  manager : readLE heap (r 4 - 792#64) 8 = r 2
  /-- The registers. -/
  regs : Regs (u 3) r u

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
