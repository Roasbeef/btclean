import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The type `RootSaved`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory of the frame. The function was entered with the registers `r` and the
memory `m`. -/
structure RootSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The return address. -/
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

end BtcLean.Impl.ISA.X86.Chain
