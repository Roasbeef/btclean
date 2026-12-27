import BtcLean.Impl.ISA.X86.Chain.TextLength
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleCover

/-!
  # The type `RootCheckCover`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The functions outside the proof that the check calls. -/
structure RootCheckCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop extends
    MerkleCover p lib H where
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)

end BtcLean.Impl.ISA.X86.Chain
