import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckCover
import BtcLean.Impl.ISA.X86.Chain.SetFrame.SetCover

/-!
  # The type `BlockCover`

  This type belongs to `CheckBlock.lean`:
  CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The functions that `CheckBlock` calls and that stay outside the proof. -/
structure BlockCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop extends
    RootCheckCover p lib H, SetCover p lib H where
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)
  /-- The message for a bad transaction. -/
  makers : lib.Covers (makerLibrary H)

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
