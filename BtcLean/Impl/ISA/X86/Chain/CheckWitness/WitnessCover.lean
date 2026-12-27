import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootCheckCover

/-!
  # The type `WitnessCover`

  This type belongs to `CheckWitness.lean`:
  CheckWitnessMalleation in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The functions that `CheckWitnessMalleation` calls and that stay outside the proof. -/
structure WitnessCover (p : Permissions) (lib : Library) (H : Heap (UserData p)) : Prop extends
    RootCheckCover p lib H where
  /-- The SHA-256 hasher. -/
  hasher : lib.Covers (CoreSha.library p)
  /-- The formatter. -/
  makers : lib.Covers (makerLibrary H)

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
