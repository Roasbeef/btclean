import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.LogLibrary
import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Cover
import BtcLean.Impl.ISA.X86.Chain.MessageLibrary

/-!
  # The functions outside the proof that `AcceptBlockHeader` of Core on x86-64 calls
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The contracts of the called functions. The clock may show the seconds that satisfy
`shows`. The log is at `log` and the `ChainstateManager` at `c`. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (UserData p)) (shows : Nat → Prop)
    (log c : Word) : Prop where
  /-- The functions for `CheckBlockHeader`. -/
  header : HeaderCover p lib H
  /-- The functions for `ContextualCheckBlockHeader`. -/
  context : ContextHeader.Cover p lib H shows
  /-- The functions for the index. -/
  index : IndexCover p lib H
  /-- `uint256::ToString`. -/
  makers : lib.Covers (makerLibrary H)
  /-- The log. -/
  log : lib.Covers (logLibrary H log c)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
