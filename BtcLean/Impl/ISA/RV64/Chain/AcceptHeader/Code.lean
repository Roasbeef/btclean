import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.Constant

/-!
  # The code of `AcceptBlockHeader` and of the functions that it calls in Core on RV64

  Checked claims:
  * `Code.frozen`: changes of writable bytes keep the code and the texts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The functions and the texts are in memory. -/
structure Code (p : Permissions) (m : Memory) : Prop where
  /-- The functions of the header index. -/
  index : Linked p CoreIndexRV64.image m
  /-- The header checks. -/
  checks : HeaderCode p m
  /-- The texts of `CheckBlockHeader`. -/
  headerTexts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m
  /-- The texts of `ContextualCheckBlockHeader`. -/
  contextTexts : Constant p coreRV64HeaderContextTextsBase coreRV64HeaderContextTexts m
  /-- The texts of this function. -/
  texts : Constant p coreRV64IndexTextsBase coreRV64IndexTexts m
  /-- The text for a known header. -/
  duplicate : Constant p coreRV64DuplicateTextBase coreRV64DuplicateText m
  /-- The empty text. -/
  empty : Constant p coreRV64EmptyTextBase coreRV64EmptyText m

/-- The code and the texts survive changes of writable bytes. -/
theorem Code.frozen (h : Code p m) (keep : Frozen p m heap) : Code p heap :=
  ⟨h.index.frozen keep, h.checks.frozen keep, h.headerTexts.frozen keep,
    h.contextTexts.frozen keep, h.texts.frozen keep, h.duplicate.frozen keep, h.empty.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
