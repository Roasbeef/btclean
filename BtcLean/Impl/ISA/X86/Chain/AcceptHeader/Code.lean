import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Code
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Literals

/-!
  # The code of `AcceptBlockHeader` and of the functions that it calls in Core on x86-64

  Checked claims:
  * `Code.frozen`: changes of writable bytes keep the code and the texts.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory}

/-- The functions and the texts are in memory. -/
structure Code (p : Permissions) (m : Memory) : Prop where
  /-- The functions of the header index. -/
  index : Linked p CoreIndexAMD64.image m
  /-- The header checks. -/
  checks : HeaderCode p m
  /-- The constant for the complement of a target. -/
  ones : Constant p coreAMD64OnesBase coreAMD64Ones m
  /-- The constant for the successor of a number. -/
  one : Constant p coreAMD64OneBase coreAMD64One m
  /-- The texts of `CheckBlockHeader`. -/
  headerTexts : Literals p coreAMD64HeaderTextsBase coreAMD64HeaderTexts m
  /-- The long texts of `ContextualCheckBlockHeader`. -/
  contextTexts : Literals p coreAMD64ContextTextsBase coreAMD64ContextTexts m
  /-- The short texts of `ContextualCheckBlockHeader`. -/
  contextReasons : Literals p coreAMD64ContextReasonsBase coreAMD64ContextReasons m
  /-- The format of the last message. -/
  texts : Literals p coreAMD64IndexTextsBase coreAMD64IndexTexts m
  /-- The reasons of this function. -/
  reasons : Literals p coreAMD64IndexReasonsBase coreAMD64IndexReasons m
  /-- The text for a known header. -/
  duplicate : Literals p coreAMD64DuplicateTextBase coreAMD64DuplicateText m
  /-- The empty text. -/
  empty : Literals p coreAMD64EmptyTextBase coreAMD64EmptyText m

/-- The code and the texts survive changes of writable bytes. -/
theorem Code.frozen (h : Code p m) (keep : Frozen (user p) m heap) : Code p heap :=
  ⟨h.index.frozen keep, h.checks.frozen keep, h.ones.frozen keep, h.one.frozen keep,
    h.headerTexts.frozen keep, h.contextTexts.frozen keep, h.contextReasons.frozen keep,
    h.texts.frozen keep, h.reasons.frozen keep, h.duplicate.frozen keep, h.empty.frozen keep⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
