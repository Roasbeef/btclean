import BtcLean.Impl.ISA.RV64.GetOpRuntime
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Core RV64 reader permissions when a push needs more space

  The vector and caller spills are naturally aligned. Both runtime
  targets use the same load bias as the reader. Allocation supplies
  the new buffer permissions separately.

  Checked claims:
  * The two caller spills fit the permitted stack range.
  * The vector pointer and capacity loads fit the readable header.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages

/-- Access to the reader, both helper symbols, the saved operands and
the three words of the output vector. -/
structure BufferAccess (p : Permissions) (base sp vec : Word) : Prop where
  /-- The reader can execute at its load address. -/
  text : TextAccess p base coreRV64GetOp.size
  /-- The allocator can execute at its linked address. -/
  new : TextAccess p (newPC base) coreRV64OperatorNew.size
  /-- The deallocator can execute at its linked address. -/
  delete : TextAccess p (deletePC base) coreRV64SizedDelete.size
  /-- The stack obeys the call alignment. -/
  aligned : sp.toNat % 16 = 0
  /-- Both spills are readable and writable. -/
  stack : Span p.readable sp 16 ∧ Span p.writable sp 16
  /-- The header is readable and writable at word alignment. -/
  header : Span p.readable vec 24 ∧ Span p.writable vec 24 ∧ vec.toNat % 8 = 0

variable {p : Permissions} {base sp vec : Word} {permit : Word → Prop}

/-- Both caller saves are aligned words inside the 16-byte area. -/
theorem BufferAccess.slots (h : BufferAccess p base sp vec) (span : Span permit sp 16) :
    DataAccess permit sp 8 ∧ DataAccess permit (sp + 8) 8 := by
  have aligned : sp.toNat % 8 = 0 := by have := h.aligned; omega
  exact ⟨⟨aligned, by simpa using span.field 0 8 (by decide)⟩,
    Spend.rvSlot span aligned (by decide) (by decide) (by decide)⟩

/-- Both the start and the capacity limit are readable aligned pointers. -/
theorem BufferAccess.limits (h : BufferAccess p base sp vec) :
    DataAccess p.readable vec 8 ∧ DataAccess p.readable (vec + 16) 8 := by
  obtain ⟨span, _, aligned⟩ := h.header
  exact ⟨⟨aligned, by simpa using span.field 0 8 (by decide)⟩,
    Spend.rvSlot span aligned (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.GetOp
