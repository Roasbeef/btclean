import BtcLean.Impl.ISA.X86.VerifyStackSource

/-!
  # The images that the x86-64 copy loop runs

  The loop needs the verifier's code, the allocator stub and the resolved
  import of memmove. All three lie below the pool and above the stack.

  Checked claims:
  * The images survive every iteration and every write to the caller's frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

variable {m out : Memory} {i : Nat}

/-- The linked code and the import that the copy loop uses. -/
structure CopyCode (m : Memory) : Prop where
  /-- The verifier's own instructions are loaded. -/
  text : Mapped coreAMD64VerifyScriptBase verdictCode m
  /-- The allocator's stub is loaded. -/
  allocator : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew m
  /-- The import of memmove is resolved. -/
  library : Memmove.Resolved permissions 0 move m

/-- The verifier's code is executable. -/
theorem codeEx : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size :=
  executable (by decide) (by decide +kernel)

/-- The allocator's stub is executable. -/
theorem allocEx : UserSpan permissions.executable coreAMD64OperatorNewBase
    coreAMD64OperatorNew.size := executable (by decide) (by decide +kernel)

/-- No iteration changes an image. -/
theorem CopyCode.kept (h : CopyCode m) (legal : i < 1000) (keep : Kept i m out) :
    CopyCode out := by
  obtain ⟨stub, ex, read, jump, ok⟩ := h.library
  exact ⟨keep.mapped legal (by decide +kernel) (by decide) h.text,
    keep.mapped legal (by decide +kernel) (by decide) h.allocator,
    keep.mapped legal (by decide +kernel) (by decide) stub, ex, read,
    (keep.low legal (by decide) (separate (by decide) (by decide) (by decide))).trans jump, ok⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
