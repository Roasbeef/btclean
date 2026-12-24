import BtcLean.Impl.ISA.X86.VerifyStackSource

/-!
  # A payload request of the x86-64 copy loop

  Every nonempty item reaches the same allocation site, whichever way the
  loop was entered.

  Checked claims:
  * The request changes only the cleared header and the CALL slot.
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

variable {i n : Nat} {src : Word} {b c : State}

/-- The checked loop body at its payload allocation site. -/
structure Pending (i : Nat) (src : Word) (n : Nat) (b c : State) : Prop where
  /-- The loop advances from the previous call or comparison. -/
  path : CheckedTrace permissions b c
  /-- The pushed link and the operand identify the allocator call. -/
  call : CopyCall permissions coreAMD64VerifyScriptBase sp 1342 (word n) c
  /-- The thread, the frame and the status pointer survive. -/
  caller : c.fsBase = 0x6000 ∧ c.regs 5 = sp + 2624 ∧ c.regs 15 = registers 9
  /-- The source, destination and array pointers are in place. -/
  slots : c.regs 3 = src ∧ c.regs 13 = cell i ∧ c.regs 14 = backup
  /-- The callee-saved length controls the return path. -/
  size : c.regs 12 = word n
  /-- Only the current header and the CALL link were written. -/
  memory : c.mem = storeLE 8 (StackCopy.cleared b.mem (cell i)) (sp + 1864#64)
    (coreAMD64VerifyScriptBase + 1342)

/-- Clearing a header changes nothing else. -/
theorem cleared_frame (m : Memory) (dst : Word) :
    Scan.Framed m (StackCopy.cleared m dst) dst 24 := by
  unfold StackCopy.cleared
  iterate 3 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The pending request touches only the cleared header and the link word. -/
theorem Pending.kept (h : Pending i src n b c) : Kept i b.mem c.mem := by
  intro a k _ link gap
  rw [h.memory, link.read_store, cleared_frame _ _ _ _ gap]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
