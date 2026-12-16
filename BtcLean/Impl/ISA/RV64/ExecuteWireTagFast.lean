import BtcLean.Impl.ISA.RV64.ExecuteWireTagAllocate

/-!
  # The linked RV64 fast encoder call

  Checked claims:
  * The allocated pointer is kept above the size field.
  * Both length registers and all four interface words come from the saved stack.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The encoder receives the allocated slice, the original byte order
and the UInt32 argument. Its return address follows the direct call. -/
theorem wireTagFast
    (mapped : Mapped btcdRV64BinaryWriteBase btcdRV64BinaryWrite m)
    (ex : TextAccess p btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (safe : DisjointRead sp 264 btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (read : Span p.readable sp 264) (write : Span p.writable sp 264)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64BinaryWriteBase + 98, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryFastBase ∧ t.regs 1 = btcdRV64BinaryWriteBase + 116 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = readLE m (sp + 88) 8 ∧ t.regs 12 = readLE m (sp + 88) 8 ∧
      t.regs 13 = readLE m (sp + 232) 8 ∧ t.regs 14 = readLE m (sp + 240) 8 ∧
      t.regs 15 = readLE m (sp + 248) 8 ∧ t.regs 16 = readLE m (sp + 256) 8 ∧
      t.mem = storeLE 8 m (sp + 200) (r 10)) := by
  rv_block mapped
  simp only [top, BitVec.reduceAdd, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  simp (disch := decide) only [top, BitVec.reduceAdd, DisjointRead.read_field]
  iterate 5
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
