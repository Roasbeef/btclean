import BtcLean.Impl.ISA.X86.EvalRowWriterSave

/-!
  # Returning from the linked output writer

  Both the empty and nonempty script paths reach the guard check
  at +78. The helper recovers the output index and the offset from
  the stack before returning.

  Checked claims:
  * The checked return restores both saved words and retires the actual link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.RowWriter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The actual guard check and two pops reach the return address supplied
by the caller and restore the callee-saved registers. -/
theorem leave (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 48)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 40) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 78, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 40) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 48 ∧
      t.regs 3 = readLE m (sp + 24) 8 ∧ t.regs 5 = readLE m (sp + 32) 8 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64OutputWriter.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
