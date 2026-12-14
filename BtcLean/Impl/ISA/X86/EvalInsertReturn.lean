import BtcLean.Impl.ISA.X86.EvalInsertMove

/-!
  # The checked return from inline prevector insertion

  The check of FS+40 uses the word saved below the five registers.
  The epilogue restores the caller registers and reads its own link.

  Checked claims:
  * The linked check succeeds with matching stack and TLS words.
  * RET restores the saved registers and the builder stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

/-- The linked epilogue verifies the canary, pops all saved words
and returns to the address in the caller's slot. -/
theorem finish (code : Mapped base coreAMD64PrevectorInsert m)
    (ex : UserSpan p.executable base coreAMD64PrevectorInsert.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 64)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 56) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 85, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 56) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 64 ∧
      t.regs 3 = readLE m (sp + 16) 8 ∧ t.regs 5 = readLE m (sp + 24) 8 ∧
      t.regs 12 = readLE m (sp + 32) 8 ∧ t.regs 13 = readLE m (sp + 40) 8 ∧
      t.regs 14 = readLE m (sp + 48) 8 ∧ t.regs 15 = r 15 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64PrevectorInsert.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 6 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
