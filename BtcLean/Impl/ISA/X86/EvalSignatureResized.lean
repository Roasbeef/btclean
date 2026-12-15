import BtcLean.Impl.ISA.X86.EvalSignaturePublish

/-!
  # Returning from prevector growth

  The guard sits below the saved RBX, RBP and R12. The high
  registers carry the insertion index, signature length and source
  end pointer across the checked return.

  Checked claims:
  * The linked epilogue checks the TLS guard, pops the three saves
    and returns to its actual caller.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The checked epilogue compares the saved guard and restores the
three spilled and three unmodified saved registers before returning. -/
theorem resizeReturn (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 48)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 40) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 50, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 40) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 48 ∧
      t.regs 3 = readLE m (sp + 16) 8 ∧ t.regs 5 = readLE m (sp + 24) 8 ∧
      t.regs 12 = readLE m (sp + 32) 8 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64PrevectorChange.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
