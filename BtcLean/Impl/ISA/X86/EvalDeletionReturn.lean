import BtcLean.Impl.ISA.X86.EvalDeletionResult
import BtcLean.Impl.ISA.X86.EvalSignatureReturn

/-!
  # Returning the actual deletion count

  The count is a 32-bit integer. The epilogue copies R13D into
  EAX before restoring all six saved words and consuming the
  original return address.

  Checked claims:
  * The checked guard comparison protects the linked return.
  * Zero and one survive the count conversion exactly.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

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

/-- With matching guards, the linked routine restores its six saved
registers and returns the count to the original caller. -/
theorem returnCount (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 192)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 120) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 184) 8).toNat < 2 ^ 47)
    (count : r 13 = word n) (bound : n ≤ 1) :
    Returns p ⟨base + 1095, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 184) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 192 ∧
      t.regs 0 = word n ∧ t.regs 3 = readLE m (sp + 136) 8 ∧
      t.regs 5 = readLE m (sp + 144) 8 ∧ t.regs 12 = readLE m (sp + 152) 8 ∧
      t.regs 13 = readLE m (sp + 160) 8 ∧ t.regs 14 = readLE m (sp + 168) 8 ∧
      t.regs 15 = readLE m (sp + 176) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64FindAndDelete.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd, count, (Spend.signatureWord (show n ≤ 784 by omega)).1]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
