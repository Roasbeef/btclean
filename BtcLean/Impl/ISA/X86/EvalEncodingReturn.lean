import BtcLean.Impl.ISA.X86.EvalDeletionResult
import BtcLean.Impl.ISA.X86.EvalEncodingFlags

/-!
  # Returning from CheckSignatureEncoding

  The successful block uses the saved stack guard and all six
  prologue stores before returning through the original link.

  Checked claims:
  * A matching guard gives the linked RET with one in EAX.
  * All saved registers and the caller's stack are restored.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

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

/-- The checked epilogue returns true and restores all six saved
registers, the stack pointer and the call site after checking TLS. -/
theorem signatureReturn (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (read : UserSpan p.readable sp 192)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 120#64) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 184) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 106, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 184) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 192 ∧
      t.regs 0 = 1 ∧ t.regs 3 = readLE m (sp + 136) 8 ∧
      t.regs 5 = readLE m (sp + 144) 8 ∧ t.regs 12 = readLE m (sp + 152) 8 ∧
      t.regs 13 = readLE m (sp + 160) 8 ∧ t.regs 14 = readLE m (sp + 168) 8 ∧
      t.regs 15 = readLE m (sp + 176) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64CheckSignatureEncoding.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Encoding
