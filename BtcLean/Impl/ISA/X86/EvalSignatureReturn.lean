import BtcLean.Impl.ISA.X86.EvalSignatureLoop

/-!
  # Returning the encoded signature script

  After the final byte, the builder verifies its thread canary,
  restores all six saved registers and returns the script address
  to the signature helper.

  Checked claims:
  * The epilogue consumes the real saved link and checks all seven pop reads.
  * RAX names the same script and memory stays unchanged.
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

/-- A matching saved canary and readable frame let the builder
return the encoded script address and restore all six saved words. -/
theorem returnPayload (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 80)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 72) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 194, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 72) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 80 ∧
      t.regs 0 = r 3 ∧ t.regs 3 = readLE m (sp + 24) 8 ∧
      t.regs 5 = readLE m (sp + 32) 8 ∧ t.regs 12 = readLE m (sp + 40) 8 ∧
      t.regs 13 = readLE m (sp + 48) 8 ∧ t.regs 14 = readLE m (sp + 56) 8 ∧
      t.regs 15 = readLE m (sp + 64) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64BuildSignatureScript.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
