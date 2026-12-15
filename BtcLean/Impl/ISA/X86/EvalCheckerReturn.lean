import BtcLean.Impl.ISA.X86.EvalCheckerSize

/-!
  # Returning false on a malformed public key

  A rejected key reaches a common false-return block before any
  signature handling. The epilogue validates the canary and recovers
  all six incoming callee-saved words.

  Checked claims:
  * The false block supplies zero in RAX.
  * The physical RET restores the original stack pointer, checks
    the saved guard and returns to the link read from the stack.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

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

/-- The rejected case clears EAX and reaches the common epilogue
without changing the frame pointer or any memory. -/
theorem failure (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size) :
    CheckedArrives p ⟨base + 91, r, f, m, fs⟩ (fun t =>
      t.pc = base + 461 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 5 = r 5) := by
  x86_block code
  exact ⟨(ex.2 461 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl⟩

/-- With a matching guard the real epilogue restores the six saved
registers and the caller stack, and returns the existing RAX value. -/
theorem finish (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (read : UserSpan p.readable sp 224)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 152#64) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 216) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 461, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 216) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 224 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = readLE m (sp + 168) 8 ∧
      t.regs 12 = readLE m (sp + 176) 8 ∧ t.regs 13 = readLE m (sp + 184) 8 ∧
      t.regs 14 = readLE m (sp + 192) 8 ∧ t.regs 15 = readLE m (sp + 200) 8 ∧
      t.regs 5 = readLE m (sp + 208) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64CheckECDSASignature.size) := Need.some.mpr ex
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
