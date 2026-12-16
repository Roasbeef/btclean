import BtcLean.Impl.ISA.X86.EvalLegacySlots

/-!
  # The common x86-64 SignatureHash epilogue

  Both legacy results use the same guard comparison and restore
  the same six registers. The hidden result pointer is reloaded
  from the local slot before returning to the checker.

  Checked claims:
  * Matching guard words lead to the linked sequence of POPs and RET.
  * The saved words, result pointer and return address determine the
    restored machine state.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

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

/-- The actual guard test and six pops return the result pointer
through RAX and restore the caller's nonvolatile registers. -/
theorem leave (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 800)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 728) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 792) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 1107, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 792) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 800 ∧
      t.regs 0 = readLE m (sp + 48) 8 ∧ t.regs 3 = readLE m (sp + 744) 8 ∧
      t.regs 5 = readLE m (sp + 752) 8 ∧ t.regs 12 = readLE m (sp + 760) 8 ∧
      t.regs 13 = readLE m (sp + 768) 8 ∧ t.regs 14 = readLE m (sp + 776) 8 ∧
      t.regs 15 = readLE m (sp + 784) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64SignatureHash.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd]
  iterate 8 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
