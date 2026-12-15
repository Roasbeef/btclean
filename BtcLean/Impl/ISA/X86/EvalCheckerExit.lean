import BtcLean.Impl.ISA.X86.EvalCheckerOutput

/-!
  # EvalChecksig returns to the active interpreter

  After storing the false checker value, the helper checks whether
  the script object needs release. A direct object needs no free.
  The checked epilogue consumes the saved values and the guard.

  Checked claims:
  * A direct script count reaches the ordinary return at +605.
  * This return restores the caller frame and preserves RAX.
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

/-- The measured direct count bypasses the cleanup call and preserves
the output, the encoding result and the saved registers. -/
theorem localCode (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (read : UserSpan p.readable (sp + 76) 4)
    (count : readLE m (sp + 76) 4 = word n) (small : n ≤ 28) :
    CheckedArrives p ⟨base + 594, r, f, m, fs⟩ (fun t =>
      t.pc = base + 605 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  simp only [top, zeroAdd, count]
  refine ⟨read, ?_⟩
  rw [Barrier.above, ite_eq_right (by simp [word]; omega)]
  exact ⟨(ex.2 605 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The real RET checks TLS, restores the six saved registers
and returns the incoming RAX through the stacked link. -/
theorem leave (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 192)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 120) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 184) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 605, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 184) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 192 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = readLE m (sp + 136) 8 ∧
      t.regs 5 = readLE m (sp + 144) 8 ∧ t.regs 12 = readLE m (sp + 152) 8 ∧
      t.regs 13 = readLE m (sp + 160) 8 ∧ t.regs 14 = readLE m (sp + 168) 8 ∧
      t.regs 15 = readLE m (sp + 176) 8 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64EvalCheckSig.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
