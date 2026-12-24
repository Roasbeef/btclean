import BtcLean.Impl.ISA.X86.EvalCheckerExit
import BtcLean.Impl.ISA.X86.EvalCheckerPopKey
import BtcLean.Impl.ISA.X86.EvalConsensusRejected

/-!
  # A failed encoding result at CHECKSIG

  The returned zero in AL skips the public key call. The
  inline script count bypasses deallocation. At the interpreter
  link the original alternate stack is still empty.

  Checked claims:
  * A zero bit and an inline script count reach the checked helper epilogue.
  * The interpreter discards the arguments and restores both alternate stack words.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- The rejected signature goes to the helper epilogue with zero
in EAX and without accessing either input again. -/
theorem failEncoding (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (zero : r 0 = 0) (read : UserSpan p.readable (sp + 76) 4)
    (count : readLE m (sp + 76) 4 = word n) (small : n ≤ 28) :
    CheckedArrives p ⟨base + 662, r, f, m, fs⟩ (fun t =>
      t.pc = base + 605 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 0 = 0) := by
  x86_block code
  rw [zero, ite_eq_left (by decide)]
  x86_block code
  simp only [top, zeroAdd, count]
  refine ⟨read, ?_⟩
  rw [Barrier.above, ite_eq_right (by simp [word]; omega)]
  exact ⟨(ex.2 605 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl⟩

/-- The interpreter discards the four call arguments before taking
the failure branch. The saved frame pointer remains available. Only
the low byte of the result decides, and R14 keeps its low 32 bits. -/
theorem failReply (mapped : Mapped base Checker.keyCode m)
    (ex : UserSpan p.executable base Checker.keyCode.size)
    (site : base = coreAMD64EvalScriptBase + 13704)
    (top : r 4 = sp - 32) (bp : r 5 = sp + 1840) (zero : (r 0).truncate 8 = 0) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 14113 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 14 = ((r 0).truncate 32).zeroExtend 64) := by
  x86_block mapped
  rw [zero, ite_eq_left (by decide)]
  simp only [top, site, BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, bp, rfl⟩

/-- A zero result takes the failure branch and puts zero in R14. -/
theorem failCall (mapped : Mapped base Checker.keyCode m)
    (ex : UserSpan p.executable base Checker.keyCode.size)
    (site : base = coreAMD64EvalScriptBase + 13704)
    (top : r 4 = sp - 32) (bp : r 5 = sp + 1840) (zero : r 0 = 0) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 14113 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 14 = 0) := by
  have run := failReply (fs := fs) (f := f) mapped ex site top bp (by rw [zero]; rfl)
  rw [zero] at run
  exact run

private def altReload := isa_region coreAMD64EvalScript 14113 19

/-- The two alternate stack reads and jump to interpreter cleanup. -/
def reloadCode := altReload.val

/-- The load block comes from the actual +14113 location in EvalScript. -/
theorem reload_eq : reloadCode = region coreAMD64EvalScript 14113 19 := altReload.property

/-- The empty alternate stack puts zero in the two cursor registers
and preserves the failure bit in R14 at the common +1344 cleanup. -/
theorem failReload (mapped : Mapped base reloadCode m)
    (ex : UserSpan p.executable base reloadCode.size)
    (site : base = coreAMD64EvalScriptBase + 14113) (top : r 4 = sp)
    (bp : r 5 = sp + 1840) (zero : r 14 = 0)
    (read : UserSpan p.readable sp 1848)
    (first : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 1344 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 13 = 0 ∧ t.regs 14 = 0 ∧ t.regs 15 = 0) := by
  x86_block mapped
  simp only [bp, zeroAdd, site, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, first, last]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by dsimp only; decide,
    _, .refl, rfl, rfl, rfl, top, bp, rfl, zero, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
