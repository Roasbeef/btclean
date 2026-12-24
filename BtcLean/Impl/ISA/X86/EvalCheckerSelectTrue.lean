import BtcLean.Impl.ISA.X86.EvalCheckerSelect

/-!
  # Select the true result vector for CHECKSIG

  The output byte and occupied end are read from two distinct
  locations. The stack has room for the true value in slot zero.

  Checked claims:
  * The checked CMOVE selects the linked true vector at +13880.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {stack limit : Word}

/-- The nonzero signature bit selects the one-byte true vector for
the empty, allocated stack. -/
theorem selectTrue (mapped : Mapped base selectCode m)
    (site : base = coreAMD64EvalScriptBase + 13830)
    (ex : UserSpan p.executable base selectCode.size)
    (bp : r 5 = sp + 1840) (saved : r 14 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array array limit)
    (more : array ≠ limit)
    (bit : readLE m (sp + 178#64) 1 = 1)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 13880 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array ∧ t.regs 13 = coreAMD64TrueVector := by
  x86_block mapped
  subst base
  simp (config := { decide := true }) only [saved, bit, ite_true, ite_false,
    put_apply, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  erw [head.2.1, head.2.2]
  rw [ite_eq_right (by simpa using more)]
  refine ⟨read.field 8 8 (by decide), Spend.xSlot frame (by decide),
    trivial, trivial, Spend.xSlot frame (by decide), read.field 16 8 (by decide), ?_,
    _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl⟩
  exact (show (coreAMD64EvalScriptBase + 13880).toNat < 2 ^ 47 from by decide)

end BtcLean.Impl.ISA.X86.Eval.Checker
