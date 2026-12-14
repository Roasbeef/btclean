import BtcLean.Impl.ISA.X86.EvalNopCount
import BtcLean.Impl.ISA.X86.BtReg

/-!
  # The x86-64 OP_EQUALVERIFY mask check

  The charged opcode is in the mask range. BT selects bit ten
  from the immediate mask and SETB feeds that bit to the branch.

  Checked claims:
  * The actual mask admits OP_EQUALVERIFY in an active branch,
    retaining the charge, stack pointer and script for dispatch.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

/-- The checked opcode mask and active-branch test take opcode
136 from +589 to the linked dispatch table at +1094. -/
theorem mask (image : Mapped base body m) (ex : UserSpan p.executable base body.size)
    (bp : r 5 = sp + 1840) (opcode : r 6 = 136)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (access : UserSpan p.readable sp 1848) :
    CheckedArrives p ⟨base + 589, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 ∧ t.regs 6 = 136 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  x86_block image
  simp only [opcode, zeroAdd]
  rw [ite_eq_right (by decide)]
  x86_block image
  have bit : (r 14 &&& ~~~255 ||| 1).truncate 8 = 1 := by bv_decide
  rw [bit, ite_eq_right (by decide)]
  x86_block image
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [active, ite_eq_left (by decide)]
  exact ⟨(ex.2 1094 (by decide +kernel)).1, _, .refl, rfl, opcode, rfl, rfl, rfl, bp, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
