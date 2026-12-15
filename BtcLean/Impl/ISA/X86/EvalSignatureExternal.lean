import BtcLean.Impl.ISA.X86.EvalSignatureShift

/-!
  # Selecting the relocated signature buffer

  The second representation test uses the size published by the
  capacity helper. The stored bias of 29 selects the external branch.

  Checked claims:
  * Removing the bias and subtracting the preserved width leaves
    an empty suffix and RBP points just past the relocated header.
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

/-- The builder reads the external pointer and subtracts the same
width as the unbiased count before its empty suffix shift. -/
theorem externalEnd
    (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (width : r 5 = word h) (old : r 13 = word h)
    (count : readLE m (script + 28) 4 = word (h + 29)) (buf : readLE m script 8 = data)
    (read : UserSpan p.readable script 32) (few : h ≤ 3) :
    CheckedArrives p ⟨base + 494, r, f, m, fs⟩ (fun t =>
      t.pc = base + 136 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 3 = script ∧ t.regs 5 = data + word h ∧
      t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 2 = 0) := by
  x86_block code
  simp only [dst, count, zeroAdd]
  refine ⟨read.field 28 4 (by decide), ?_⟩
  rw [Barrier.above, ite_eq_left (by simp [word]; omega)]
  x86_block code
  simp only [dst, width, old, buf, addZero, zeroAdd]
  refine ⟨by simpa using read.field 0 8 (by decide), (ex.2 136 (by decide +kernel)).1,
    _, .refl, rfl, rfl, rfl, rfl, dst,
    BitVec.add_comm _ _, rfl, rfl, rfl, ?_⟩
  interval_cases h <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Signature
