import BtcLean.Impl.ISA.X86.EvalSignatureGrow
import BtcLean.Impl.ISA.X86.EvalInsertSave

/-!
  # Saving the first direct-to-indirect growth frame

  The call into prevector change_capacity saves the old R12, RBP and
  RBX beneath the actual builder link. It reserves two further words
  for the local frame before reading the direct size field.

  Checked claims:
  * The first three stack writes and the 16-byte reservation reach
    the size load with the script and capacity still in registers.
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

/-- The three pushed words are the original R12, RBP and RBX. -/
def resizeSaves (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 32) (r 12)) (sp + 24) (r 5))
    (sp + 16) (r 3)

/-- The checked prologue saves three registers below the caller's
link and retains both arguments for the storage tests. -/
theorem resizeSave (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (top : r 4 = sp + 40) (write : UserSpan p.writable sp 40) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 15 ∧ t.fsBase = fs ∧ t.mem = resizeSaves m sp r ∧
      t.regs 4 = sp ∧ t.regs 3 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 12) (safe.storeField 32 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 5) (safe.storeField 24 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 3) (safe.storeField 16 8 (by decide))
  x86_block s2 15
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 15 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
