import BtcLean.Impl.ISA.X86.EvalDeletionLimit

/-!
  # Preparing the linked comparison loop

  The signature pattern is nonempty. The equality test on its begin
  and end pointers must therefore select the branch that spills its
  size and loads both source cursors.

  Checked claims:
  * The spill changes one word at the stack base.
  * RAX, RDX and R11 select the pattern, end and original input.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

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

/-- A live pattern enters the comparison with its size saved for a
possible count update. All registers used by the reader stay live. -/
theorem compareStart (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (ptr : r 14 ≠ r 10) (store : UserSpan p.writable (r 4) 8) :
    CheckedArrives p ⟨base + 571, r, f, m, fs⟩ (fun t =>
      t.pc = base + 369 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (r 4) (r 7) ∧
      t.regs 0 = r 14 ∧ t.regs 2 = r 10 ∧ t.regs 11 = r 3 ∧
      ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 11 → t.regs i = r i) := by
  x86_block code
  x86_block code
  simp only [beq_iff_eq, ite_eq_right ptr]
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨store, ?_⟩
  have saved := code.afterStore 8 (r 7) (Payload.textAway store ex)
  x86_block saved
  refine ⟨(ex.2 369 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i a b c d
  simp [put, a, b, c, d]

end BtcLean.Impl.ISA.X86.Eval.Deletion
