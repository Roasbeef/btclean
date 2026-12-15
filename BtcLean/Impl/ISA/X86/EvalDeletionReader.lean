import BtcLean.Impl.ISA.X86.EvalDeletionConsume
import BtcLean.Impl.ISA.X86.GetOpNull

/-!
  # Passing an inline locking script to GetScriptOp

  The output script is a separate object. Even after a match the
  caller supplies the original end pointer to the token reader,
  along with the iterator at +72 and opcode field at +68.

  Checked claims:
  * The direct count selects the 25-byte range.
  * The call pushes the real +425 link with a null payload vector.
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

open BtcLean.Impl.ISA.TokenizerImages

/-- The checked caller reloads the original script from the saved
reference, forms the end pointer and enters the linked null reader. -/
theorem readerCall (code : Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable coreAMD64FindAndDeleteBase coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (slot : readLE m (sp + 16) 8 = script)
    (count : readLE m (script + 28) 4 = 25)
    (read : UserSpan p.readable (sp + 16) 8) (len : UserSpan p.readable (script + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64FindAndDeleteBase + 377, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64GetOpBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64FindAndDeleteBase + 425) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = sp + 72 ∧ t.regs 2 = sp + 68 ∧
      t.regs 6 = script + 25 ∧ t.regs 1 = 0 ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → t.regs i = r i) := by
  x86_block code
  simp only [rsp, slot, count, zeroAdd, addZero]
  refine ⟨read, len, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [rsp, zeroAdd]
  refine ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Deletion
