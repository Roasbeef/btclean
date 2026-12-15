import BtcLean.Impl.ISA.X86.EvalDeletionClear

/-!
  # Starting the deletion copy loop

  The linked routine keeps the output size in a spill as well
  as in the output object. Its first iteration copies an empty
  range before comparing at the first opcode.

  Checked claims:
  * The checked initialization sets the spilled size to zero.
  * Both input pointers, the output pointer and zero removal count
    reach the copy loop at +149.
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

/-- The helper spills the initial size and the current storage pointer. -/
def loopMemory (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 8) 0) (sp + 24) (sp + 80)

/-- The zero size selects the direct result and the initial empty
input slice, with R13 counting no deletions so far. -/
theorem loopEntry (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (rsp : r 4 = sp) (start : r 12 = script)
    (write : UserSpan p.writable sp 184) (read : UserSpan p.readable (sp + 8) 4) :
    CheckedArrives p ⟨base + 112, r, f, m, fs⟩ (fun t =>
      t.pc = base + 149 ∧ t.fsBase = fs ∧ t.mem = loopMemory m sp ∧
      t.regs 4 = sp ∧ t.regs 3 = script ∧ t.regs 6 = 0 ∧ t.regs 13 = 0 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [rsp, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 4 0 (safe.storeField 8 4 (by decide))
  x86_block a
  simp only [rsp, zeroAdd, start]
  erw [Btcd.RiscV.readLE_store32 m (sp + 8) 0]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 (sp + 80) (safe.storeField 24 8 (by decide))
  x86_block b
  exact ⟨(ex.2 149 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rsp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Deletion
