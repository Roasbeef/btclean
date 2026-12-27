import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The frame of a Go routine and an earlier memory

  The caller of a routine states its facts about the memory before the call.
  The routine calls other functions later. The inputs still have their values
  then.

  Checked claims:
  * The inputs of a frame may be compared with each memory in which they have
    the same values.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend

/-- The inputs of a frame may be compared with an earlier memory in which they
have the same values. -/
theorem GoFrame.earlier {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word}
    {I : Word → Prop} {start m heap : Memory} (f : GoFrame p H a g I m heap)
    (same : ∀ x, I x → m x = start x) : GoFrame p H a g I start heap :=
  { f with
    bound := by
      rw [← TxRead.Spans.keep same f.guard.2.2]
      exact f.bound
    mark := by
      rw [← TxRead.Spans.keep same f.guard.2.2]
      exact f.mark
    same := fun x mem => (f.same x mem).trans (same x mem) }

end BtcLean.Impl.ISA
