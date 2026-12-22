import BtcLean.Impl.ISA.Spend.DerEffect

/-!
  # Framing the exceptional signature path

  A conversion also writes one fresh 24-byte object. A pure stack
  frame would exclude that write and would lose the object needed
  later by errors.As.

  Checked claims:
  * Outside both the stack and the box, the caller keeps every read.
  * Increasing the stack bound and composing stack writes preserve
    this guarantee.
  * A disjoint stack write retains all three boxed fields.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open RV64.EngineWitness (window)
open Scan (Framed)
open DerFailure (stackSize)

variable {m heap out : Memory} {limit next slot x code ptr len : Word} {width n : Nat}

/-- The callee may use the stack below the limit and the 24-byte box. -/
def DerFrame (m heap : Memory) (limit : Word) : Prop :=
  ∀ x n, DisjointRead 0x7000 (stackSize limit) x n → DisjointRead (window 5) 24 x n →
    readLE heap x n = readLE m x n

/-- Widening the reserved stack range keeps all remaining reads. -/
theorem DerFrame.extend (frame : DerFrame m heap limit)
    (bound : stackSize limit ≤ stackSize next) : DerFrame m heap next :=
  fun x n gap => frame x n fun i hi => bound.trans (gap i hi)

/-- Two changes using the same reserve preserve the same reads. -/
theorem DerFrame.trans (before : DerFrame m heap limit) (after : DerFrame heap out limit) :
    DerFrame m out limit := fun x n stack box =>
  (after x n stack box).trans (before x n stack box)

/-- A read outside the stack misses each slot inside its bounds. -/
theorem DerFrame.slotGap (gap : DisjointRead 0x7000 (stackSize limit) x n)
    (addr : 0x7000 + BitVec.ofNat 64 (stackSize slot) = slot)
    (fit : stackSize slot + width ≤ stackSize limit) :
    DisjointRead slot width x n := by
  have clear := gap.storeField (stackSize slot) width fit
  rw [addr] at clear
  exact clear

/-- One stack change establishes the frame if it fits under the limit. -/
theorem DerFrame.stack (write : Framed m heap slot width)
    (addr : 0x7000 + BitVec.ofNat 64 (stackSize slot) = slot)
    (fit : stackSize slot + width ≤ stackSize limit) :
    DerFrame m heap limit := fun x n gap _ =>
  write x n (DerFrame.slotGap gap addr fit)

/-- A disjoint stack write leaves each word of the error unchanged. -/
theorem ErrorAt.after (fields : ErrorAt m x code ptr len) (frame : Framed m heap slot width)
    (gap : DisjointRead slot width x 24) : ErrorAt heap x code ptr len := by
  refine ⟨(frame _ _ ?_).trans fields.1, (frame _ _ ?_).trans fields.2.1,
    (frame _ _ ?_).trans fields.2.2⟩
  · simpa using gap.field 0 8 (by decide)
  · exact gap.field 8 8 (by decide)
  exact gap.field 16 8 (by decide)

end BtcLean.Impl.ISA.Spend
