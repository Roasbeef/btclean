import BtcLean.Impl.ISA.RV64.LogThree
import BtcLean.Impl.ISA.CursorBounds

/-!
  # The RV64 processor cursor at a call site

  The reservation contract applies to all values of the caller's
  scratch registers. Its buffer facts depend only on the stack,
  goroutine, link and heap.

  Checked claims:
  * The private processor cursor cannot alias the protected receiver.
  * The recorded pointer identifies a cursor inside the original buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter Private selected request)

variable {respond : State → Option State} {protect live : Word → Prop}
  {three : Bool} {machine p start limit sp g link : Word} {m out : Memory}

/-- At either stub the cursor is private. A return with the specified
increment has an in-range cursor for the protected pointer chain. -/
theorem Available.cursor
    (ready : Available three respond protect live machine p start limit m sp g link) :
    Private protect (p + 0x2550) 8 ∧
      (readLE out (p + 0x2550) 8 = selected three p start limit + request three →
        CursorAfter (fun a => Span protect a 8) m out g) := by
  let regs : Nat → Word := fun i => if i = 2 then sp else if i = 1 then link else g
  have site := ready ⟨Barrier.entry three, regs, m⟩
    rfl rfl rfl rfl rfl
  refine ⟨site.area.cursor, ?_⟩
  intro cursor
  exact site.buffer.after site.valid.1 site.room cursor

end BtcLean.Impl.ISA.RV64.Next
