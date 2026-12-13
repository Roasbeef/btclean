import BtcLean.Impl.ISA.X86.LogThree
import BtcLean.Impl.ISA.CursorBounds

/-!
  # The x86-64 processor cursor at a call site

  The reservation contract applies to all values of the caller's
  scratch registers. Its buffer facts depend only on the stack,
  goroutine, link and heap.

  Checked claims:
  * The private processor cursor cannot alias the protected receiver.
  * The recorded pointer identifies a cursor inside the original buffer.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter Private selected request)

variable {respond : State → Option State} {protect live : Word → Prop}
  {three : Bool} {machine p start limit sp g link fs : Word} {m out : Memory}

/-- At either stub the cursor is private. A return with the specified
increment has an in-range cursor for the protected pointer chain. -/
theorem Available.cursor
    (ready : Available three respond protect live machine p start limit m sp g link fs) :
    Private protect (p + 0x2550) 8 ∧
      (readLE out (p + 0x2550) 8 = selected three p start limit + request three →
        CursorAfter (fun a => Span protect a 8) m out g) := by
  let regs : Nat → Word := fun i => if i = 4 then sp - 8 else g
  have site := ready ⟨Barrier.entry three, regs, Flags.unknown, store64 m (sp - 8) link, fs⟩
    rfl rfl rfl rfl rfl
  refine ⟨site.area.cursor, ?_⟩
  intro cursor
  have next : CursorAfter (fun a => Span protect a 8) (store64 m (sp - 8) link) out g :=
    site.buffer.after site.valid.1 site.room cursor
  apply next.prepend
  exact fun _ h => ⟨h, (site.link.apart h).read_store _ _⟩

end BtcLean.Impl.ISA.X86.Next
