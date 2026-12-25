import BtcLean.Impl.ISA.HeapPart
import BtcLean.Impl.ISA.RV64.CoreStackFrame

/-!
  # A call that uses only a part of the stack on RV64

  Checked claims:
  * The storage functions and the stack guard are there for such a call.
  * Its frame is the whole of its stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T : Word × Nat}
  {base m : Memory} {cell sp : Word} {mine : List (Word × Nat)} {k depth size : Nat}

/-- The callee has the same surroundings. -/
theorem Session.part (h : Session p H lib S base cell) (work : HeapWork H S base m mine k)
    (part : Part T S) : Session p H lib T m cell where
  cover := h.cover
  linked := h.code work
  read := (h.stack part).1
  write := (h.stack part).2
  slotRead := h.slotRead
  slotValue := h.slot work
  slotOwned := work.keeps.owned h.slotOwned (.single h.slotAway.reads)
  slotAway := h.slotAway.mono part
  tls := h.tls
  guard := work.keeps.owned h.guard (.single h.away.reads)
  away := h.away.mono part
  last := h.last

/-- A frame can be the whole stack. -/
theorem StackFrame.whole (h : StackFrame S depth size sp) :
    StackFrame (sp - BitVec.ofNat 64 depth, depth + size) depth size sp :=
  ⟨h.aligned, .refl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
