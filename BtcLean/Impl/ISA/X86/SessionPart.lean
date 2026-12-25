import BtcLean.Impl.ISA.HeapPart
import BtcLean.Impl.ISA.X86.StackFrame

/-!
  # A call that uses only a part of the stack on x86-64

  Checked claims:
  * The storage functions and the stack guard are there for such a call.
  * Its frame is the whole of its stack.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T : Word × Nat}
  {base m : Memory} {fs sp : Word} {mine : List (Word × Nat)} {k depth size : Nat}

/-- The callee has the same surroundings. -/
theorem Session.part (h : Session p H lib S base fs) (work : HeapWork H S base m mine k)
    (part : Part T S) (small : T.2 < 2 ^ 47) : Session p H lib T m fs :=
  ⟨h.cover, h.code work, span_part h.read part small, span_part h.write part small, h.tls,
    work.keeps.owned h.guard (.single h.away.reads), h.away.mono part⟩

/-- A frame can be the whole stack. -/
theorem StackFrame.whole (h : StackFrame S depth size sp) :
    StackFrame (sp - BitVec.ofNat 64 depth, depth + size) depth size sp :=
  ⟨h.aligned, .refl⟩

end BtcLean.Impl.ISA.X86.CheckSig
