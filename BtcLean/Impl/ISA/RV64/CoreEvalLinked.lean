import BtcLean.Impl.ISA.RV64.CoreEvalCode
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # The interpreter's code stays mapped

  The functions of the interpreter are mapped and executable. No
  executable byte is writable, so storage calls and stores cannot change
  them.

  Checked claims:
  * Checked instructions preserve the code.
  * The code is still mapped as long as a routine changes only its own
    storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSpend (Data Session writeApart)

/-- All functions of the interpreter are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ TextAccess p k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2.2 i lt) (H.usable _ _ free).2)
    (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Checked instructions preserve the code. -/
theorem Linked.trace {s t : State} (h : Linked p s.mem) (path : CheckedTrace p s t) :
    Linked p t.mem := fun k => ⟨path.mapped (h k).1 (h k).2.2, (h k).2⟩

/-- The code is mapped at every point of a routine's work. -/
theorem Linked.work (h : Linked p base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : Linked p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.RV64.CoreEval
