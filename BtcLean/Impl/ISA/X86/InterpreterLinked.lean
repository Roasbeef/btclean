import BtcLean.Impl.ISA.X86.InterpreterCode
import BtcLean.Impl.ISA.X86.Session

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

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

/-- All functions of the interpreter are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2 i lt).2 (H.usable _ _ free).2.2)
    (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- Checked instructions preserve the code. -/
theorem Linked.trace {s t : State} (h : Linked p s.mem) (path : CheckedTrace p s t) :
    Linked p t.mem := fun k =>
  ⟨fun i lt => (path.frame (p.protectedCode _ ((h k).2.2 i lt).2)).trans ((h k).1 i lt), (h k).2⟩

/-- The code is mapped at every point of a routine's work. -/
theorem Linked.work (h : Linked p base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : Linked p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.X86.Interpreter
