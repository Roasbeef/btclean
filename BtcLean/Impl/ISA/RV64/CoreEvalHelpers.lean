import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.CoreVectorCopyImage
import BtcLean.Impl.ISA.RV64.CoreEvalLinked

/-!
  # Helper functions of the opcode handlers on RV64

  The numeric opcodes read a stack element as a number. Several handlers
  push a copy of a byte vector. OP_TUCK copies a byte vector in its frame. The
  compiler made one function of each. RV64 checks a stack index inline, so
  there is no helper for that as on x86-64.

  Checked claims:
  * The helpers stay mapped during the work of a handler, because writable
    ranges and storage never overlap executable code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreSpend (Data Session writeApart)

/-- The helper functions. -/
inductive Helper where
  /-- The constructor of CScriptNum from a byte vector. -/
  | number
  /-- The push of a copy of a byte vector. -/
  | push
  /-- The copy constructor of a byte vector. -/
  | copy

/-- The linked address of a helper. -/
def Helper.base : Helper → Word
  | .number => coreRV64ReadNumberBase
  | .push => coreRV64StackPushBase
  | .copy => coreRV64VectorCopyBase

/-- Its machine code. -/
def Helper.image : Helper → Array (BitVec 8)
  | .number => coreRV64ReadNumber
  | .push => coreRV64StackPush
  | .copy => coreRV64VectorCopy

/-- All helpers are mapped and executable. -/
def StackHelpers (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Helper, Mapped k.base k.image m ∧ TextAccess p k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the helpers. -/
theorem StackHelpers.keeps (h : StackHelpers p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : StackHelpers p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2.2 i lt) (H.usable _ _ free).2)
    (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the helpers. -/
theorem StackHelpers.changes (h : StackHelpers p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : StackHelpers p heap := fun k =>
  ⟨keep.mapped (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- The helpers are mapped at every point of a handler's work. -/
theorem StackHelpers.work (h : StackHelpers p base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : StackHelpers p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.RV64.CoreEval
