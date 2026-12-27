import BtcLean.Impl.ISA.CoreTimelockImages
import BtcLean.Impl.ISA.RV64.CoreEvalLinked

/-!
  # Core's two timelock functions on RV64

  OP_CHECKLOCKTIMEVERIFY calls CheckLockTime and OP_CHECKSEQUENCEVERIFY
  calls CheckSequence. Both are methods of the signature checker.

  Checked claims:
  * Both functions stay mapped during the work of a handler, because
    writable ranges and storage never overlap executable code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreSpend (Data Session writeApart)

/-- The two timelock opcodes. -/
inductive Timelock where
  /-- OP_CHECKLOCKTIMEVERIFY. -/
  | lockTime
  /-- OP_CHECKSEQUENCEVERIFY. -/
  | sequence

/-- The linked address of the function. -/
def Timelock.base : Timelock → Word
  | .lockTime => coreRV64CheckLockTimeBase
  | .sequence => coreRV64CheckSequenceBase

/-- Its machine code. -/
def Timelock.image : Timelock → Array (BitVec 8)
  | .lockTime => coreRV64CheckLockTime
  | .sequence => coreRV64CheckSequence

/-- Both functions are mapped and executable. -/
def TimelockCode (p : Permissions) (m : Memory) : Prop :=
  ∀ c : Timelock, Mapped c.base c.image m ∧ TextAccess p c.base c.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Stores to writable ranges preserve the functions. -/
theorem TimelockCode.changes (h : TimelockCode p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : TimelockCode p heap := fun c =>
  ⟨keep.mapped (fun r mem => writeApart (own r mem) (h c).2.2) (h c).1, (h c).2⟩

/-- The functions are mapped at every point of a handler's work. -/
theorem TimelockCode.work (h : TimelockCode p base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : TimelockCode p m := fun c =>
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h c).2.2.2 i lt) (H.usable _ _ free).2)
    (fun _ mem => writeApart (List.mem_singleton.mp mem ▸ ses.write) (h c).2.2) (h c).1, (h c).2⟩

end BtcLean.Impl.ISA.RV64.CoreEval
