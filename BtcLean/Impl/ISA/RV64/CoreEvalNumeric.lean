import BtcLean.Impl.ISA.CoreNumberTables
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreEvalWord

/-!
  # What the arithmetic opcodes need from the program on RV64

  The arithmetic opcodes write a result with `CScriptNum::serialize` and move
  it onto the script stack. They select their operation with two further jump
  tables, and they compare with the static numbers zero and one.

  Checked claims:
  * Both functions and both tables are still in place at every point of a
    handler's work.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreSpend (Data Session writeApart)

/-- The function that writes a number as bytes is mapped and executable. -/
def WriterLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreRV64ScriptNumBase coreRV64ScriptNum m ∧
    TextAccess p coreRV64ScriptNumBase coreRV64ScriptNum.size

/-- So is the function that moves a byte vector onto the script stack. -/
def MoveLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreRV64StackMoveBase coreRV64StackMove m ∧
    TextAccess p coreRV64StackMoveBase coreRV64StackMove.size

/-- The functions and the data behind the arithmetic opcodes. -/
structure Numeric (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- CScriptNum::serialize. -/
  serialize : WriterLinked p base
  /-- The function that moves a byte vector onto the script stack. -/
  move : MoveLinked p base
  /-- The jump tables of the unary and of the binary opcodes. -/
  table : Mapped coreRV64NumberDispatchBase coreRV64NumberDispatch base
  /-- They can be read. -/
  tableRead : Span p.readable coreRV64NumberDispatchBase 104
  /-- They are in use. -/
  tableOwned : H.Owned base coreRV64NumberDispatchBase coreRV64NumberDispatch.size
  /-- They are not on the stack. -/
  tableAway : Apart S (coreRV64NumberDispatchBase, coreRV64NumberDispatch.size)
  /-- The static number zero has been built. -/
  zero : StaticWord p H S base coreRV64NumberZero 8 0
  /-- So has the static number one. -/
  one : StaticWord p H S base coreRV64NumberOne 8 1

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell a : Word} {mine : List (Word × Nat)} {k : Nat}

/-- An image in the program's code keeps its bytes. -/
private theorem code_kept {code : Array (BitVec 8)}
    (h : Mapped a code base ∧ TextAccess p a code.size) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : Mapped a code m ∧ TextAccess p a code.size :=
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2.2 i lt) (H.usable _ _ free).2)
    (fun _ mem => List.mem_singleton.mp mem ▸ writeApart ses.write h.2.2) h.1, h.2⟩

/-- The writer is in place at every point of a handler's work. -/
theorem Numeric.writer (h : Numeric p H S base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : WriterLinked p m := code_kept h.serialize ses work

/-- So is the function that moves a vector. -/
theorem Numeric.mover (h : Numeric p H S base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : MoveLinked p m := code_kept h.move ses work

/-- So are the jump tables. -/
theorem Numeric.dispatch (h : Numeric p H S base) (work : HeapWork H S base m mine k) :
    Mapped coreRV64NumberDispatchBase coreRV64NumberDispatch m :=
  work.keeps.mapped h.tableOwned (Clear.apart (List.forall_mem_singleton.mpr h.tableAway)) h.table

end BtcLean.Impl.ISA.RV64.CoreEval
