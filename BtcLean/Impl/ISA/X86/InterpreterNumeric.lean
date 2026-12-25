import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.X86.InterpreterLinked

/-!
  # What the arithmetic opcodes need from the program on x86-64

  The arithmetic opcodes write a result with `CScriptNum::serialize` and move
  it onto the script stack. They select their operation with two further jump
  tables, and they compare with the static numbers zero and one.

  Checked claims:
  * Both functions, both tables and both numbers are still in place at every
    point of a handler's work.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

/-- Data of the program at `a`. It can be read, it is in use and it is not on
the stack. -/
def ProgramData (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (a : Word)
    (n : Nat) : Prop :=
  UserSpan p.readable a n ∧ H.Owned base a n ∧ Apart S (a, n)

/-- The functions and the data behind the arithmetic opcodes. -/
structure Numeric (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- CScriptNum::serialize. -/
  serialize : Mapped coreAMD64ScriptNumBase coreAMD64ScriptNum base
  /-- It can be executed. -/
  serializeRun : UserSpan p.executable coreAMD64ScriptNumBase coreAMD64ScriptNum.size
  /-- The function that moves a byte vector onto the script stack. -/
  move : Mapped coreAMD64StackMoveBase coreAMD64StackMove base
  /-- It can be executed. -/
  moveRun : UserSpan p.executable coreAMD64StackMoveBase coreAMD64StackMove.size
  /-- The jump tables of the unary and of the binary opcodes. -/
  table : Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch base
  /-- They are data. -/
  tableData : ProgramData p H S base coreAMD64NumberDispatchBase coreAMD64NumberDispatch.size
  /-- The static number zero has been built. -/
  zero : readLE base coreAMD64NumberZero 8 = 0
  /-- It is data. -/
  zeroData : ProgramData p H S base coreAMD64NumberZero 8
  /-- The static number one has been built. -/
  one : readLE base coreAMD64NumberOne 8 = 1
  /-- It is data. -/
  oneData : ProgramData p H S base coreAMD64NumberOne 8

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs a : Word} {mine : List (Word × Nat)} {k n : Nat}

/-- A word of the program's data keeps its value. -/
theorem ProgramData.read (h : ProgramData p H S base a n) (work : HeapWork H S base m mine k) :
    readLE m a n = readLE base a n :=
  work.keeps.read h.2.1 (Clear.apart (r := (a, n)) (List.forall_mem_singleton.mpr h.2.2))

/-- An image in the program's code keeps its bytes. -/
private theorem code_kept {code : Array (BitVec 8)} (image : Mapped a code base)
    (run : UserSpan p.executable a code.size) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : Mapped a code m :=
  work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (run.2 i lt).2 (H.usable _ _ free).2.2)
    (fun _ mem => List.mem_singleton.mp mem ▸ ses.write.apart run) image

/-- The functions and the data are in place at every point of a handler's
work. -/
theorem Numeric.work (h : Numeric p H S base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) :
    Mapped coreAMD64ScriptNumBase coreAMD64ScriptNum m ∧
      Mapped coreAMD64StackMoveBase coreAMD64StackMove m ∧
      Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch m ∧
      readLE m coreAMD64NumberZero 8 = 0 ∧ readLE m coreAMD64NumberOne 8 = 1 :=
  ⟨code_kept h.serialize h.serializeRun ses work, code_kept h.move h.moveRun ses work,
    work.keeps.mapped h.tableData.2.1 (Clear.apart (List.forall_mem_singleton.mpr h.tableData.2.2))
      h.table, (h.zeroData.read work).trans h.zero, (h.oneData.read work).trans h.one⟩

end BtcLean.Impl.ISA.X86.Interpreter
