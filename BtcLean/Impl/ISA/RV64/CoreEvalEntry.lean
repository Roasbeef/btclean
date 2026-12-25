import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.RV64.CoreEvalStorage

/-!
  # The entry of EvalScript on RV64

  This names what a caller of EvalScript has to provide, and what the
  prologue may change.

  Checked claims:
  * `EvalEntry.headInside`, `EvalEntry.headApart`: the first 40 bytes of the
    execution data are on the shared stack and not in the frame.
  * `execParts`: the prologue changes two fields of them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open CoreSpend
open CoreSha (saved)
open StackBlock (spots)

/-- A call of EvalScript. The caller owns the script stack. -/
structure EvalEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (E : EvalCall) (exec out : Word) (cap : Nat) (rows : List StackRow)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = evalEntry
  /-- The return address. -/
  link : u.regs 1 = E.back
  /-- The stack pointer. -/
  top : u.regs 2 = E.sp + 1744#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ saved, u.regs j = E.g j
  /-- The first argument is the script stack. -/
  vecArg : u.regs 10 = E.vec
  /-- The second argument is the script. -/
  scriptArg : u.regs 11 = E.script
  /-- The third argument is the flag word. -/
  flagsArg : u.regs 12 = E.flags
  /-- The fourth argument is the checker. -/
  checkerArg : u.regs 13 = E.checker
  /-- The fifth argument is the signature version. -/
  versionArg : u.regs 14 = E.version
  /-- The sixth argument is the execution data. -/
  execArg : u.regs 15 = exec
  /-- The seventh argument is the status pointer. -/
  errArg : u.regs 16 = E.err
  /-- The flag for minimal pushes is off. -/
  plain : E.flags &&& 64#64 = 0
  /-- The version is one of the three for scripts. -/
  versions : E.version = 0 ∨ E.version = 1 ∨ E.version = 3
  /-- The execution data is aligned. -/
  execEven : exec.toNat % 8 = 0
  /-- It lies on the shared stack. -/
  execInside : Part (exec, E.execSize) S
  /-- It is not in the frame. -/
  execApart : Apart E.range (exec, E.execSize)
  /-- It is not in the header of the script stack. -/
  execVec : Apart (exec, E.execSize) (E.vec, 24)
  /-- The local variables keep its address. -/
  execAt : E.exec = exec
  /-- The reader starts at the first byte. -/
  cursor : E.cursor = E.data
  /-- The caller lets the function change these blocks. -/
  blocks : ∀ b ∈ (exec, E.execSize) :: stackBlocks out cap rows, b ∈ E.blocks
  /-- The script stack. -/
  stack : StackVector u.mem E.vec out cap rows
  /-- Its headers are aligned. -/
  even : out.toNat % 8 = 0
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base : Memory} {E : EvalCall}
  {exec out : Word} {cap : Nat} {rows : List StackRow} {mine : List (Word × Nat)} {k : Nat}
  {u : State}

/-- What the prologue may change. -/
def entryRanges (E : EvalCall) (exec : Word) : List (Word × Nat) :=
  (E.err, 4) :: (exec + 33#64, 1) :: (exec + 36#64, 4) :: spots E.sp [(0#64, 1744)]

/-- The prologue uses only the first 40 bytes of the execution data. -/
theorem EvalEntry.headInside (entry : EvalEntry p H S base E exec out cap rows mine k u) :
    Part (exec, 40) S := (Part.head E.execSize_ge).trans entry.execInside

/-- They are not in the frame. -/
theorem EvalEntry.headApart (entry : EvalEntry p H S base E exec out cap rows mine k u) :
    Apart E.range (exec, 40) := entry.execApart.mono_right (Part.head E.execSize_ge)

/-- The two changed fields of the execution data. -/
theorem execParts {n : Nat} (size : 40 ≤ n) :
    Part (exec + 33#64, 1) (exec, n) ∧ Part (exec + 36#64, 4) (exec, n) :=
  ⟨(Part.at_ (s := (exec, 40)) 33#64 1 (by simp)).trans (Part.head size),
    (Part.at_ (s := (exec, 40)) 36#64 4 (by simp)).trans (Part.head size)⟩

end BtcLean.Impl.ISA.RV64.CoreEval
