import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.RV64.CoreEvalStorage

/-!
  # The entry of EvalScript on RV64

  This names what a caller of EvalScript has to provide.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open CoreSpend
open CoreSha (saved)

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
  /-- The version is one of the two for ECDSA. -/
  old : E.version = 0 ∨ E.version = 1
  /-- The execution data is aligned. -/
  execEven : exec.toNat % 8 = 0
  /-- It lies on the shared stack. -/
  execInside : Part (exec, 40) S
  /-- It is not in the frame. -/
  execApart : Apart E.range (exec, 40)
  /-- It is not in the header of the script stack. -/
  execVec : Apart (exec, 40) (E.vec, 24)
  /-- The local variables keep its address. -/
  execAt : E.exec = exec
  /-- The reader starts at the first byte. -/
  cursor : E.cursor = E.data
  /-- The caller lets the function change these blocks. -/
  blocks : ∀ b ∈ (exec, 40) :: stackBlocks out cap rows, b ∈ E.blocks
  /-- The script stack. -/
  stack : StackVector u.mem E.vec out cap rows
  /-- Its headers are aligned. -/
  even : out.toNat % 8 = 0
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k

end BtcLean.Impl.ISA.RV64.CoreEval
