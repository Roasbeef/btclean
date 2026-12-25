import BtcLean.Impl.ISA.X86.InterpreterNumberThrow
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode

/-!
  # Opcodes that end with a number that is too long on x86-64

  `StackRuns` leaves out the result `invalidNumber` of the reference. This
  module has the statement for that result. It needs the assumption about
  the C++ exception runtime.

  Core's constructor of a number throws the exception, and the catch block
  of EvalScript stores the status 1. Each handler that reads a number has
  its own proof of `StackThrows`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (Context ExecState Opcode SpendContext)
open BtcLean.Secp256k1 (Point)

/-- If the reference ends with `invalidNumber` at the opcode `op`, then the
handler leads to the common exit with the status 1. The three requests for
storage are the exception object, the string and the text in the object. -/
def StackThrows (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
    {base start : Memory} {fs : Word} {E : EvalCall} {table tx cache : Word} {ctx : SpendContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {old : Word} {room : Nat} {data : List UInt8}
    {out : Word} {cap : Nat} {rows : List StackRow} {next : Nat} {s : ExecState} {u : State}
    {post : State → Prop},
    Throwing p H F lib S base →
    EvalAround p H lib S base start fs E table tx cache ctx c encode pair →
    AtStack H S base start fs E mine (k + 3) op old room data out cap rows s u →
    Script.Interpreter.execute c data next (Opcode.ofByte op) s = .error .invalidNumber →
    Failing p H lib post S base start fs E mine k 1 → Served p lib post u

end BtcLean.Impl.ISA.X86.Interpreter
