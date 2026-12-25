import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.X86.InterpreterCallData
import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.StackFrame

/-!
  # What EvalScript expects from its caller on x86-64

  The script and its object are the caller's. The script stack and the
  status word lie on the shared stack, above the frame of EvalScript.

  Checked claims:
  * `EvalFixed.fits`: no version of the call has a script of more than 32768
    bytes.
  * `EvalFixed.short`: before tapscript the limit is 10000 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The facts that hold during the whole call. The memory `start` is the
one at the entry. -/
structure EvalFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) : Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base fs
  /-- The interpreter is mapped. -/
  linked : Linked p base
  /-- The frame. -/
  frame : StackFrame S 65760 1856 E.sp
  /-- The stack guard. -/
  guard : readLE base (fs + 40#64) 8 = E.guard
  /-- The caller is a user program. -/
  user : E.back.toNat < 2 ^ 47
  /-- The header of the script stack lies on the shared stack. -/
  inside : Part (E.vec, 24) S
  /-- It is not in the frame. -/
  apart : Apart E.range (E.vec, 24)
  /-- The status word lies on the shared stack. -/
  errInside : Part (E.err, 4) S
  /-- It is not in the frame. -/
  errApart : Apart E.range (E.err, 4)
  /-- It is not in the header of the script stack. -/
  errVec : Apart (E.vec, 24) (E.err, 4)
  /-- The status pointer is not null. -/
  errSome : E.err ≠ 0
  /-- The script object. -/
  object : Core.Storage start E.script E.data E.code.length
  /-- The object can be read. -/
  objectRead : UserSpan p.readable E.script 32
  /-- It is in use. -/
  objectOwned : H.Owned start E.script 32
  /-- The function does not change it. -/
  objectClear : ∀ r ∈ E.ranges, Apart r (E.script, 32)
  /-- The script can be read. -/
  read : UserSpan p.readable E.data E.code.length
  /-- It is in use. -/
  owned : H.Owned start E.data E.code.length
  /-- The function does not change it. -/
  clear : ∀ r ∈ E.ranges, Apart r (E.data, E.code.length)
  /-- Its contents. -/
  bytes : ShaReply.argument start E.data (word E.code.length) = E.code
  /-- A longer script is not run. -/
  small : E.code.length ≤ E.limit

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {E : EvalCall}

/-- The script fits in a block of storage. -/
theorem EvalFixed.fits (h : EvalFixed p H lib S base start fs E) : E.code.length ≤ 32768 :=
  h.small.trans E.limit_le

/-- Before tapscript the script is shorter. -/
theorem EvalFixed.short (h : EvalFixed p H lib S base start fs E) (old : E.version ≠ 3#64) :
    E.code.length ≤ 10000 :=
  EvalCall.limit_old old ▸ h.small

end BtcLean.Impl.ISA.X86.Interpreter
