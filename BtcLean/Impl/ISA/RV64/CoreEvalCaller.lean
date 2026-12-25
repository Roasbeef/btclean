import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreEvalWord
import BtcLean.Impl.ISA.RV64.CoreStackFrame

/-!
  # What EvalScript expects from its caller on RV64

  The script and its object are the caller's. The script stack and the
  status word lie on the shared stack, above the frame of EvalScript. The
  script may be longer than Core allows, because EvalScript checks this
  itself.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- The facts that hold during the whole call. The memory `start` is the
one at the entry. -/
structure EvalCaller (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) : Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base cell
  /-- The interpreter is mapped. -/
  linked : Linked p base
  /-- The frame. -/
  frame : StackFrame S 65776 1744 E.sp
  /-- The stack guard. -/
  guard : readLE base cell 8 = E.guard
  /-- The return address is even. -/
  even : E.back.toNat % 2 = 0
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
  /-- The header of the script stack is aligned. -/
  vecEven : E.vec.toNat % 8 = 0
  /-- So is the status word. -/
  errEven : E.err.toNat % 4 = 0
  /-- So is the script object. -/
  objectEven : E.script.toNat % 8 = 0
  /-- The script object. -/
  object : Core.Storage start E.script E.data E.code.length
  /-- The object can be read. -/
  objectRead : Span p.readable E.script 32
  /-- It is in use. -/
  objectOwned : H.Owned start E.script 32
  /-- The function does not change it. -/
  objectClear : ∀ r ∈ E.ranges, Apart r (E.script, 32)
  /-- The script can be read. -/
  read : Span p.readable E.data E.code.length
  /-- It is in use. -/
  owned : H.Owned start E.data E.code.length
  /-- The function does not change it. -/
  clear : ∀ r ∈ E.ranges, Apart r (E.data, E.code.length)
  /-- Its contents. -/
  bytes : ShaReply.argument start E.data (word E.code.length) = E.code
  /-- The length fits the size field of the script object. -/
  sized : E.code.length + 29 < 2 ^ 31
  /-- The constant for the length of a vector. -/
  third : StaticWord p H S base thirdAt 8 third
  /-- The constant for the distance between two headers. -/
  span : StaticWord p H S base spanAt 8 spanThird
  /-- The largest number of elements of the script stack. -/
  most : StaticWord p H S base mostAt 8 most

end BtcLean.Impl.ISA.RV64.CoreEval
