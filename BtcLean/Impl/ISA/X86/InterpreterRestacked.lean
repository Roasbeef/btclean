import BtcLean.Impl.ISA.X86.InterpreterBodySite
import BtcLean.Impl.ISA.X86.InterpreterPushFit

/-!
  # The registers at the size check on x86-64

  A handler that changes the stack leaves the number of elements and the
  two ends of the alternative stack in registers.

  Checked claims:
  * `Restacked.checking`: with the stack of the reference, these registers let
    the interpreter loop go on.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The handler has moved the headers and reaches the size check. -/
structure Restacked (fs sp script altHi altLo : Word) (count : Nat) (t : State) : Prop where
  /-- The registers of the body. -/
  site : Site fs sp script 684 t
  /-- The end of the alternative stack. -/
  altHi : t.regs 13 = altHi
  /-- Its start. -/
  altLo : t.regs 15 = altLo
  /-- The number of elements. -/
  count : t.regs 2 = word count

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap count : Nat} {last : List UInt8} {rows : List StackRow} {post : State → Prop}
  {t : State}

/-- The loop goes on from here with the contents of the stack. -/
theorem Restacked.checking (h : Restacked fs E.sp E.script E.altLast E.altFirst count t)
    (size : rows.length = count) (df : t.directionFlag = false)
    (stage : Stage H S base start E mine k t.mem n old room last out cap rows [])
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post t :=
  next t old room last out cap rows (h.site.eval df) h.altHi h.altLo (size ▸ h.count) rfl stage

end BtcLean.Impl.ISA.X86.Interpreter
