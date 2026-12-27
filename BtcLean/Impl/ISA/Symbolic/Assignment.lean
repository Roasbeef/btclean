import BtcLean.Impl.ISA.Symbolic.Expr
import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # Concrete values for a symbolic state

  A symbolic state describes many machine states. An assignment selects one of
  them. It gives a value to each free word and to each base address. Base 0
  is the address 0, so an offset from it is a constant.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word)

/-- Values for the free words and the base addresses. -/
structure Assignment where
  /-- The free words, such as the words of a message. -/
  free : Nat → BitVec 32
  /-- The base addresses. -/
  base : Nat → Word
  /-- Base 0 is the address 0. -/
  origin : base 0 = 0

/-- The value of an expression for a table and an assignment. -/
def Assignment.den (A : Assignment) (t : Table) (e : Expr) : BitVec 32 := e.den (t.value A.free)

end BtcLean.Impl.ISA.Symbolic
