import BtcLean.Impl.ISA.X86.CheckSigGrowEnter
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The live registers of prevector::insert on x86-64

  The function keeps its arguments in callee-saved registers.

  Checked claims:
  * The object, the position and the source address are live.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of prevector::insert. -/
abbrev insert : Word := coreAMD64PrevectorInsertBase

/-- The capacity requested for `n` bytes. -/
def slack (n : Nat) : Nat := n / 2 + n

/-- The words that the epilogue reads. -/
def insertSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8, guard), (16, g 3), (24, g 5), (32, g 12), (40, g 13), (48, g 14), (56, back)]

/-- The registers at the insertion of a byte from `src`. -/
structure InsertLive (r g : Nat → Word) (obj src : Word) (n : Nat) : Prop where
  /-- RBX: the position. -/
  index : r 3 = word n
  /-- RBP: the object. -/
  obj : r 5 = obj
  /-- R14: the address of the new byte. -/
  src : r 14 = src
  /-- R15 is not used. -/
  rest : r 15 = g 15

end BtcLean.Impl.ISA.X86.CheckSig
