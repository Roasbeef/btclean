import BtcLean.Impl.ISA.StackUsed

/-!
  # The inputs of a routine with a stack area

  An input byte can be read, belongs to the caller and lies outside the stack
  area of the routine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace StackArea

/-- A byte that the routine reads, or must leave alone. -/
structure Input (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) :
    Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the area. -/
  away : a.Off x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe a.sp m x

end StackArea

end BtcLean.Impl.ISA
