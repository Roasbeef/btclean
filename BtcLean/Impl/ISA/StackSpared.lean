import BtcLean.Impl.ISA.StackInput

/-!
  # The bytes that a routine with a stack area spares

  A routine changes its stack area, the runtime's records and unused memory.
  It leaves all other bytes in use alone. Such a byte need not be readable.
-/

namespace BtcLean.Impl.ISA.StackArea

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- A byte that every step of the routine leaves alone. -/
structure Spared (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) : Prop where
  /-- It lies outside the area. -/
  away : a.Off x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe a.sp m x

end BtcLean.Impl.ISA.StackArea
