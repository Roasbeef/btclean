import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.SanityCall

/-!
  # The storage of btcd's ValidateWitnessCommitment on x86-64

  The function has a frame of 312 bytes with the return address of the next callee. Its
  argument lies above the return address of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (boxCells)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges that the function uses. -/
abbrev witnessRanges (a : Word) : List (Word × Nat) :=
  [(a + 18446744073709551304#64, 312), (a + 8#64, 8)]

/-- The storage of the function and the facts about its caller. -/
structure WitnessRoom (G : Program) (c : SanityCall) : Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (c.u 4 + 18446744073709551304#64, 312)
  /-- The place of the argument. -/
  args : Owned (reads G.p) (writes G.p) 8 (c.u 4 + 8#64, 8)
  /-- The frame is on the stack. -/
  below : (c.u 4 + 18446744073709551304#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (c.u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE c.start (c.u 4) 8)
  /-- The goroutine. -/
  thread : c.u 14 = G.thread
  /-- The zero register. -/
  zero : c.u 46 = 0#64 ∧ c.u 47 = 0#64
  /-- The caches do not meet the return address. -/
  cells_away : Away (c.u 4, 8) (boxCells c.bs)

end BtcLean.Impl.ISA.X86.Chain
