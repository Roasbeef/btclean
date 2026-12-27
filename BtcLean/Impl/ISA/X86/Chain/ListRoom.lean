import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The frame of btcd's Block.Transactions on x86-64

  The method has a frame of 88 bytes with the return address of the next callee. Its
  caller has a place for the argument above the return address of the method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The storage of the method and the facts about its caller. The method was entered
with the registers `u` and the memory `start`. The block is at `a`. -/
structure ListRoom (G : Program) (u : Nat → Word) (start : Memory) (a : Word) : Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551528#64, 88)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551528#64).toNat + 8 ≤ G.top
  /-- The place of the argument. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8)
  /-- The place of the slice and of the flag. -/
  cells : Owned (reads G.p) (writes G.p) 8 (a + 72#64, 32)
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is on the stack. -/
  high : (u 4).toNat ≤ G.top
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551528#64, 88)
    [(u 4 + 8#64, 8), (a + 72#64, 32), (u 4, 8)]
  /-- The return address does not. -/
  link_away : Away (u 4, 8) [(u 4 + 8#64, 8), (a + 72#64, 32)]
  /-- The place of the argument does not meet the block. -/
  spill_away : Apart (u 4 + 8#64, 8) (a + 72#64, 32)

end BtcLean.Impl.ISA.X86.Chain
