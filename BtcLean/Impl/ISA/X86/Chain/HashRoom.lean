import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The storage of btcd's Tx.Hash on x86-64

  The method has a frame, and it stores the new hash and the pointer to it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The storage of Tx.Hash with the stored bytes. The function was entered with the
registers `u` and the memory `start`. The structure btcutil.Tx is at `b`, the new hash at
`o` and the flag at `f`. -/
structure HashRoom (G : Program) (u : Nat → Word) (start : Memory) (b o f : Word) : Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551368#64, 248)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551368#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The argument. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8)
  /-- The hash. -/
  obj : Owned (reads G.p) (writes G.p) 8 (o, 32)
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551368#64, 248)
    [(u 4 + 8#64, 8), (u 4, 8), (b + 8#64, 8), (b + 24#64, 8)]
  /-- Nothing overwrites the return address. -/
  link_away : Away (u 4, 8) [(u 4 + 8#64, 8), (b + 8#64, 8)]
  /-- The argument does not. -/
  spill_away : Away (u 4 + 8#64, 8) [(b + 8#64, 8), (b + 24#64, 8)]
  /-- The hash does not. -/
  obj_away : Away (o, 32) [(u 4 + 18446744073709551368#64, 248), (u 4 + 8#64, 8), (u 4, 8),
    (b + 8#64, 8), (b + 24#64, 8)]
  /-- The flag does not. -/
  flag_away : Away (f, 1) [(o, 32), (u 4 + 18446744073709551368#64, 248), (u 4 + 8#64, 8),
    (b + 8#64, 8)]

/-- The ranges that the end of the function writes. -/
abbrev hashRanges (a b o : Word) : List (Word × Nat) :=
  [(o, 32), (a + 18446744073709551368#64, 248), (a + 8#64, 8), (b + 8#64, 8)]

end BtcLean.Impl.ISA.X86.Chain
