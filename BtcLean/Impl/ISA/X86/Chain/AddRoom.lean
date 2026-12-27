import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The storage of the merkle store's method add on x86-64

  The method has a frame, and it changes the store and the array of the roots.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The storage of the method `add`: its frame, the store, the array of the
roots and the place of its arguments. The method was entered with the registers `u` and
the memory `start`. -/
structure AddRoom (G : Program) (u : Nat → Word) (start : Memory) (s d : Word) (cap : Nat) :
    Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551464#64, 152)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551464#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The store. -/
  store : Owned (reads G.p) (writes G.p) 8 (s, 32)
  /-- The array. -/
  array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap)
  /-- The arguments. -/
  args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40)
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551464#64, 152)
    [(s, 32), (d, 32 * cap), (u 4 + 8#64, 40), (u 4, 8)]
  /-- The store does not. -/
  store_away : Away (s, 32) [(d, 32 * cap), (u 4 + 8#64, 40), (u 4, 8)]
  /-- The array does not. -/
  array_away : Away (d, 32 * cap) [(u 4 + 8#64, 40), (u 4, 8)]
  /-- The array is small. -/
  few : cap ≤ 1000

/-- The ranges that the method uses. -/
abbrev storeRanges (a s d : Word) (cap : Nat) : List (Word × Nat) :=
  [(a + 18446744073709551464#64, 152), (s, 32), (d, 32 * cap), (a + 8#64, 40)]

end BtcLean.Impl.ISA.X86.Chain
