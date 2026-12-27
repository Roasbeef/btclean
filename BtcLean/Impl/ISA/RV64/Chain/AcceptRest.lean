import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.HeaderStore

/-!
  # The ranges that btcd's maybeAcceptBlockHeader may write

  The second part of the function changes the index and the view of the header
  chain. The maps of the index are not listed here, because the function does not
  know their ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges that the function writes itself, except for its frame. -/
abbrev acceptRanges (u : Nat → Word) (i v p : Word) (cap : Nat) : List (Word × Nat) :=
  [(u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 32), (p, 8 * cap)]

/-- What stays true during the second part of the function. It has started with
the registers `u`. The index is at `i`, and the view of the header chain at `v`.
The array of the view is at `p` and has `cap` elements. -/
structure AcceptRest (G : Program) (u : Nat → Word) (i v p : Word) (cap : Nat) : Prop where
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248)
  /-- The spill area. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24)
  /-- The frame meets no other range. -/
  away : Away (u 2 + 18446744073709551368#64, 248) (acceptRanges u i v p cap)
  /-- The spill area does not either. -/
  away₁ : Away (u 2 + 8#64, 24)
    [(u 10 + 240#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 32), (p, 8 * cap)]
  /-- The words about the checkpoints are in no lock and no list. -/
  away₂ : Away (u 10 + 240#64, 16) [(i + 24#64, 24), (i + 56#64, 8), (v, 32), (p, 8 * cap)]
  /-- The lock of the index meets no later range. -/
  away₃ : Away (i + 24#64, 24) [(i + 56#64, 8), (v, 32), (p, 8 * cap)]
  /-- The pointer to the set does not either. -/
  away₄ : Away (i + 56#64, 8) [(v, 32), (p, 8 * cap)]
  /-- The view does not meet its array. -/
  away₅ : Away (v, 32) [(p, 8 * cap)]

end BtcLean.Impl.ISA.RV64.Chain
