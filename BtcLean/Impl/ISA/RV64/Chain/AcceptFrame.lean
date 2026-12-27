import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The frame of btcd's maybeAcceptBlockHeader

  The first part of the function writes its frame, its spill area, the two words
  about the checkpoints and the locks of the index and of the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges of the caller that the first part of the function writes. -/
abbrev acceptWrites (u : Nat → Word) (i v : Word) : List (Word × Nat) :=
  [(u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 40#64, 4), (v, 4)]

/-- What stays true during the run of the function. It has started with the
registers `u`. The index is at `i`, and the view of the header chain at `v`. -/
structure AcceptFrame (G : Program) (u : Nat → Word) (i v : Word) : Prop where
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248)
  /-- The spill area. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24)
  /-- The frame meets no other range. -/
  away : Away (u 2 + 18446744073709551368#64, 248) (acceptWrites u i v)
  /-- The spill area does not either. -/
  away₁ : Away (u 2 + 8#64, 24) [(u 10 + 240#64, 16), (i + 40#64, 4), (v, 4)]
  /-- The words about the checkpoints are not in the locks. -/
  away₂ : Away (u 10 + 240#64, 16) [(i + 40#64, 4), (v, 4)]
  /-- The locks are different. -/
  away₃ : Away (i + 40#64, 4) [(v, 4)]

end BtcLean.Impl.ISA.RV64.Chain
