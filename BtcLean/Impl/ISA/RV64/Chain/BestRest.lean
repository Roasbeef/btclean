import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze

/-!
  # The frame of btcd's connectBestChain

  The function writes its frame, its spill area, the locks of the index and of the view,
  and the pointer to the set of changed nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges that the function writes itself, except for its frame. -/
abbrev bestRanges (u : Nat → Word) (i v : Word) : List (Word × Nat) :=
  [(u 2 + 8#64, 24), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]

/-- What stays true during the run of the function. It has started with the registers
`u`. The index is at `i`, and the view of the best chain at `v`. -/
structure BestRest (G : Program) (S : Given) (u : Nat → Word) (i v : Word) : Prop where
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The BlockChain. -/
  site : BestSite G S (u 10) i v
  /-- The view is not on the stack. -/
  off : Off G (v, 32)
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551328#64, 288)
  /-- The spill area. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24)
  /-- The frame meets no other range. -/
  away : Away (u 2 + 18446744073709551328#64, 288) (bestRanges u i v)
  /-- The spill area does not either. -/
  away₁ : Away (u 2 + 8#64, 24) [(i + 24#64, 24), (i + 56#64, 8), (v, 32)]
  /-- The lock of the index does not either. -/
  away₂ : Away (i + 24#64, 24) [(i + 56#64, 8), (v, 32)]
  /-- The pointer to the set does not meet the view. -/
  away₃ : Away (i + 56#64, 8) [(v, 32)]

end BtcLean.Impl.ISA.RV64.Chain
