import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # The frame of btcd's getReorganizeNodes

  The function writes its frame, its spill area, the locks of the index and of
  the view, and the two lists that it creates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges that the function writes itself. The list of the nodes to detach
is at `D`, and the list of those to attach at `L`. -/
abbrev reorgWrites (u : Nat → Word) (i v D L : Word) : List (Word × Nat) :=
  [(u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 16), (i + 24#64, 24), (v, 4), (D, 48), (L, 48)]

/-- What stays true during the run of the function. It has started with the
registers `u`. -/
structure ReorgFrame (G : Program) (S : Given) (u : Nat → Word) (i v D L : Word) : Prop where
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The BlockChain. -/
  site : BestSite G S (u 10) i v
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551528#64, 88)
  /-- The spill area. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16)
  /-- The first list. -/
  detach : Owned G.p.readable G.p.writable 8 (D, 48)
  /-- The second list. -/
  attach : Owned G.p.readable G.p.writable 8 (L, 48)
  /-- The frame meets no other range. -/
  away : Away (u 2 + 18446744073709551528#64, 88)
    [(u 2 + 8#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 4), (D, 48), (L, 48)]
  /-- The spill area does not either. -/
  away₁ : Away (u 2 + 8#64, 16) [(i + 24#64, 24), (i + 56#64, 8), (v, 4), (D, 48), (L, 48)]
  /-- The lock of the index does not either. -/
  away₂ : Away (i + 24#64, 24) [(v, 4), (D, 48), (L, 48)]
  /-- The pointer to the set of changed nodes does not either. -/
  away₅ : Away (i + 56#64, 8) [(v, 4), (D, 48), (L, 48)]
  /-- The lock of the view does not either. -/
  away₃ : Away (v, 4) [(D, 48), (L, 48)]
  /-- The lists are different. -/
  away₄ : Away (D, 48) [(L, 48)]
  /-- The list pointers are not nil. -/
  some : D ≠ 0#64 ∧ L ≠ 0#64

end BtcLean.Impl.ISA.RV64.Chain
