import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The frame of btcd's getReorganizeNodes on x86-64

  The function writes its frame, its spill area, the locks of the index and of
  the view, and the two lists that it creates.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BestSite Given)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges that the function writes itself. The list of the nodes to detach
is at `D`, and the list of those to attach at `L`. -/
abbrev reorgWrites (u : Nat → Word) (i v D L : Word) : List (Word × Nat) :=
  [(u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 16), (i + 24#64, 24), (v, 4), (D, 48), (L, 48)]

/-- What stays true during the run of the function. The call `A` has started with the
registers `u`. -/
structure ReorgFrame (G : Program) (S : Given) (A : Activation) (u : Nat → Word) (i v D L : Word) :
    Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE A.mem (u 4) 8)
  /-- It is on the stack. -/
  high : (u 4).toNat + 8 ≤ G.top
  /-- It can be read. -/
  shown : Shown (reads G.p) 8 (u 4, 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The low half of the zero register. -/
  low_zero : u 46 = 0#64
  /-- The high half of the zero register. -/
  high_zero : u 47 = 0#64
  /-- The return address of a callee is on the stack too. -/
  below : (u 4 + 18446744073709551520#64).toNat + 8 ≤ G.top
  /-- The BlockChain. -/
  site : BestSite G.base S (u 0) i v
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551520#64, 96)
  /-- The spill area. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)
  /-- The first list. -/
  detach : Owned (reads G.p) (writes G.p) 8 (D, 48)
  /-- The second list. -/
  attach : Owned (reads G.p) (writes G.p) 8 (L, 48)
  /-- The frame meets no other range. -/
  away : Away (u 4 + 18446744073709551520#64, 96)
    [(u 4, 8), (u 4 + 8#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 4), (D, 48), (L, 48)]
  /-- The return address does not either. -/
  away₀ : Away (u 4, 8)
    [(u 4 + 8#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 4), (D, 48), (L, 48)]
  /-- The spill area does not either. -/
  away₁ : Away (u 4 + 8#64, 16) [(i + 24#64, 24), (i + 56#64, 8), (v, 4), (D, 48), (L, 48)]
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

end BtcLean.Impl.ISA.X86.Chain
