import BtcLean.Impl.ISA.RV64.Chain.Go.IndexView
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.X86.Chain.Go.NewList

/-!
  # btcd's getReorganizeNodes behind an invalid block on x86-64

  If a block of the new chain is invalid, the function marks the blocks above it
  and returns two empty lists.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given IndexView back)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The node `j` steps behind the node at `a` is invalid. The nodes above it got the
flag for an invalid ancestor. The status bytes are in the ranges `ks`. The index
had the set of changed nodes `K` in the ranges `hs`, at the address `d`. -/
structure NodesMarked (G : Program) (S : Given) (V : IndexView) (a d : Word)
    (ks hs : List (Word × Nat)) (K : Finset Word) (m heap : Memory) (D L : Word) (j : Nat) :
    Prop where
  /-- The node is known to be invalid. -/
  bad : ¬Clean m (back S a j)
  /-- The nodes above it are marked. -/
  marked : ∀ b ∈ climb S a j,
    readLE heap (b + 112#64) 1 = (readLE m (b + 112#64) 1 ||| 8#64) &&& 0xff#64
  /-- All other ranges are unchanged. -/
  other : ∀ s ∈ ks, (∀ b ∈ climb S a j, s ≠ (b + 112#64, 1)) → Same s m heap
  /-- The set of changed nodes has the marked ones. -/
  changed : ∃ hs', V.marks heap d hs' (K ∪ (climb S a j).toFinset) ∧
    ∀ s ∈ hs', Fresh G.base m heap hs s ∧ Away s ks ∧ Away s [(D, 48), (L, 48)]
  /-- Both lists are empty. -/
  lists : NewLists G m heap D L [] [] [] []

end BtcLean.Impl.ISA.X86.Chain
