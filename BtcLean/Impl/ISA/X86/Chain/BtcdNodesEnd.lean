import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.ReorgState

/-!
  # The three returns of btcd's getReorganizeNodes on x86-64

  Checked claims:
  * `leads_nodesReturn`: the function returns its two lists.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {u r : Nat → Word} {m heap : Memory} {i v D L f pc : Word}
  {g g' : Flags} {fs : Word}
  {new X : List (Word × Nat)} {e cost : Nat}

/-- The function gets the registers `u` and the memory `m`. It writes its spill
area, two locks and the ranges `X`. -/
abbrev nodesCall (u : Nat → Word) (i v : Word) (X : List (Word × Nat)) (cost : Nat) (m : Memory) :
    Activation :=
  ⟨u 4, [(u 4 + 8#64, 16), (i + 24#64, 24), (v, 4)] ++ X, cost, m⟩

set_option maxRecDepth 65536 in
/-- The function returns its two lists. -/
theorem leads_nodesReturn (code : Linked G.p BtcdBestAMD64.image heap)
    (fr : ReorgFrame G S (nodesCall u i v X cost m) u i v D L)
    (state : ReorgState G S (nodesCall u i v X cost m) u i v D L f new e r heap)
    (at_ : pc = 0x7a79fe#64 ∨ pc = 0x7a773a#64 ∨ pc = 0x7a7aee#64 ∧ r 3 = L) :
    Leads G.p G.lib ⟨pc, r, g, heap, fs⟩ (Returned G ⟨btcdAMD64BestNodesBase, u, g', m, fs⟩
      ([(u 4 + 8#64, 16), (i + 24#64, 24), (v, 4)] ++ X) cost fun q final =>
        q 0 = D ∧ q 3 = L ∧ final = heap) := by
  obtain ⟨now, mid, set, slots⟩ := state
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  have still := now.world.still
  have skirts := now.skirts
  delta reorgHolds reorgWrites at now
  rcases at_ with rfl | rfl | ⟨rfl, list⟩
  all_goals
    xgo_run
    xgo_return
    exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.Chain
