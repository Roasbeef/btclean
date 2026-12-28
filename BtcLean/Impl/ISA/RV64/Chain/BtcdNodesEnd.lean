import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.ReorgState

/-!
  # The three returns of btcd's getReorganizeNodes

  Checked claims:
  * `leads_nodesReturn`: the function returns its two lists.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {u r : Nat → Word} {m heap : Memory} {i v D L f pc : Word}
  {new X : List (Word × Nat)} {e cost : Nat}

/-- The function gets the registers `u` and the memory `m`. It writes its spill
area, two locks and the ranges `X`. -/
abbrev nodesCall (u : Nat → Word) (i v : Word) (X : List (Word × Nat)) (cost : Nat) (m : Memory) :
    Activation :=
  ⟨u 2, [(u 2 + 8#64, 16), (i + 24#64, 24), (v, 4)] ++ X, cost, m⟩

set_option maxRecDepth 65536 in
/-- The function returns its two lists. -/
theorem leads_nodesReturn (code : Linked G.p BtcdBestRV64.image heap)
    (fr : ReorgFrame G S u i v D L)
    (state : ReorgState G S (nodesCall u i v X cost m) u i v D L f new e r heap)
    (at_ : pc = 0x2dee62#64 ∨ pc = 0x2debc8#64 ∨ pc = 0x2def3e#64 ∧ r 11 = L) :
    Leads G.p G.lib ⟨pc, r, heap⟩ (Returned G ⟨btcdRV64BestNodesBase, u, m⟩
      ([(u 2 + 8#64, 16), (i + 24#64, 24), (v, 4)] ++ X) cost fun q final =>
        q 10 = D ∧ q 11 = L ∧ final = heap) := by
  obtain ⟨now, top, thread, set, slots⟩ := state
  obtain ⟨back, detach, attach, forks, chain, node, free, free'⟩ := slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := fr
  have still := now.world.still
  have skirts := now.skirts
  delta reorgHolds reorgWrites at now
  rcases at_ with rfl | rfl | ⟨rfl, list⟩
  all_goals
    go_run
    go_return
    exact ⟨trivial, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Chain
