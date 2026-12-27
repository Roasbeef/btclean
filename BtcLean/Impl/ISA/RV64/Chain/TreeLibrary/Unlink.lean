import BtcLean.Impl.ISA.BlockImages.CoreTreeRV64
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Unlinking

/-!
  # The removal of a node from a red-black tree on RV64

  `std::set` calls a function of the C++ library to take a node out of the tree. Its code stays
  outside the proof. The contract states the caller's duties and the effect.

  Checked claims:
  * `leads_treeUnlink`: a call of `_Rb_tree_rebalance_for_erase` takes the node out of the tree. The
    result is again a red-black tree, and the other nodes stay in order.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry heapScratch)
open Wide

/-- The new tree. The function returns the node. -/
def TreeUnlinked (s : State) (t : Shape) (xs ys : List Word) (u : State) : Prop :=
  u.regs 10 = s.regs 10 ∧
    Changes (heapScratch s ++ (s.regs 11 :: t.list).map links) s.mem u.mem ∧
      ∃ t' : Shape, SetHeader u.mem (s.regs 11) t' ∧ t'.list = xs ++ ys

/-- The contract of the function. -/
def unlinkLibrary (p : Permissions) : Library where
  ready s := AbiEntry p 4096 s ∧ s.pc = coreRV64TreeUnlinkBase ∧ ∃ t xs ys, Unlinking p s t xs ys
  reply s u := CoreSha.Back s u ∧ ∀ t xs ys, Unlinking p s t xs ys → TreeUnlinked s t xs ys u

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {t : Shape}
  {xs ys : List Word} {h x : Word}

/-- A call of `_Rb_tree_rebalance_for_erase`. -/
theorem leads_treeUnlink (cover : lib.Covers (unlinkLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (tree : SetHeader m h t)
    (own : Movable p (r 2 - 4096#64, 4096) (h :: t.list)) (order : t.list = xs ++ x :: ys)
    (node : r 10 = x) (header : r 11 = h) :
    Leads p lib ⟨coreRV64TreeUnlinkBase, r, m⟩ (Returned ⟨coreRV64TreeUnlinkBase, r, m⟩
      ((r 2 - 4096#64, 4096) :: (h :: t.list).map links) fun q heap =>
        q 10 = x ∧ ∃ t' : Shape, SetHeader heap h t' ∧ t'.list = xs ++ ys) := by
  subst node header
  have step : Unlinking p ⟨coreRV64TreeUnlinkBase, r, m⟩ t xs ys := ⟨tree, own, order⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨coreRV64TreeUnlinkBase, r, m⟩
    ⟨abi_entry link stack _, rfl, t, xs, ys, step⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, result⟩ := allowed u reply
  obtain ⟨same, changes, tree⟩ := result t xs ys step
  exact ⟨back, changes, same, tree⟩

end BtcLean.Impl.ISA.RV64.Chain
