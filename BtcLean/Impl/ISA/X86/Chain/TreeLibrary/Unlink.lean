import BtcLean.Impl.ISA.BlockImages.CoreTreeAMD64
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary.Unlinking

/-!
  # The removal of a node from a red-black tree on x86-64

  `std::set` calls `_Rb_tree_rebalance_for_erase` to take a node out of its tree. The code of
  this function stays outside the proof. The contract states the caller's duties and the effect.

  Checked claims:
  * `leads_treeUnlink`: a call removes the node. The others keep their order, and the result is
    again a red-black tree.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Movable SetHeader Shape links)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The new tree. The function returns the node. -/
def TreeUnlinked (s : State) (t : Shape) (xs ys : List Word) (u : State) : Prop :=
  u.regs 0 = s.regs 7 ∧ Changes (scratch s :: (s.regs 6 :: t.list).map links) s.mem u.mem ∧
    ∃ t' : Shape, SetHeader u.mem (s.regs 6) t' ∧ t'.list = xs ++ ys

/-- The contract of the function. -/
def unlinkLibrary (p : Permissions) : Library where
  ready s := SysVEntry p 4096 s ∧ s.pc = coreAMD64TreeUnlinkBase ∧
    ∃ t xs ys, Unlinking p s t xs ys
  reply s u := CoreSha.Back s u ∧ ∀ t xs ys, Unlinking p s t xs ys → TreeUnlinked s t xs ys u

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {t : Shape} {xs ys : List Word} {h x : Word}

/-- A call of `_Rb_tree_rebalance_for_erase`. -/
theorem leads_treeUnlink (cover : lib.Covers (unlinkLibrary p))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (tree : SetHeader m h t)
    (own : Movable (user p) (r 4 - 4096#64, 4104) (h :: t.list))
    (order : t.list = xs ++ x :: ys) (node : r 7 = x) (header : r 6 = h) :
    Leads p lib ⟨coreAMD64TreeUnlinkBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64TreeUnlinkBase, r, f, m, fs⟩
        ((r 4 - 4096#64, 4096) :: (h :: t.list).map links) fun q heap =>
          q 0 = x ∧ ∃ t' : Shape, SetHeader heap h t' ∧ t'.list = xs ++ ys) := by
  subst node header
  have step : Unlinking p ⟨coreAMD64TreeUnlinkBase, r, f, m, fs⟩ t xs ys := ⟨tree, own, order⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨coreAMD64TreeUnlinkBase, r, f, m, fs⟩
    ⟨sysv_entry link df stack top _, rfl, t, xs, ys, step⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, result⟩ := allowed u reply
  obtain ⟨same, changes, tree⟩ := result t xs ys step
  exact .of back changes ⟨same, tree⟩

end BtcLean.Impl.ISA.X86.Chain
