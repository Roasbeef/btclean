import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Distinct
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Shrunk

/-!
  # The removal of a node from a set in memory

  The program takes a node out of the tree with a library function, and it returns the memory of the
  node.

  Checked claims:
  * `NodesAt.unlinked`: the state after the library function.
  * `NodesAt.freed`: the state after the node is returned.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {h x s : Word} {t t' : Shape}
  {key : Word → Word} {m mid heap : Memory} {l : Nat} {xs ys : List Word}

/-- The number of nodes is a part of the header. -/
private theorem number_part : Part (h + 32#64, 8) (h, 40) :=
  .at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)

/-- The library function took the node `x` out of the tree. The node is still a block, and the
number of nodes is the old one. -/
theorem NodesAt.unlinked (set : NodesAt p H h t key m)
    (linked : Changes ((s, l) :: (h :: t.list).map links) m mid) (tree : SetHeader mid h t')
    (order : t.list = xs ++ x :: ys) (order' : t'.list = xs ++ ys) (stack : H.Owned m s l)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, l) q) :
    NodesAt p H h t' key mid ∧ Since H [] ((s, l) :: setParts h t.list) 0 m mid ∧
      H.block mid x 40 ∧ Copy m mid (h + 32#64) (h + 32#64) 8 := by
  have sub : t'.list.Sublist t.list := by
    rw [order', order]
    exact List.Sublist.append_left (List.sublist_cons_self x ys) xs
  have mem : x ∈ t.list := by simp [order]
  obtain ⟨nodes, step⟩ := set.relinked linked tree sub stack gap
  refine ⟨nodes, step, step.blocks x 40 (by decide) (set.tree.tree.nonzero x mem)
    (set.live x mem) (by simp), changes_copy linked fun q inside => ?_⟩
  simp only [List.map_cons, List.mem_cons, List.mem_map] at inside
  rcases inside with rfl | rfl | ⟨y, inside, rfl⟩
  · exact (gap _ (.head _)).mono_right number_part
  · region
  · exact (((List.pairwise_cons.mp set.apart).1 (y, 40)
      (List.mem_map_of_mem (f := fun x => (x, 40)) inside)).symm.mono
        (.head (by decide))).mono_right number_part

/-- The program has returned the node to the allocator. -/
theorem NodesAt.freed (set : NodesAt p H h t key m)
    (linked : Changes ((s, l) :: (h :: t.list).map links) m mid) (tree : SetHeader mid h t')
    (order : t.list = xs ++ x :: ys) (order' : t'.list = xs ++ ys) (stack : H.Owned m s l)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, l) q) (gone : H.Release [(s, l)] mid heap x 40) :
    NodesAt p H h t' key heap ∧ Since H [(x, 40)] ((s, l) :: setParts h t.list) 0 m heap ∧
      Copy m heap (h + 32#64) (h + 32#64) 8 := by
  obtain ⟨nodes, first, _, count⟩ := set.unlinked linked tree order order' stack gap
  have mem : x ∈ t.list := by simp [order]
  have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
  have nodup : t.list.Nodup := (List.nodup_cons.mp set.nodup).2
  have sub : t'.list.Sublist t.list := by
    rw [order', order]
    exact List.Sublist.append_left (List.sublist_cons_self x ys) xs
  have out : x ∉ t'.list := by
    rw [order, List.nodup_middle] at nodup
    rw [order']
    exact (List.nodup_cons.mp nodup).1
  have parts (q : Word × Nat) (inside : q ∈ setParts h t'.list) : q ∈ setParts h t.list :=
    ((sub.map fun x => (x, 40)).cons_cons (h, 40)).mem inside
  have alone (q : Word × Nat) (inside : q ∈ setParts h t'.list) : Apart (x, 40) q := by
    refine set.apart.forall (node_part mem) (parts q inside) ?_
    rintro rfl
    rcases List.mem_cons.mp inside with same | inside
    · exact (List.nodup_cons.mp set.nodup).1 ((Prod.mk.inj same).1 ▸ mem)
    · obtain ⟨y, inside, same⟩ := List.mem_map.mp inside
      exact out ((Prod.mk.inj same).1 ▸ inside)
  have second : Since H [(x, 40)] [(s, l)] 0 mid heap := .release gone
  refine ⟨nodes.across second (by simp) (List.forall_mem_cons.mpr
    ⟨alone, List.forall_mem_singleton.mpr fun q inside => gap q (parts q inside)⟩),
    first.before second (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩), ?_⟩
  have same : Copy mid heap h h 40 :=
    keeps_copy gone.keeps nodes.taken (List.forall_mem_cons.mpr
      ⟨alone _ (.head _), List.forall_mem_singleton.mpr (gap _ (.head _))⟩)
  exact fun i lt => (copy_slice (o := 32) (k := 8) same (by decide) i lt).trans (count i lt)

end BtcLean.Impl.ISA.RV64.Chain
