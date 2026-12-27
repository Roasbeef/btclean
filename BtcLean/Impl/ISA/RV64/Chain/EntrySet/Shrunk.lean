import BtcLean.Impl.ISA.RV64.Chain.EntrySet.NodesAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # Changes of the nodes of a set in memory

  Checked claims:
  * `NodesAt.relinked`: the nodes stay in memory if only the links have changed. The new tree may
    have fewer nodes.
  * `NodesAt.counted`: the nodes stay in memory if only their number has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h s : Word} {t t' : Shape}
  {key : Word → Word} {m heap : Memory} {l : Nat}

/-- The links and the stack belong to the set and to the stack. -/
theorem links_parts : ∀ q ∈ (s, l) :: (h :: t.list).map links,
    ∃ b ∈ (s, l) :: setParts h t.list, Part q b := by
  intro q mem
  simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨y, mem, rfl⟩
  · exact ⟨_, .head _, .refl⟩
  · exact ⟨(h, 40), .tail _ (.head _), .head (by decide)⟩
  · exact ⟨(y, 40), .tail _ (node_part mem), .head (by decide)⟩

/-- The nodes stay in memory if only the links and the stack `(s, l)` have changed. The new tree may
have fewer nodes. -/
theorem NodesAt.relinked (set : NodesAt p H h t key m)
    (linked : Changes ((s, l) :: (h :: t.list).map links) m heap) (tree : SetHeader heap h t')
    (sub : t'.list.Sublist t.list) (stack : H.Owned m s l)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, l) q) :
    NodesAt p H h t' key heap ∧ Since H [] ((s, l) :: setParts h t.list) 0 m heap := by
  have taken : ∀ q ∈ (s, l) :: setParts h t.list, H.Owned m q.1 q.2 :=
    List.forall_mem_cons.mpr ⟨stack, set.used⟩
  have wide := linked.parts links_parts
  have since : Since H [] ((s, l) :: setParts h t.list) 0 m heap := .changes wide taken
  refine ⟨⟨set.object, since.owned set.taken, tree, fun x mem => set.own x (sub.mem mem),
    fun x mem => since.blocks x 40 (by decide) (set.tree.tree.nonzero x (sub.mem mem))
      (set.live x (sub.mem mem)) (by simp), ?_, fun x mem => ?_⟩, since⟩
  · exact set.apart.sublist ((sub.map _).cons_cons _)
  · have mem := sub.mem mem
    have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
    have slice : Part (x + 32#64, 8) (x, 40) :=
      .at_ (s := (x, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)
    have here : Copy m heap (x + 32#64) (x + 32#64) 8 := by
      refine changes_copy linked fun q inside => ?_
      simp only [List.map_cons, List.mem_cons, List.mem_map] at inside
      rcases inside with rfl | rfl | ⟨y, inside, rfl⟩
      · exact (gap _ (node_part mem)).mono_right slice
      · exact (((List.pairwise_cons.mp set.apart).1 (x, 40)
          (List.mem_map_of_mem (f := fun x => (x, 40)) mem)).mono
            (.head (by decide))).mono_right slice
      · by_cases same : y = x
        · subst same
          region
        · exact ((set.apart.forall (node_part inside) (node_part mem)
            (fun eq => same (Prod.mk.inj eq).1)).mono (.head (by decide))).mono_right slice
    rw [← set.holds x mem]
    rv_fact

/-- The nodes stay in memory if only their number has changed. -/
theorem NodesAt.counted (set : NodesAt p H h t key m)
    (step : Changes [(h + 32#64, 8)] m heap) : NodesAt p H h t key heap ∧
      Since H [] [(h, 40)] 0 m heap := by
  have part : Part (h + 32#64, 8) (h, 40) :=
    .at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)
  have since : Since H [] [(h, 40)] 0 m heap := .changes
    (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))
    (List.forall_mem_singleton.mpr set.taken)
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 40 := changes_copy step (by
    simpa using ((List.pairwise_cons.mp set.apart).1 (x, 40)
      (List.mem_map_of_mem (f := fun x => (x, 40)) mem)).mono part)
  refine ⟨{ set with
    taken := since.owned set.taken
    tree := set.tree.copied (changes_copy step (by simpa using by region)) fun x mem =>
      copy_head (node x mem) (by decide)
    live := fun x mem => since.blocks x 40 (by decide) (set.tree.tree.nonzero x mem)
      (set.live x mem) (by simp)
    holds := fun x mem => ?_ }, since⟩
  have := node x mem
  rw [← set.holds x mem]
  rv_fact

end BtcLean.Impl.ISA.RV64.Chain
