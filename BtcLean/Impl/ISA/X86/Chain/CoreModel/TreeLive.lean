import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeLive
import BtcLean.Impl.ISA.X86.Chain.FormatLibrary
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary

/-!
  # The contract of the tree functions on x86-64 has an answer

  Checked claims:
  * `treeLibrary_live`: every call that meets the conditions of `treeLibrary` has a reply that
    the contract allows.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (GraftPlace.unique before_unique exists_grafted)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Every admitted call has a reply. -/
theorem treeLibrary_live (p : Permissions) (s : State) (ready : (treeLibrary p).ready s) :
    ∃ t, (treeLibrary p).reply s t := by
  rcases ready.2 with ⟨at_, h, t, xs, ys, x, step⟩ | ⟨at_, t, xs, ys, step⟩
  · refine ⟨answer s x s.mem, answer_back .., fun _ => ⟨.refl, fun h' t' xs' ys' x' other => ?_⟩,
      fun other => absurd (at_.symm.trans other) (by decide)⟩
    exact before_unique step.tree other.tree (List.pairwise_cons.mp step.own.apart).2
      (List.pairwise_cons.mp other.own.apart).2 step.order other.order
  · obtain ⟨heap, t', changes, header, list⟩ :=
      exists_grafted step.tree step.own.apart step.nonzero step.order
    refine ⟨answer s 0#64 heap, answer_back ..,
      fun other => absurd (at_.symm.trans other) (by decide), fun _ t2 xs2 ys2 other => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := GraftPlace.unique step.place other.place step.tree other.tree
      (List.pairwise_cons.mp (List.pairwise_cons.mp step.own.apart).2).2 step.order other.order
    exact ⟨changes.mono fun _ mem => List.mem_cons_of_mem _ mem, t', header, list⟩

end BtcLean.Impl.ISA.X86.Chain.CoreModel
