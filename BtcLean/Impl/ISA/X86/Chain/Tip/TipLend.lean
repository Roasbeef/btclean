import BtcLean.Impl.ISA.X86.Chain.Tip.TipRun

/-!
  # A program on x86-64 that takes ranges of the node and gives them back

  The program may work on a part of the node itself, such as the list of connected blocks. It takes
  the ranges of this part, and the rest of the node then has another description.

  Checked claims:
  * `TipRun.lend`: the program takes ranges of the node.
  * `TipRun.give`: the program gives ranges to the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W W' : NodeRest H}
  {K : ChainPlace} {fs : Word} {r : Nat → Word} {m heap : Memory} {Q : Word × Nat}
  {rs R R' L own : List (Word × Nat)} {i j : Stage} {V : ChainView} {n : Nat}

/-- The program takes the ranges `L` of the node. The rest of the node has the ranges `R'` and the
description `W'`. -/
theorem TipRun.lend (h : TipRun p lib H W K fs r m Q rs i V R own n heap)
    (order : R.Perm (L ++ R')) (holds : W'.Holds j V R' heap) (off : L.Pairwise Apart)
    (gap : ∀ s ∈ L, ∀ q ∈ R', Apart s q) :
    TipRun p lib H W' K fs r m Q rs j V R' (L ++ own) n heap := by
  have node := h.run.node
  have taken {q : Word × Nat} (mem : q ∈ L) : q ∈ R :=
    order.mem_iff.mpr (List.mem_append_left _ mem)
  have left {q : Word × Nat} (mem : q ∈ R') : q ∈ R :=
    order.mem_iff.mpr (List.mem_append_right _ mem)
  have mine {q : Word × Nat} (mem : q ∈ topPart r :: own) {s : Word × Nat}
      (other : s ∈ Q :: nodeParts K V R) : Apart s q := (h.run.own q mem).2 s other
  have some {q : Word × Nat} (mem : q ∈ topPart r :: (L ++ own)) :
      q ∈ L ∨ q ∈ topPart r :: own := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have part {s : Word × Nat} (mem : s ∈ nodeParts K V R') : s ∈ nodeParts K V R := by
    simp only [nodeParts, List.mem_append] at mem ⊢
    exact mem.imp_right left
  refine ⟨h.saved, ⟨h.run.later, ⟨node.chain, node.blame, holds, fun q mem => node.used q
    (left mem), fun q mem => node.clear q (left mem)⟩, by simp, fun q mem => ?_, ?_⟩, ?_, h.deep,
      h.stack⟩
  · rcases some mem with mem | mem
    · refine ⟨node.used q (taken mem), List.forall_mem_cons.mpr
        ⟨node.clear q (taken mem) Q (.head _), fun s other => ?_⟩⟩
      rw [List.nil_append] at other
      rcases List.mem_append.mp other with other | other
      · exact node.clear q (taken mem) s (.tail _ other)
      · exact (gap q mem s other).symm
    · refine ⟨(h.run.own q mem).1, List.forall_mem_cons.mpr ⟨mine mem (.head _), fun s other => ?_⟩⟩
      exact mine mem (.tail _ (part other))
  · refine h.run.moved.owns fun q mem => ⟨q, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · rcases some mem with mem | mem
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (taken mem)))
      · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (part mem)
  · have old := List.pairwise_cons.mp h.off
    have here {q : Word × Nat} (mem : q ∈ L) {s : Word × Nat} (other : s ∈ topPart r :: own) :
        Apart q s := mine other (.tail _ (List.mem_append_right _ (taken mem)))
    refine List.pairwise_cons.mpr ⟨List.forall_mem_append.mpr ⟨fun q mem =>
      (here mem (.head _)).symm, old.1⟩, List.pairwise_append.mpr ⟨off, old.2, fun q mem s other =>
        here mem (.tail _ other)⟩⟩

/-- The program gives the ranges `L` to the node. The node then has the description `W'`. -/
theorem TipRun.give (h : TipRun p lib H W K fs r m Q rs i V R (L ++ own) n heap)
    (holds : W'.Holds j V (L ++ R) heap) :
    TipRun p lib H W' K fs r m Q rs j V (L ++ R) own n heap := by
  have node := h.run.node
  have more {q : Word × Nat} (mem : q ∈ topPart r :: own) : q ∈ topPart r :: (L ++ own) := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have given {q : Word × Nat} (mem : q ∈ L) : q ∈ topPart r :: (L ++ own) :=
    .tail _ (List.mem_append_left _ mem)
  have off := h.off
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append] at off
  obtain ⟨top, _, ownOff, cross⟩ := off
  have cut {s : Word × Nat} (mem : s ∈ nodeParts K V (L ++ R)) : s ∈ L ∨ s ∈ nodeParts K V R := by
    simp only [nodeParts, List.mem_append] at mem ⊢
    tauto
  refine ⟨h.saved, ⟨h.run.later, ⟨node.chain, node.blame, holds, List.forall_mem_append.mpr
    ⟨fun q mem => (h.run.own q (given mem)).1, node.used⟩, List.forall_mem_append.mpr
      ⟨fun q mem => ?_, node.clear⟩⟩, by simp, fun q mem => ⟨(h.run.own q (more mem)).1,
        List.forall_mem_cons.mpr ⟨(h.run.own q (more mem)).2 Q (.head _), fun s other => ?_⟩⟩, ?_⟩,
          List.pairwise_cons.mpr ⟨fun q mem => top q (.inr mem), ownOff⟩, h.deep, h.stack⟩
  · refine List.forall_mem_cons.mpr ⟨(h.run.own q (given mem)).2 Q (.head _), fun s other =>
      (h.run.own q (given mem)).2 s (.tail _ (List.mem_append_left (bs := R) other))⟩
  · rcases cut other with other | other
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact (top s (.inl other)).symm
      · exact cross s other q mem
    · exact (h.run.own q (more mem)).2 s (.tail _ other)
  · refine h.run.moved.owns fun q mem => ⟨q, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (more mem)
    · rcases cut mem with mem | mem
      · exact List.mem_append_left _ (given mem)
      · exact List.mem_append_right _ mem

end BtcLean.Impl.ISA.X86.Chain
