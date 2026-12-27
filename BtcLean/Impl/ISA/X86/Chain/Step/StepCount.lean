import BtcLean.Impl.ISA.X86.Chain.Step.StepHere

/-!
  # The counter of references during a step of Core's chain activation on x86-64

  The program changes the counter of the references to the block of the caller itself. The counter
  is a part of the node.

  Checked claims:
  * `run_counted`: the description of the node survives a change in one of its ranges that has a
    meaning for the rest of the node. The rest of the node may get another description.
  * `StepHere.counted`: so does the description of the whole memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fs : Word} {r : Nat → Word} {m mid heap : Memory} {V : ChainView}
  {R E mine new ts rs : List (Word × Nat)} {x y : Word} {S : StepPoint} {n : Nat} {i j : Stage}
  {Q q s : Word × Nat}

/-- The program has changed the part `q` of a range of the node. The rest of the node has the
stage `j` now. -/
theorem run_counted {W' : NodeRest H} (h : NodeRun (user p) H W K Q rs m i V R E mine new n mid)
    (own : s ∈ R) (part : Part q s) (step : Changes [q] mid heap)
    (same : Frozen (user p) mid heap) (holds : W'.Holds j V R heap) :
    NodeRun (user p) H W' K Q rs m j V R E mine new n heap := by
  have since : Since H [] [q] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (h.node.used s own) part))
  have inside : s ∈ nodeParts K V R := List.mem_append_right _ own
  refine ⟨h.later.frozen same, ⟨h.node.chain.aside since (List.forall_mem_singleton.mpr (.inr
    fun t mem => ((h.node.clear s own t mem).symm.mono part))), h.node.blame, holds,
      fun t mem => since.owned (h.node.used t mem), h.node.clear⟩, fun t mem =>
        ⟨since.owned (h.extra t mem).1, (h.extra t mem).2⟩, fun t mem =>
          ⟨since.owned (h.own t mem).1, (h.own t mem).2⟩, ?_⟩
  have done : Moved H [q] 0 mid heap [] := since.moved (by simp)
    (fun t mem => ⟨t, mem, .refl⟩) (by simp)
  exact (h.moved.trans done (List.forall_mem_singleton.mpr ⟨s, List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ inside)), part⟩)).owns fun t mem =>
      ⟨t, List.mem_append_right _ mem, .refl⟩

/-- The whole memory after such a change. -/
theorem StepHere.counted (h : StepHere p lib H W K A fs r m V R ts x y S mid) (own : s ∈ S.rest)
    (part : Part q s) (step : Changes [q] mid heap) (same : Frozen (user p) mid heap)
    (holds : W.Holds j S.view S.rest heap) :
    StepHere p lib H W K A fs r m V R ts x y { S with stage := j } heap ∧
      ∀ t ∈ stepOwn r S.blocks, Copy mid heap t.1 t.1 t.2 := by
  have inside : s ∈ nodeParts K S.view S.rest := List.mem_append_right _ own
  have copies (t : Word × Nat) (mem : t ∈ stepOwn r S.blocks) : Copy mid heap t.1 t.1 t.2 :=
    changes_copy step (List.forall_mem_singleton.mpr (((h.run.own t mem).2 s
      (.tail _ (List.mem_append_right _ inside))).mono part))
  obtain ⟨saved, pair, flag⟩ := h.kept same copies
  have since : Since H [] [q] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (h.run.node.used s own) part))
  exact ⟨⟨saved, run_counted h.run own part step same holds, h.off, h.reason.since since
    (h.run.extra (A.verdict, 72) (.head _)).1 (List.forall_mem_singleton.mpr
      (((h.run.extra (A.verdict, 72) (.head _)).2 s (.tail _ inside)).mono part)), pair, flag⟩,
        copies⟩

end BtcLean.Impl.ISA.X86.Chain
