import BtcLean.Impl.ISA.X86.Chain.Step.StepCount
import BtcLean.Impl.ISA.X86.Chain.Tip.TipState

/-!
  # The end of a function on x86-64 that changes the tip

  Checked claims:
  * `TipState.counted`: the program can add a reference to the block that it holds.
  * `TipState.finish`: when the coins fit the active chain again, the program can return the node to
    its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes TipRun
  TipState
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {fs : Word} {r q : Nat → Word} {m mid heap : Memory} {Q b : Word × Nat}
  {rs R X S E own : List (Word × Nat)} {f f' : TipPhase} {i : Stage} {V V' : ChainView}
  {n s total : Nat} {out : NodeClaim}

/-- The program has changed the part `b` of a range of the node, and the node is in the phase `f'`
now. The ranges of the program keep their bytes. -/
theorem TipState.changed (h : TipState p lib H C K fs r m Q rs f i V own n mid)
    (step : Changes [b] mid heap) (same : Frozen (user p) mid heap)
    (node : ∀ V' R, FullNode (user p) H (C.at f) K i V' R Q mid →
      (∃ s ∈ R, Part b s) ∧ (C.at f').Holds i V' R heap) :
    TipState p lib H C K fs r m Q rs f' i V own n heap ∧
      (∀ t ∈ topPart r :: own, Copy mid heap t.1 t.1 t.2) ∧ RangesKept H own mid heap := by
  obtain ⟨V', R, calm, run⟩ := h
  obtain ⟨⟨s, mem, part⟩, holds⟩ := node V' R run.run.node
  have inside : s ∈ nodeParts K V' R := List.mem_append_right _ mem
  have apart (t : Word × Nat) (other : t ∈ topPart r :: own) : Apart b t :=
    ((run.run.own t other).2 s (.tail _ (List.mem_append_right _ inside))).mono part
  have copies (t : Word × Nat) (other : t ∈ topPart r :: own) : Copy mid heap t.1 t.1 t.2 :=
    changes_copy step (List.forall_mem_singleton.mpr (apart t other))
  have since : Since H [] [b] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (run.run.node.used s mem) part))
  refine ⟨⟨V', R, calm, ⟨run.saved.copied same (copies _ (.head _)),
    run_counted run.run mem part step same holds, run.off, run.deep, run.stack⟩⟩, copies, ?_⟩
  exact Since.settled (gone := []) since (by simp)
    (fun t other => (run.run.own t (.tail _ other)).1) fun t other u one => by
      obtain rfl := List.mem_singleton.mp one
      exact apart t (.tail _ other)

/-- The function has no view, no block and no list of transactions, and the coins fit the active
chain. Then the node is as between two changes of the tip. The ranges `E` go back to the caller, and
the other ranges are the frame. -/
theorem TipState.finish
    (h : TipState p lib H C K fs r m Q (callStack s r :: (X ++ nodeParts K V R))
      ⟨V'.active, none, none, []⟩ i V' own n heap)
    (order : own.Perm (E ++ S)) (cover : Covered (Q :: topPart r :: S) (callStack s r))
    (enough : n ≤ total) (result : ∀ W R', Calm K V' W → out q i W R' E heap) :
    ∃ W R', NodeStep (user p) H C.idle K total s V R X (stackTop r) m out q heap i W R' E := by
  obtain ⟨W, R', calm, run⟩ := h
  have step := (run.perm order).finish cover (result W R' calm)
  refine ⟨W, R', { step with
    node := { step.node with rest := ?_ }
    moved := step.moved.less enough }⟩
  have rest := step.node.rest
  rwa [← calm.1] at rest

end BtcLean.Impl.ISA.X86.Chain
