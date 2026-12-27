import BtcLean.Impl.ISA.RV64.Chain.Tip.TipState

/-!
  # The return of a function that changes the tip

  Checked claims:
  * `TipState.finish`: when the coins fit the active chain again, the program can return the node to
    its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {cell : Word} {r q : Nat → Word} {m heap : Memory} {Q : Word × Nat}
  {R X S E own : List (Word × Nat)} {i : Stage} {V V' : ChainView} {n s total : Nat}
  {out : NodeClaim}

/-- The function has no view, no block and no list of transactions, and the coins fit the active
chain. Then the node is as between two changes of the tip. The ranges `E` go back to the caller, and
the other ranges are the frame. -/
theorem TipState.finish
    (h : TipState p lib H C K cell r m Q (callStack s r :: (X ++ nodeParts K V R))
      ⟨V'.active, none, none, []⟩ i V' own n heap)
    (order : own.Perm (E ++ S)) (cover : Covered (Q :: topPart r :: S) (callStack s r))
    (enough : n ≤ total) (result : ∀ W R', Calm K V' W → out q i W R' E heap) :
    ∃ W R', NodeStep p H C.idle K total s V R X r m out q heap i W R' E := by
  obtain ⟨W, R', calm, run⟩ := h
  have step := (run.perm order).finish cover (result W R' calm)
  refine ⟨W, R', { step with
    node := { step.node with rest := ?_ }
    moved := step.moved.less enough }⟩
  have rest := step.node.rest
  rwa [← calm.1] at rest

end BtcLean.Impl.ISA.RV64.Chain
