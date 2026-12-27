import BtcLean.Impl.ISA.RV64.Chain.Step.CallReady

/-!
  # The return of a function of the node in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A claim about the registers, the stage, the state of the chain selection, the ranges of the
rest of the node, the further ranges and the memory after a function. -/
abbrev NodeClaim : Type :=
  (Nat → Word) → Stage → ChainView → List (Word × Nat) → List (Word × Nat) → Memory → Prop

/-- The memory `heap` after a function of the node, which could use `s` bytes of the stack. The
function has returned the registers `q`, and `out` tells what has become of the node. -/
structure NodeStep (p : Permissions) (H : Heap (Data p)) (W : NodeRest H) (K : ChainPlace)
    (c s : Nat) (V : ChainView) (R E : List (Word × Nat)) (r : Nat → Word) (m : Memory)
    (out : NodeClaim) (q : Nat → Word) (heap : Memory) (i' : Stage) (V' : ChainView)
    (R' E' : List (Word × Nat)) : Prop where
  /-- The node. -/
  node : FullNode p H W K i' V' R' (callStack s r) heap
  /-- The further ranges are in use. They are apart from the node and the stack. -/
  extra : ∀ q ∈ E', H.Owned heap q.1 q.2 ∧ ∀ t ∈ callStack s r :: nodeParts K V' R', Apart t q
  /-- The rest of the memory is as before. -/
  moved : Moved H (callStack s r :: (E ++ nodeParts K V R)) c m heap (E' ++ nodeParts K V' R')
  /-- The result. -/
  out : out q i' V' R' E' heap

/-- The function at `pc` does its work and returns. -/
abbrev Performs (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (c s : Nat) (V : ChainView) (R E : List (Word × Nat)) (pc : Word)
    (r : Nat → Word) (m : Memory) (out : NodeClaim) : Prop :=
  Leads p lib ⟨pc, r, m⟩ (Handed H ⟨pc, r, m⟩ (callStack s r :: (E ++ nodeParts K V R))
    fun q heap => ∃ i' V' R' E', NodeStep p H W K c s V R E r m out q heap i' V' R' E')

end BtcLean.Impl.ISA.RV64.Chain
