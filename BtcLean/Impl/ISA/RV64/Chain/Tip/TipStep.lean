import BtcLean.Impl.ISA.RV64.Chain.Step.NodeStep
import BtcLean.Impl.ISA.RV64.Chain.Step.StepCalls
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRest

/-!
  # Functions that lead from one phase to another

  The functions that `ConnectTip` and `DisconnectTip` call may use 1044480 bytes of the stack. That
  is one mebibyte without the space for the frames of the two functions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The program calls a function of the node in the phase `f`. -/
abbrev TipReady (p : Permissions) (H : Heap (Data p)) (C : TipRest H) (K : ChainPlace)
    (m0 : Memory) (c : Nat) (f : TipPhase) (i : Stage) (V : ChainView) (R E : List (Word × Nat))
    (r : Nat → Word) (m : Memory) : Prop :=
  CallReady p H (C.at f) K m0 c 1044480 i V R E r m

/-- A claim about the registers, the further ranges and the memory after a function. -/
abbrev TipClaim : Type := (Nat → Word) → List (Word × Nat) → Memory → Prop

/-- The function at `pc` does its work and returns in some phase. It keeps the stage `i` and the
chain selection. -/
abbrev TipTurns (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (c : Nat) (i : Stage) (V : ChainView) (R E : List (Word × Nat)) (pc : Word)
    (r : Nat → Word) (m : Memory) (out : TipPhase → TipClaim) : Prop :=
  Leads p lib ⟨pc, r, m⟩ (Handed H ⟨pc, r, m⟩ (callStack 1044480 r :: (E ++ nodeParts K V R))
    fun q heap => ∃ f i' V' R' E', NodeStep p H (C.at f) K c 1044480 V R E r m
      (fun q i' V' _ E' heap => i' = i ∧ Calm K V V' ∧ out f q E' heap) q heap i' V' R' E')

/-- The function returns in the phase `f`. -/
abbrev TipDoes (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (c : Nat) (f : TipPhase) (i : Stage) (V : ChainView)
    (R E : List (Word × Nat)) (pc : Word) (r : Nat → Word) (m : Memory) (out : TipClaim) : Prop :=
  TipTurns p lib H C K c i V R E pc r m fun f' q E' heap => f' = f ∧ out q E' heap

/-- The function returned the ranges `E`, and `out` tells about its result. -/
abbrev Again (E : List (Word × Nat)) (out : (Nat → Word) → Prop := fun _ => True) : TipClaim :=
  fun q E' _ => E' = E ∧ out q

end BtcLean.Impl.ISA.RV64.Chain
