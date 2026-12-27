import BtcLean.Impl.ISA.RV64.Chain.Step.NodeRest
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPhase

/-!
  # The parts of a node during a change of the tip

  This is the description of the set of coins, the pool of waiting transactions and the files, as
  for a step of the chain activation, but in every phase of a change of the tip.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- A description of the parts of the node beside the chain selection. -/
structure TipRest {ok : Word → Prop} (H : Heap ok) where
  /-- The parts are in the given ranges. -/
  Holds : TipPhase → Stage → ChainView → List (Word × Nat) → Memory → Prop
  /-- They survive a step outside their ranges. -/
  kept : ∀ {f i V R gone S c m heap}, Holds f i V R m → Since H gone S c m heap →
    (∀ b ∈ gone, 0 < b.2) → (∀ s ∈ gone ++ S, ∀ q ∈ R, Apart s q) → Holds f i V R heap
  /-- They do not depend on the candidates. -/
  tips : ∀ {f i V R m} (T : Shape), Holds f i V R m → Holds f i { V with tips := T } R m

variable {ok : Word → Prop} {H : Heap ok}

/-- The parts of the node in one phase. -/
def TipRest.at (C : TipRest H) (f : TipPhase) : NodeRest H where
  Holds := C.Holds f
  kept := C.kept
  tips := C.tips

/-- The parts of the node between two changes: the set of coins fits the active chain. -/
def TipRest.idle (C : TipRest H) : NodeRest H where
  Holds i V := C.Holds ⟨V.active, none, none, []⟩ i V
  kept := C.kept
  tips := C.tips

end BtcLean.Impl.ISA.RV64.Chain
