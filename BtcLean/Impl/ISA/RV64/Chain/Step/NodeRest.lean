import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainView
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Step.Stage

/-!
  # The parts of a node beside the choice of the best chain

  The set of coins, the pool of waiting transactions, the files and the list of new blocks for
  other parts of the program are not a part of the chain selection. The proofs about the
  activation of a chain do not look at them. They use a predicate with two properties.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- A description of these parts. -/
structure NodeRest {ok : Word → Prop} (H : Heap ok) where
  /-- The parts are in the given ranges, and they fit the active chain. -/
  Holds : Stage → ChainView → List (Word × Nat) → Memory → Prop
  /-- They survive a step outside their ranges. -/
  kept : ∀ {i V R gone S c m heap}, Holds i V R m → Since H gone S c m heap →
    (∀ b ∈ gone, 0 < b.2) → (∀ s ∈ gone ++ S, ∀ q ∈ R, Apart s q) → Holds i V R heap
  /-- They do not depend on the candidates. -/
  tips : ∀ {i V R m} (T : Shape), Holds i V R m → Holds i { V with tips := T } R m

end BtcLean.Impl.ISA.RV64.Chain
