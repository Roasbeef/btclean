import BtcLean.Impl.ISA.BlockRules.SoftFork
import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary

/-!
  # A map of btcd with known soft fork states

  Each entry of the map has the hash of a block as its key. The value is the state of the soft
  fork behind this block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Consensus Go BlockRules

/-- The map at `p` has the ranges `ms` and right states for the blocks with the keys of `c`. -/
structure StatesAt (G : Program) (W : StateView) (T : Hash256 → List BlockHeader) (F : SoftFork)
    (period threshold : Nat) (m : Memory) (p : Word) (ms : List (Word × Nat))
    (c : Finmap fun _ : List (BitVec 8) => Nat) : Prop where
  /-- The map. -/
  map : W.holds m p ms c
  /-- Each entry is for a block of the index. The number is the state behind this block. -/
  valid : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ T H ≠ [] ∧
    s = stateCode (deploymentState (F.checker period threshold) F.speedy (T H))

end BtcLean.Impl.ISA.RV64.Chain
