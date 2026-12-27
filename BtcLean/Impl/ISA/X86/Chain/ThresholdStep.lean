import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Logger
import BtcLean.Impl.ISA.X86.Chain.LogTypes
import BtcLean.Impl.ISA.X86.Chain.StepCall
import BtcLean.Impl.ISA.X86.Chain.VoteCode
import BtcLean.Impl.ISA.X86.Chain.VoteLibs

/-!
  # An assumption about `thresholdStateTransition` on x86-64

  The function computes the state of a soft fork behind the last block of a period from the
  state one period earlier. The proof for RV64 is `RV64.Chain.leads_step`. On x86-64 it is
  an assumption with the same conclusion, for one soft fork and the blocks of one chain.

  Checked claims: none. This module states an assumption.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

/-- `thresholdStateTransition` answers right for the fork `F` and every block of the chain
`l`. -/
structure ThresholdStep (G : Program) (V : IndexView) (T : Hash256 → List BlockHeader)
    (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork) (i : Word) (period threshold : Nat)
    (l : List BlockHeader) : Prop where
  /-- The call. AL has the state one period earlier. The function may use the libraries of
  the soft fork code and the logger of the package. -/
  step : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (d b : Word)
      (s : ThresholdState) (h y : BlockHeader) (older : List BlockHeader) (t o j : Word),
    VoteLibs G S V → LogTypes S → Logger G S 0xfb1620#64 t o j → VoteCode G m →
    h :: y :: older <:+ l →
    StepCall G S V T f n F d b i period threshold h y older r m →
    (r 0).setWidth 8 = BitVec.ofNat 8 (stateCode s) →
    Ready G S r m [(r 4 + 8#64, 40), (i + 40#64, 4)] [(r 7, 16)] (G.deep + 1080)
      (36 * G.fee + 352) →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40) →
    Leads G.p G.lib ⟨btcdAMD64ThresholdStepBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ThresholdStepBase, r, g, m, fs⟩
        [(r 4 + 8#64, 40), (i + 40#64, 4)] (36 * G.fee + 352) fun q heap =>
          (q 0).setWidth 8 = BitVec.ofNat 8 (stateCode (deploymentStep
            (F.checker period threshold) F.speedy s (h :: y :: older) (older.length + 2))) ∧
          q 3 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64)

end BtcLean.Impl.ISA.X86.Chain
