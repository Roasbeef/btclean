import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.RV64.Chain.StatesAt
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.ThresholdCall

/-!
  # An assumption about `thresholdState` on x86-64

  The function computes the state of a soft fork by the rules of btcd and keeps known states
  in a map. The proof for RV64 is `RV64.Chain.leads_thresholdState`. On x86-64 it is an
  assumption with the same conclusion, for one soft fork and one chain.

  Checked claims: none. This module states an assumption.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView StateView)
open BtcLean.Impl.ISA.RV64.Chain (StatesAt periodCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

/-- `thresholdState` answers right for the fork `F` and the chain `l`. -/
structure ThresholdState (G : Program) (V : IndexView) (W : StateView)
    (T : Hash256 → List BlockHeader) (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork)
    (i p : Word) (period threshold : Nat) (l : List BlockHeader) : Prop where
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Same s m m') → W.holds m' p ms c
  /-- The call. The map at `p` has the ranges `old` and the states `c`. -/
  state : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (d b : Word)
      (old : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (cost : Nat),
    ThresholdCall G S V T f n F d b i p period threshold l r m →
    StatesAt G.base W T F period threshold m p old c →
    Ready G S r m [(r 4 + 8#64, 40), (i + 40#64, 4)] ([(r 7, 16)] ++ old) (G.deep + 1280) cost →
    periodCost G.base W (l.length / period) c.keys.card ≤ cost →
    (∀ s ∈ old, Able G.base S s) → (∀ s ∈ old, Away s [(r 7, 16)]) →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40) →
    Leads G.p G.lib ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 40), (i + 40#64, 4)] ++ old) cost fun q heap =>
          q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 3 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64 ∧
          ∃ ms c', StatesAt G.base W T F period threshold heap p ms c' ∧
            c'.keys.card ≤ c.keys.card + l.length / period ∧
            ∀ s ∈ ms, Fresh G.base m heap old s)

end BtcLean.Impl.ISA.X86.Chain
