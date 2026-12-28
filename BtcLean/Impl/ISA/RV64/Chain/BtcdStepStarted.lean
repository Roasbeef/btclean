import BtcLean.Impl.ISA.RV64.Chain.BtcdStepJudge

/-!
  # A period of the vote in btcd on RV64

  Checked claims:
  * `leads_stepStarted`: the state behind the state `started`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

set_option maxRecDepth 65536 in
/-- The state behind the state `started`. -/
theorem leads_stepStarted (libs : StepLibs G S V t o g g') (code : VoteCode G m)
    (call : StepCall G S V T f n F d b i period threshold h y l r m) (state : r 10 = 1#64)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStepBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            .started (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  have libs' := libs
  have call' := call
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, ask, blocks, free⟩ := call
  step_facts
  have small := window.small.1
  go_start 96
  go_run 680
  rw [deploymentStep]
  refine leads_stepCount (m := m) libs' call' ready spill
    (fun q heap c run few count slot at12 at13 =>
      leads_stepJudge libs' call' ready spill run few count slot at12 at13)
    period 0 0 (h :: y :: l) _ _ (Nat.zero_add _) ?_ call'.long (Nat.le_refl _)
    (Nat.zero_add _) ?run ?_ ?_ ?_ ?_ ?_ ?_
  case run => step_close
  · simp only [↓readPut]
    exact call'.chain
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut, table]
  · simp only [↓readPut]
  · simp only [↓readPut, readMemory, blocks]
  · simp only [readMemory, blocks]
    exact loaded_word (by omega)

end BtcLean.Impl.ISA.RV64.Chain
