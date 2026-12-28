import BtcLean.Impl.ISA.RV64.Chain.StepTactic

/-!
  # The end of a period before the vote in btcd on RV64

  Before the vote the state is `defined`. At the end of a period the function
  `thresholdStateTransition` looks at the times of the vote.

  Checked claims:
  * `leads_stepDefined`: the new state is the one of the rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

set_option maxRecDepth 65536 in
/-- The vote has not ended. The function asks if it has started. -/
private theorem leads_stepBegin {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (21 * G.fee + 176))
    (alive : ¬(F.speedy = false ∧ (F.checker period threshold).endTime ≤
      (medianTimePast (h :: y :: l) : Int))) :
    Leads G.p G.lib ⟨0x2f1692#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            .defined (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, -, blocks, -⟩ := call
  step_open run
  step_facts
  have below := medianTimePast_lt (h := h) (y :: l)
  rw [deploymentStep, ite_eq_right alive]
  go_run
  go_call leads_voteStarted bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
    fork with q₂ heap ⟨answer, free⟩
  by_cases begun : (F.checker period threshold).beginTime ≤ (medianTimePast (h :: y :: l) : Int)
  · rw [ite_eq_left begun]
    rw [ite_eq_left (SoftFork.begin_le.mp begun)] at answer
    step_log 0x5f76a0#64 0x5f76a8#64
    go_run
    go_return
    exact ⟨rfl, trivial, free⟩
  · rw [ite_eq_right begun]
    rw [ite_eq_right (SoftFork.begin_le.not.mp begun)] at answer
    go_run
    go_return
    exact ⟨rfl, trivial, free⟩

set_option maxRecDepth 65536 in
/-- The state behind the state `defined`. -/
theorem leads_stepDefined (libs : StepLibs G S V t o g g') (code : VoteCode G m)
    (call : StepCall G S V T f n F d b i period threshold h y l r m) (state : r 10 = 0#64)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStepBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            .defined (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  have libs' := libs
  have call' := call
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, ask, blocks, free⟩ := call
  step_facts
  have below := medianTimePast_lt (h := h) (y :: l)
  go_start 96
  go_run
  go_call leads_speedy votes (fork := fork) with q₁ heap fast
  · exact ask.same (by region)
  replace free := free_same (m' := heap) free (by region)
  replace ask := ask.same (m' := heap) (by region)
  by_cases dead : F.speedy = false ∧ (F.checker period threshold).endTime ≤
      (medianTimePast (h :: y :: l) : Int)
  · rw [dead.1] at fast
    simp only [Bool.false_eq_true, ite_false] at fast
    go_run
    go_call leads_voteEnded bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
      fork with q₂ heap ⟨answer, unlocked⟩
    rw [ite_eq_left ((SoftFork.end_le below).mp dead.2)] at answer
    replace free := unlocked
    step_log 0x5f76a0#64 0x5f76c0#64
    go_run
    go_return
    exact ⟨by rw [deploymentStep, ite_eq_left dead]; rfl, trivial, free⟩
  · by_cases quick : F.speedy = true
    · rw [quick, ite_eq_left rfl] at fast
      go_run 234
      refine leads_stepBegin (m := m) libs' call' ready spill ?_ dead
      step_close
    · rw [ite_eq_right quick] at fast
      go_run
      go_call leads_voteEnded bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
        fork with q₂ heap ⟨answer, unlocked⟩
      replace free := unlocked
      replace ask := ask.same (m' := heap) (by region)
      rw [ite_eq_right fun over => dead ⟨by simpa using quick, (SoftFork.end_le below).mpr over⟩]
        at answer
      go_run 234
      refine leads_stepBegin (m := m) libs' call' ready spill ?_ dead
      step_close

end BtcLean.Impl.ISA.RV64.Chain
