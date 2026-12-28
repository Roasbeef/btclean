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

/-- The vote is still possible at the start of the loop. -/
private theorem leads_stepOpen {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (18 * G.fee + 176)) (at5 : q 5 = 0#64) (at6 : q 6 = 0#64)
    (at7 : q 7 = r 11) (size : readLE heap (r 2 + 40#64) 4 = BitVec.ofNat 64 period)
    (alive : ¬(F.speedy = false ∧ (F.checker period threshold).endTime ≤
      (medianTimePast (h :: y :: l) : Int))) :
    Leads G.p G.lib ⟨0x2f18ec#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            .started (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  rw [deploymentStep, ite_eq_right alive]
  exact leads_stepCount libs call ready spill
    (fun q heap c run few count slot => leads_stepJudge libs call ready spill run few count slot)
    period 0 0 (h :: y :: l) q heap (Nat.zero_add _) (at7 ▸ call.chain) call.long (Nat.le_refl _)
    (Nat.zero_add _) run at5 at6 size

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
  have below := medianTimePast_lt (h := h) (y :: l)
  have small := window.small.1
  go_start 96
  go_run
  go_call leads_speedy votes (fork := fork) with q₁ heap fast
  · exact ask.same (by region)
  replace free := free_same (m' := heap) free (by region)
  replace ask := ask.same (m' := heap) (by region)
  by_cases quick : F.speedy = true
  · rw [quick, ite_eq_left rfl] at fast
    go_run 836
    refine leads_stepOpen (m := m) libs' call' ready spill ?_ ?_ ?_ ?_ ?_ fun dead => ?_
    · step_close
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [readMemory, blocks]
      exact loaded_word (by omega)
    · rw [quick] at dead
      exact Bool.noConfusion dead.1
  · rw [ite_eq_right quick] at fast
    go_run
    go_call leads_voteEnded bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
      fork with q₂ heap ⟨answer, unlocked⟩
    replace free := unlocked
    replace ask := ask.same (m' := heap) (by region)
    by_cases over : (F.checker period threshold).endTime ≤ (medianTimePast (h :: y :: l) : Int)
    · rw [ite_eq_left ((SoftFork.end_le below).mp over)] at answer
      step_log 0x5f76a8#64 0x5f76c0#64
      go_run
      go_return
      exact ⟨by rw [deploymentStep, ite_eq_left ⟨by simpa using quick, over⟩]; rfl, trivial, free⟩
    · rw [ite_eq_right fun ended => over ((SoftFork.end_le below).mpr ended)] at answer
      go_run 836
      refine leads_stepOpen (m := m) libs' call' ready spill ?_ ?_ ?_ ?_ ?_ fun dead => over dead.2
      · step_close
      · simp only [↓readPut]
      · simp only [↓readPut]
      · simp only [↓readPut]
      · simp only [readMemory, blocks]
        exact loaded_word (by omega)

end BtcLean.Impl.ISA.RV64.Chain
