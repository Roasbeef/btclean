import BtcLean.Impl.ISA.RV64.Chain.BtcdStepDefined

/-!
  # The states behind the vote in btcd on RV64

  A soft fork that is locked in becomes active at the first period whose height is not below
  the minimum activation height. The states `active` and `failed` do not change.

  Checked claims:
  * `leads_stepLocked`: the state behind the state `lockedIn`.
  * `leads_stepDone`: the states `active` and `failed` stay.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

set_option maxRecDepth 65536 in
/-- The state behind the state `lockedIn`. -/
theorem leads_stepLocked (libs : StepLibs G S V t o g g') (code : VoteCode G m)
    (call : StepCall G S V T f n F d b i period threshold h y l r m) (state : r 10 = 2#64)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStepBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            .lockedIn (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, ask, blocks, free⟩ := call
  step_facts
  have node := chain.1
  go_start 96
  go_run
  go_call leads_eligible votes (fork := fork) with q₁ heap answer
  · exact ask.same (by region)
  replace free := free_same (m' := heap) free (by region)
  change Leads _ _ _ (Returned _ _ _ _ fun q heap => q 10 = BitVec.ofNat 64 (stateCode
    (if F.lowest ≤ l.length + 2 then .active else .lockedIn)) ∧ _)
  simp only [List.length_cons] at answer
  by_cases high : F.lowest ≤ l.length + 2
  · rw [ite_eq_left (by omega)] at answer
    rw [ite_eq_left high]
    step_log 0x5f76b0#64 0x5f76b8#64
    go_run
    go_return
    exact ⟨rfl, trivial, free⟩
  · rw [ite_eq_right (by omega)] at answer
    rw [ite_eq_right high]
    step_log 0x5f76b0#64 0x5f76b0#64
    go_run
    go_return
    exact ⟨rfl, trivial, free⟩

set_option maxRecDepth 65536 in
/-- The states `active` and `failed` stay. -/
theorem leads_stepDone {s : ThresholdState} (code : VoteCode G m)
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (state : r 10 = BitVec.ofNat 64 (stateCode s)) (done : s = .active ∨ s = .failed)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStepBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            s (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  have free := call.free
  have lock := call.site.lock
  clear call
  rcases done with rfl | rfl
  · change r 10 = 3#64 at state
    go_start 96
    go_run
    go_return
    exact ⟨rfl, trivial, free_same free (by region)⟩
  · change r 10 = 4#64 at state
    go_start 96
    go_run
    go_return
    exact ⟨rfl, trivial, free_same free (by region)⟩

end BtcLean.Impl.ISA.RV64.Chain
