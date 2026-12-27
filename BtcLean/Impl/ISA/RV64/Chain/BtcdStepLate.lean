import BtcLean.Impl.ISA.RV64.Chain.BtcdStepCount

/-!
  # A period with too few votes in btcd on RV64

  If a period has too few votes, then a "speedy" soft fork fails at the end of the vote. All
  other forks wait for the next period, and the function writes the share of the votes to the
  log.

  Checked claims:
  * `leads_stepLate`: the new state is `failed` or `started`, as the rules say.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

/-- Give the floating-point registers their numbers. -/
macro (name := goFloatTactic) "go_float" : tactic =>
  `(tactic| simp only [double, Nat.reduceAdd, ↓readPut, readKnown, readMemory])

set_option maxRecDepth 65536 in
/-- The function converts the count of the votes and asks for the threshold. -/
private theorem leads_stepQuorum {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (3 * G.fee)) :
    Leads G.p G.lib ⟨0x2ec9c4#64, q, heap⟩ fun s =>
      s.pc = 0x2ec9da#64 ∧ StepRun G S d b i r s.regs m s.mem (3 * G.fee) := by
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, -, blocks, -⟩ := call
  step_open run
  step_facts
  go_run 1228
  go_float
  generalize toDouble _ = number
  go_run 1230
  simp only [double, Nat.reduceAdd, ↓readPut] at jumps votes header index work time ⊢
  go_run
  go_call leads_votes (window := window) votes (fork := fork) with q₁ heap needed'
  · exact ask.same (by region)
  replace ask := ask.same (m' := heap) (by region)
  replace free := free_same (m' := heap) free (by region)
  clear needed'
  refine .done ⟨rfl, ?_⟩
  dsimp only
  step_close

set_option maxRecDepth 65536 in
/-- The vote goes on. The function writes the share of the votes to the log. -/
private theorem leads_stepWrite {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (run : StepRun G S d b i r q m heap (3 * G.fee)) :
    Leads G.p G.lib ⟨0x2ec9da#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = 1#64 ∧ q 11 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨libs, bulk, logs, debug, trace⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, -, blocks, -⟩ := call
  step_open run
  step_facts
  have shown₃ := trace.shown'
  have own₃ := trace.own'
  have method₃ := trace.method
  have rt := libs.rt
  have flag := rt.flag
  go_run
  go_call libs.rt.newObject _ _ _ 32 8 with q₂ heap ⟨fresh, obj, zeros⟩
  clear zeros
  replace free := free_same (m' := heap) free (by region)
  go_run 1290
  go_float
  generalize toDouble _ = needed
  go_run 1292
  go_float
  go_run 1296
  go_float
  generalize ratio _ _ = share
  go_run 1300
  go_float
  go_run
  go_call libs.rt.convT64 _ _ _ with q₃ heap ⟨some, held, unseen, box, value⟩
  replace free := free_same (m' := heap) free (by region)
  go_run
  go_meet 0x2eca42 [13, 10] with q₄ heap
  replace free := free_same (m' := heap) free (by region)
  go_run
  rw [even_target _ trace.even]
  go_hold (Within.part numbers' (by region : Part (0x5e53e8#64, 1) _))
  go_call trace.call _ _ _ [(0x5e53e8#64, 1), (q₃ 10, 8)] 2 with q heap ⟨⟩
  · simp only [Nat.reduceMul]
    region
  · intro j lt
    interval_cases j
    all_goals simp only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd,
      readMemory, BitVec.add_zero]
    · exact .inl (.state (by region) (by region))
    · exact .inl (.number _ 8 (by decide) (by region) (by region))
  replace free := free_same (m' := heap) free (by region)
  go_run
  go_return
  exact ⟨trivial, trivial, free⟩

/-- The vote goes on. -/
private theorem leads_stepShare {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (3 * G.fee)) :
    Leads G.p G.lib ⟨0x2ec9c4#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = 1#64 ∧ q 11 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) :=
  (leads_stepQuorum libs call ready spill run).bind fun ⟨_, _, _⟩ ⟨at_, run⟩ => by
    cases at_
    exact leads_stepWrite libs call ready run

set_option maxRecDepth 65536 in
/-- The period has too few votes. -/
theorem leads_stepLate {q : Nat → Word} {heap : Memory} (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (18 * G.fee + 176)) :
    Leads G.p G.lib ⟨0x2ec920#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (if F.speedy = true ∧
            (F.checker period threshold).endTime ≤ (medianTimePast (h :: y :: l) : Int) then
              .failed else .started)) ∧ q 11 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  have libs' := libs
  have call' := call
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, -, blocks, -⟩ := call
  step_open run
  step_facts
  have below := medianTimePast_lt (h := h) (y :: l)
  go_run
  go_call leads_speedy votes (fork := fork) with q₁ heap fast
  replace free := free_same (m' := heap) free (by region)
  replace ask := ask.same (m' := heap) (by region)
  by_cases quick : F.speedy = true
  · rw [quick, ite_eq_left rfl] at fast
    go_run
    go_call leads_voteEnded bulk libs (code := ⟨jumps, votes, header, index, work, time⟩) site
      fork with q₂ heap ⟨answer, unlocked⟩
    replace free := unlocked
    replace ask := ask.same (m' := heap) (by region)
    by_cases over : (F.checker period threshold).endTime ≤ (medianTimePast (h :: y :: l) : Int)
    · rw [ite_eq_left ((SoftFork.end_le below).mp over)] at answer
      rw [ite_eq_left ⟨quick, over⟩]
      step_log 0x5e53e8#64 0x5e5400#64
      go_run
      go_return
      exact ⟨rfl, trivial, free⟩
    · rw [ite_eq_right fun ended => over ((SoftFork.end_le below).mpr ended)] at answer
      rw [ite_eq_right fun both => over both.2]
      go_run 1220
      refine leads_stepShare (m := m) libs' call' ready spill ?_
      step_close
  · rw [ite_eq_right quick] at fast
    rw [ite_eq_right fun both => quick both.1]
    go_run 1220
    refine leads_stepShare (m := m) libs' call' ready spill ?_
    step_close

end BtcLean.Impl.ISA.RV64.Chain
