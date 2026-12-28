import BtcLean.Impl.ISA.RV64.Chain.BtcdStepLate

/-!
  # The end of a period of the vote in btcd on RV64

  Behind the loop the function compares the number of the votes with the threshold. With enough
  votes the soft fork is locked in.

  Checked claims:
  * `leads_stepJudge`: the new state is `lockedIn`, `failed` or `started`, as the rules say.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

/-- The threshold has 32 bits. -/
theorem quorum_small {a c : Word} (window : WindowAt G S c period threshold)
    (fork : ForkAt G S a c F) : (F.checker period threshold).threshold < 2 ^ 32 := by
  change (if F.votes = 0 then threshold else F.votes) < 2 ^ 32
  split
  · exact window.small.2
  · exact fork.small.2.1

/-- A number of 32 bits does not change if its upper half is cleared. -/
theorem cleared_word {n : Nat} (small : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 32 >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- The loop has counted the votes. -/
theorem leads_stepJudge {q : Nat → Word} {heap : Memory} {c : Nat}
    (libs : StepLibs G S V t o g g')
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (run : StepRun G S d b i r q m heap (18 * G.fee + 176)) (few : c ≤ period)
    (count : c = (F.checker period threshold).signalCount (h :: y :: l))
    (slot : readLE heap (r 2 + 18446744073709551584#64) 4 = BitVec.ofNat 64 c)
    (at12 : q 12 = 0x5ef650#64) (at13 : q 13 = r 13) :
    Leads G.p G.lib ⟨0x2f1896#64, q, heap⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (if (F.checker period threshold).threshold ≤
              (F.checker period threshold).signalCount (h :: y :: l) then .lockedIn
            else if (F.checker period threshold).endTime ≤ (medianTimePast (h :: y :: l) : Int) then
              .failed else .started)) ∧ q 11 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  have libs' := libs
  have call' := call
  obtain ⟨libs, bulk, logs, debug, -⟩ := libs
  obtain ⟨site, fork, window, chain, known, low, long, table, -, blocks, -⟩ := call
  step_open run
  step_facts
  have quorum := quorum_small window fork
  have small := window.small.1
  rw [← count]
  go_run
  go_call leads_votes (window := window) votes (fork := fork) with q₁ heap needed'
  replace ask := ask.same (m' := heap) (by region)
  replace free := free_same (m' := heap) free (by region)
  go_run
  rw [cleared_word quorum, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_eq_of_lt (a := (F.checker period threshold).threshold) (by omega)]
  refine leads_branch (fun less => ?_) fun enough => ?_
  · rw [ite_eq_right (show ¬(F.checker period threshold).threshold ≤ c by omega)]
    refine leads_stepLate (m := m) libs' call' ready spill ?_
    step_close
  · rw [ite_eq_left (show (F.checker period threshold).threshold ≤ c by omega)]
    step_log 0x5f76a8#64 0x5f76b0#64
    go_run
    go_return
    exact ⟨rfl, trivial, free⟩

end BtcLean.Impl.ISA.RV64.Chain
