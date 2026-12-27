import BtcLean.Impl.ISA.RV64.Chain.BtcdStepLocked
import BtcLean.Impl.ISA.RV64.Chain.BtcdStepStarted

/-!
  # btcd's change of a soft fork state on RV64

  `thresholdStateTransition` gives the state behind the last block of a period.

  Checked claims:
  * `leads_step`: the new state is the state of the rules. The function only changes the spill
    area and the lock of the index, and it releases the lock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader}
  {t o g g' d b i : Word} {f : List (BitVec 8) → Word} {n period threshold : Nat} {F : SoftFork}

/-- The state behind the last block of a period. -/
theorem leads_step {s : ThresholdState} (libs : StepLibs G S V t o g g') (code : VoteCode G m)
    (call : StepCall G S V T f n F d b i period threshold h y l r m)
    (state : r 10 = BitVec.ofNat 64 (stateCode s))
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)]
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96) (36 * G.fee + 352))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStepBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStepBase, r, m⟩ [(r 2 + 8#64, 40), (i + 40#64, 4)]
        (36 * G.fee + 352) fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (deploymentStep (F.checker period threshold) F.speedy
            s (h :: y :: l) (l.length + 2))) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  cases s with
  | defined => exact leads_stepDefined libs code call state ready spill
  | started => exact leads_stepStarted libs code call state ready spill
  | lockedIn => exact leads_stepLocked libs code call state ready spill
  | active => exact leads_stepDone code call state (.inl rfl) ready spill
  | failed => exact leads_stepDone code call state (.inr rfl) ready spill

end BtcLean.Impl.ISA.RV64.Chain
