import BtcLean.Impl.ISA.RV64.EngineWitnessDerCopied
import BtcLean.Impl.ISA.RV64.EngineWitnessIssueReply

/-!
  # The RV64 allocation for a typed DER error

  CHECKSIG saves the two words of the script-error interface. The
  allocation uses the pinned 24-byte descriptor, independently of any
  generic parse failure.

  Checked claims:
  * The saved source is the measured table and conversion box.
  * The allocator supplies a distinct fresh target for every scratch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)

variable {fault : DerFailure} {d q r : State}

/-- The linked handler saves the script-error interface before it
requests the target of the following errors.As call. -/
structure DerIssue (fault : DerFailure) (q r : State) : Prop where
  /-- The linked branch and allocation call use this copied pair. -/
  route : Routed q r
  /-- This is the actual error arm of the route. -/
  issue : IssueCall q r
  /-- The handler saves the script-error table for the classifier. -/
  tag : readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorITabBase
  /-- The handler saves the converted object's pointer separately. -/
  object : readLE r.mem (checkSigSP + 728) 8 = window 5
  /-- The conversion's three fields remain available. -/
  fields : ErrorAt r.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2
  /-- The current goroutine has its original guard. -/
  guard : readLE r.mem (0x6000 + 16) 8 = 0x7000

/-- The two interface spills fit entirely within the handler's own slots. -/
theorem derIssueFrame (issue : IssueCall q r) :
    Framed q.mem r.mem (checkSigSP + 384) 352 := by
  rw [issue.2]
  intro x n gap
  exact savedIssue_read _ _ _ _ (gap.storeField 0 8 (by decide))
    (gap.storeField 344 8 (by decide))

/-- On the selected DER failure the checked handler reaches allocation
with both interface words and the three-field box intact. -/
theorem DerCopied.request (copied : DerCopied m fault signature a d q)
    (code : RouteCode m) : ∃ r, DerIssue fault q r := by
  obtain ⟨r, route⟩ := copied.copy.route (code.after copied.kept)
  have issue := route.arm
  rw [ite_eq_right (by rw [copied.pair.1]; decide)] at issue
  have frame := derIssueFrame issue
  refine ⟨r, route, issue, ?_, ?_, copied.fields.after frame
    (separate (by decide) (by decide) (by decide)),
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans copied.guard⟩
  · rw [issue.2, (savedIssue_words ..).1, copied.pair.1]
  rw [issue.2, (savedIssue_words ..).2, copied.pair.2]

/-- The allocation accepts arbitrary private scratch and returns the
fresh target through the handler's actual saved continuation. -/
theorem DerIssue.allocate (run : DerIssue fault q r) (scratch : Memory) :
    ∃ v, FreshIssue scratch r v :=
  run.issue.serve run.guard scratch

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
