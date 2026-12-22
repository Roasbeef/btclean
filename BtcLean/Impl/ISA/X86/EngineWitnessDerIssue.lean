import BtcLean.Impl.ISA.X86.EngineWitnessDerCopied
import BtcLean.Impl.ISA.X86.EngineWitnessIssueReply

/-!
  # The x86-64 allocation for a typed DER error

  CHECKSIG saves the two words of the script-error interface. The
  allocation uses the pinned 24-byte descriptor, independently of any
  generic parse failure.

  Checked claims:
  * The saved source is the measured table and conversion box.
  * The allocator supplies a distinct fresh target for every scratch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)
open Btcd.RiscV (readLE_store64)

variable {fault : DerFailure} {d q r : State}

/-- The linked handler saves the script-error interface before it
requests the target of the following errors.As call. -/
structure DerIssue (fault : DerFailure) (q r : State) : Prop where
  /-- The linked branch and allocation call use this copied pair. -/
  route : Routed q r
  /-- This is the actual error arm of the route. -/
  issue : IssueCall q r
  /-- The CALL pushes the checked allocation continuation. -/
  link : readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2245
  /-- The handler saves the script-error table for the classifier. -/
  tag : readLE r.mem (issueSP + 384) 8 = btcdAMD64ErrorITabBase
  /-- The handler saves the converted object's pointer separately. -/
  object : readLE r.mem (issueSP + 728) 8 = window 5
  /-- The conversion's three fields remain available. -/
  fields : ErrorAt r.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- The current goroutine has its original guard. -/
  guard : readLE r.mem (0x6000 + 16) 8 = 0x7000

/-- On the selected DER failure the checked handler reaches allocation
with both interface words and the three-field box intact. -/
theorem DerCopied.request (copied : DerCopied m fault signature a d q)
    (code : RouteCode m) : ∃ r, DerIssue fault q r := by
  obtain ⟨r, route⟩ := copied.copy.route (code.after copied.kept)
  have issue := route.arm
  rw [ite_eq_right (by rw [copied.pair.1]; decide)] at issue
  refine ⟨r, route, issue, ?_, ?_, ?_, copied.fields.after route.frame
    (separate (by decide) (by decide) (by decide)),
    (route.frame _ _ (separate (by decide) (by decide) (by decide))).trans copied.guard⟩
  all_goals
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [issue.2.2, savedIssue, DisjointRead.read_store, readLE_store64,
        copied.pair.1, copied.pair.2]

/-- The allocation accepts arbitrary private scratch and returns the
fresh target through the handler's actual saved continuation. -/
theorem DerIssue.allocate (run : DerIssue fault q r) (scratch : Memory) :
    ∃ v, FreshIssue scratch r v :=
  run.route.serve run.issue run.link run.guard scratch

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
