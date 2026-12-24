import BtcLean.Impl.ISA.X86.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParserResult

/-!
  # The x86-64 verifier returns through the original parser frame

  The linked verifier and constructor restore the CHECKSIG caller using
  the live parser fields. A parse failure leads to the classified error
  and the physical false-result step.

  Checked claims:
  * The verifier returns the actual parser result through the constructor.
  * The handler classifies the returned tag and restores its activation.
  * Every classified error reaches the checked false-result step.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate)
open RV64.NewEngine (SliceAt)
open RV64.Execute (Locked)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method op : UInt8}
  {m left right : Memory} {s z a t p u w y b d q r : State} {flags : Script.Flags}
  {sig pk hash : List UInt8}

/-- The shared parser frame and selected branch restore the linked
verifier and constructor with their actual success or error record. -/
theorem ParserResult.buildWithFrame (result : ParserResult m flags i signature key method p u w)
    (choice : VerifierSelected p w y)
    (parser : ParserReturnFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (data : Segment.Installed m verifierData) :
    ∃ b d, VerifierResult m flags i signature key method p y b d := by
  have code := (parser.code (base := btcdAMD64ParseBaseSigVerifierBase)
    (bytes := btcdAMD64ParseBaseSigVerifier) 4 rfl).after result.run.start.1.kept
  rw [← result.run.regs.2.2.2.2.2.2.2.1, ← choice.mem] at code
  obtain ⟨_, _, base⟩ := verifier.path
  obtain ⟨b, back⟩ := choice.returnsWith result.run parser.path parser.engine base code
  obtain ⟨_, _, _, ret, _⟩ := choice.callerWith result.run parser.path base
  have initial := verifier.loaded.base.after (parser.path.kept.trans (back.kept choice result.run))
  obtain ⟨d, done⟩ := back.constructWith ret initial
  have kept := parser.kept.trans (done.kept back choice result.run)
  refine ⟨b, d, back, done, done.accepted back choice result.run,
    done.payload back choice result.run, ?_, parseIssue data kept, ?_, kept⟩
  · intro error
    obtain ⟨tag, ptr⟩ := done.failed back choice result.run error
    exact ⟨tag, ptr, done.empty error⟩
  apply parser.fields.after
  intro addr n read
  exact done.through back choice result.run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))

/-- The returned verifier and live parser frame reach the handler's
actual classification with its original charge and caller fields. -/
theorem VerifierResult.routeWithFrame (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserReturnFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk)) :
    ∃ q r, HandlerRoute m flags i signature key method p d q r := by
  have data := parserData images
  have code := routeCode digest data (routeExtras images)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨q, copy⟩ := back.built.resumeWith back.record choice result.run verifier.path
    parser.path verifier.loaded call
  have kept := back.kept.trans copy.kept
  obtain ⟨r, run⟩ := copy.route (code.after kept)
  have both := run.classifiedWith copy back.built back.record choice result.run verifier.path
    parser.path parser.kept parser.guard call data
  refine ⟨q, r, copy, run, both,
    fun ok => (run.receiver copy back.built back.record choice result.run ok).2,
    ?_, kept.trans run.kept⟩
  apply back.fields.after
  intro addr n read
  refine (run.frame _ _ (read.apart ?_ ?_)).trans (copy.frame _ _ (read.apart ?_ ?_))
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Every classified parse error reaches the linked false-result step
using the original parser frame and CHECKSIG activation. -/
theorem HandlerRoute.stepWithFrame
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserReturnFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ClassifiedThrough signature key q r fun e =>
      ∃ f last, SigStep m i sig hash a e f last
        (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  apply route.classified.extend
  intro scratch temp v c x e issue fresh site answer skip
  have orig := skip.originWith answer site fresh issue route.route route.copy back.built
    back.record choice result.run verifier.path parser.path
    ⟨parser.fields.taproot, parser.fields.argument⟩ call
  have fixed : SigConstructor m (registers flags i (Script.payToPubKeyHashScript hash)) sig a.mem :=
    ⟨s, start, check.fixed, check.reset⟩
  obtain ⟨f, last, step⟩ := skip.stepWith orig (btcdFlagArgument_nullFailX86 flags)
    call size check.loaded fixed ok
  exact ⟨f, last, step⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
