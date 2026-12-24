import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRoute
import BtcLean.Impl.ISA.RV64.EngineWitnessSigRejected
import BtcLean.Impl.ISA.Spend.NullFailFlags

/-!
  # The RV64 public Execute return after a failed parse

  Both parser errors enter the same CHECKSIG bypass. The linked
  handler tests the flag word installed by NewEngine. NULLFAIL is
  clear, so the handler pushes a nil slice and returns to Step.

  Checked claims:
  * The proof uses the saved signature and parser frame for either key length.
  * Every pair of classifier scratch choices reaches the public
    return with error 10, a zero stack depth and the live heap intact.
  * Successful parses retain the checked call to the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r : State} {sig hash : List UInt8}

/-- The linked terminal conversions and actual public return preserve
the caller frame. The test on the returned error table agrees with
the supplied Boolean on this same execution. -/
def ParseErrorReturn (m : Memory) (last : State) (ok : Bool) : Prop :=
  ∃ before t, ViaErrors permissions (prior 5) (prior 5) respond last before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before t ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 false t ∧
    (t.regs 10 == 0) = ok

/-- The classified error follows the checked false-result path to the
original Execute caller for either public key length. -/
theorem HandlerRoute.terminalWithFrame
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : SignatureParserFrame m flags i signature t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ClassifiedThrough signature key q r fun e =>
      ∃ f last, SigStep m i sig hash a e f last
        (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        ParseErrorReturn m last false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  apply route.classified.extend
  intro scratch temp v c x e issue fresh site answer skip
  have keep := skip.retained answer site fresh issue
  have orig := route.copy.originWith back.built back.record choice result.run verifier.path
    parser.path parser.fields.argument call (e := e) keep
  obtain ⟨f, last, step⟩ :=
    skip.stepWith orig (btcdFlagArgument_nullFailRV64 flags) call check.loaded ok size
  obtain ⟨before, out, link, decode, ret, returned⟩ := step.rejectWith ok size
  exact ⟨f, last, step, before, out, link, decode, ret, returned, returned.2.2.2.2.2.2⟩

/-- A parse error for either field returns through the real Execute
epilogue for every permitted scratch value. The other arm reaches
the actual verifier call with its checked return link. -/
theorem HandlerRoute.terminal
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ClassifiedThrough signature key q r fun e =>
      ∃ f last, SigStep m i sig hash a e f last
        (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        ParseErrorReturn m last false :=
  route.terminalWithFrame back choice result parser.signatureFrame verifier check ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
