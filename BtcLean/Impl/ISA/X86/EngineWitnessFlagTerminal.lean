import BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute
import BtcLean.Impl.ISA.X86.EngineWitnessSigRejected
import BtcLean.Impl.ISA.Spend.NullFailFlags

/-!
  # The x86-64 public Execute return after a failed parse

  Both parser errors enter the same CHECKSIG bypass. The linked
  handler tests the flag word installed by NewEngine. NULLFAIL is
  clear, so the handler pushes a nil slice and returns to Step.

  Checked claims:
  * Every pair of classifier scratch choices reaches the public
    return with error 10, a zero stack depth and the live heap intact.
  * Successful parses retain the checked call to the verifier.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window prior)
open X86.NewEngine X86.Execute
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
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before t ∧
    X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false t ∧
    (t.regs 0 == 0) = ok

/-- A parse error for either field returns through the real Execute
epilogue for every permitted scratch value. The other arm reaches
the actual verifier call with its checked return link. -/
theorem HandlerRoute.terminal
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : PushSequence sig [signature, key])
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
  have orig := skip.originWith answer site fresh issue route.route route.copy back.built
    back.record choice result.run verifier.path parser.path
    ⟨parser.fields.taproot, parser.fields.argument⟩ call
  have fixed : SigConstructor m (registers flags i (Script.payToPubKeyHashScript hash)) sig a.mem :=
    ⟨s, start, check.fixed, check.reset⟩
  obtain ⟨f, last, step⟩ := skip.stepWith orig (btcdFlagArgument_nullFailX86 flags)
    call size check.loaded fixed ok
  obtain ⟨before, out, link, decode, ret, returned⟩ :=
    step.rejectWith (btcdFlagArgument_clean flags).2 ok seq size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := id returned
  exact ⟨f, last, step, before, out, link, decode, ret, returned, verdict⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
