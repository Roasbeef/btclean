import BtcLean.Impl.ISA.Spend.KeyHashVerifierDecision
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRemoval
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRemoval

/-!
  # The two actual removal calls on a successful parse

  The base verifier receives the selected transaction and passes
  the original complete signature to removeSignature. The parser's
  nil result selects this path. Both error paths retain their real
  Execute returns and the Script verdict.

  Checked claims:
  * Every successful parse reaches both measured removal entries.
  * The full flags, input index and transaction are still available.
  * The original Script verdict remains the parser-error nil test.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {body : TxBody}
  {ok : Bool} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- Both handlers continue on the measured interface. An error
returns from Execute and a nil tag reaches removeSignature with
the original transaction embedded in the selected engine. -/
structure RemovalsReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token) (method : UInt8)
    (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State)
    (rf : Btcd.RiscV.State) (xf : X86.State) (ok : Bool) : Prop where
  /-- The RV64 handler reaches its next call with the same engine. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y c d j k,
        RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧
        RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d ∧
        RV64.EngineWitness.WithWitness.HandlerRoute mr flags i signature key method p d j k ∧
        (j.regs 13 = 0 → ∃ next,
          RV64.EngineWitness.WithWitness.RemovalReached mr flags i hash signature p k next ∧
          readLE next.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
          TxFixture.BodyAt next.mem (p.regs 16 + 8) i body) ∧
        RV64.EngineWitness.KeyHash.ClassifiedThrough signature key j k fun e =>
          ∃ f last, RV64.EngineWitness.KeyHash.SigStep mr i sig hash rf e f last
            (RV64.EngineWitness.WithWitness.registers flags i (payToPubKeyHashScript hash))
            (btcdFlagArgument flags) ∧
            RV64.EngineWitness.WithWitness.ParseErrorReturn mr last ok
  /-- The x86-64 handler reaches its next call with the same engine. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ w y c d j k,
      X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v w ∧
      X86.EngineWitness.KeyHash.VerifierSelected q w y ∧
      X86.EngineWitness.WithWitness.VerifierResult mx flags i signature key method q y c d ∧
      X86.EngineWitness.WithWitness.HandlerRoute mx flags i signature key method q d j k ∧
      (j.regs 7 = 0 → ∃ next,
        X86.EngineWitness.WithWitness.RemovalReached mx flags i hash signature q k next ∧
        readLE next.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt next.mem (q.regs 9 + 8) i body) ∧
      X86.EngineWitness.KeyHash.ClassifiedThrough signature key j k fun e =>
        ∃ f last, X86.EngineWitness.KeyHash.SigStep mx i sig hash xf e f last
          (X86.EngineWitness.WithWitness.registers flags i (payToPubKeyHashScript hash))
          (btcdFlagArgument flags) ∧
          X86.EngineWitness.WithWitness.ParseErrorReturn mx last ok

/-- Each parser reply follows its selected branch through the public
error return or the linked base verifier and removal call. The same
engine and transaction supply the arguments on both machines. -/
theorem TerminalsReached.remove
    (done : TerminalsReached mr mx flags body i sig hash signature key method p q a b rf xf ok)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    RemovalsReached mr mx flags body i sig hash signature key method p q a b rf xf ok := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  obtain ⟨rd, xd⟩ := run.digestImages
  constructor
  · apply done.rvPath.continueWith
    rintro u ⟨w, y, c, d, j, k, result, choice, back, route, _, _, terminal⟩
    refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal⟩ := route.remove back choice result parser.rvCall calls.rvCall
      (RV64.EngineWitness.KeyHash.legacyInstalledIn ri) rd seq size good
    refine ⟨next, removal, ?_⟩
    rw [parser.rvCall.engine]
    exact ⟨removal.fields.argument,
      run.rvCaller.embedded removal.fields
        (RV64.EngineWitness.KeyHash.transactionKept removal.kept)⟩
  apply done.xPath.continueWith
  rintro u ⟨w, y, c, d, j, k, result, choice, back, route, _, _, terminal⟩
  refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal⟩ := route.remove back choice result parser.xCall calls.xCall check.xPath
    (X86.EngineWitness.KeyHash.legacyInstalledIn xi) xd seq size good
  refine ⟨next, removal, ?_⟩
  rw [parser.xCall.engine]
  exact ⟨removal.fields.argument,
    run.xCaller.embedded removal.fields (X86.EngineWitness.KeyHash.transactionKept removal.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
