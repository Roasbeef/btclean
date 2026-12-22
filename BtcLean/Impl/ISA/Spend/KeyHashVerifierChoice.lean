import BtcLean.Impl.ISA.Spend.KeyHashParserDecision
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagChoice
import BtcLean.Impl.ISA.X86.EngineWitnessFlagChoice

/-!
  # The enclosing btcd verifier branches on the returned interface

  A nil parser interface selects the active program and the shortened
  signature. An error selects the branch that will clear the result.
  Both cases use the same selected transaction and locking script.

  Checked claims:
  * Every service response reaches the record branch on both targets.
  * Each branch retains the original script, flag word and transaction.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- Each actual parser return reaches the appropriate enclosing branch
with both script slots, the same transaction and the original flag word. -/
structure ChoicesReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The RV64 service calls, parser and branch belong to one execution. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y, RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧ VerifierScript y.mem ∧
        readLE y.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt y.mem (p.regs 16 + 8) i body
  /-- The x86-64 service calls, parser and branch belong to one execution. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ w y, X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v w ∧
      X86.EngineWitness.KeyHash.VerifierSelected q w y ∧ VerifierScript y.mem ∧
      readLE y.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt y.mem (q.regs 9 + 8) i body

/-- The actual flags and script pair survive the record selection for
every pair of responses at the two reached service calls. -/
theorem ResultsReached.choose
    (results : ResultsReached mr mx flags body i signature key method p q a b)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ChoicesReached mr mx flags body i signature key method p q a b := by
  constructor
  · apply results.rvPath.continueWith
    rintro u ⟨w, result, _, flags, tx⟩
    obtain ⟨y, choice, script, _, _⟩ := result.choose parser.rvCall calls.rvCall check.rvPath
      run.rvPath seq size
    refine ⟨w, y, result, choice, script, ?_⟩
    rw [choice.mem]
    exact ⟨flags, tx⟩
  apply results.xPath.continueWith
  rintro u ⟨w, result, _, flags, tx⟩
  obtain ⟨y, choice, script, _, _⟩ := result.choose parser.xCall calls.xCall check.xPath
    run.xPath seq size
  refine ⟨w, y, result, choice, script, ?_⟩
  rw [choice.mem]
  exact ⟨flags, tx⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
