import BtcLean.Impl.ISA.Spend.KeyHashEncodingDecision
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagAnswers
import BtcLean.Impl.ISA.X86.EngineWitnessFlagAnswers

/-!
  # The two linked key tests and their parse responses

  Each key service reads the actual selected key. The linked key test
  requests a signature response only after key success. All service
  scratch choices are independent, including across architectures.

  Checked claims:
  * Both continuations retain the original flags and transaction.
  * Either failed parse excludes the independent Script signature verdict.
  * The signature response tests only the body before the saved method.

  The two crypto parser services use the existing explicit response
  model. The surrounding branch instructions are checked on linked bytes.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rf r p u a : Btcd.RiscV.State} {x xf g q v b : X86.State}

/-- Both linked key tests handle every response on the measured input.
The actual parser continuations keep the original engine and body. -/
structure AnswersReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The RV64 key branch and optional signature service keep all caller inputs. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun w =>
      RV64.EngineWitness.WithWitness.AnswerState mr flags i signature key method p w ∧
      readLE w.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt w.mem (p.regs 16 + 8) i body
  /-- The x86-64 key branch and optional signature service keep all caller inputs. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun w =>
    X86.EngineWitness.WithWitness.AnswerState mx flags i signature key method q w ∧
    readLE w.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
    TxFixture.BodyAt w.mem (q.regs 9 + 8) i body

/-- The actual key-parser requests determine the two key tests and,
on success, requests for the exact signature bytes before the method. -/
theorem KeyParserReached.answers
    (calls : KeyParserReached mr mx flags body i signature key method p q u v a b)
    (checked : EncodingReached mr mx flags body i signature key p q method u v)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (verifier : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    AnswersReached mr mx flags body i signature key method p q a b := by
  constructor
  · apply (calls.rvCall.answers checked.rvCall parser.rvCall seq).continueWith
    intro w exit
    rw [parser.rvCall.engine]
    exact ⟨exit, exit.fields.argument,
      run.rvCaller.embedded exit.fields (RV64.EngineWitness.KeyHash.transactionKept exit.kept)⟩
  apply (calls.xCall.answers parser.xCall verifier.xCall seq).continueWith
  intro w exit
  rw [parser.xCall.engine]
  exact ⟨exit, exit.fields.argument,
    run.xCaller.embedded exit.fields (X86.EngineWitness.KeyHash.transactionKept exit.kept)⟩

/-- Either failed parse makes the independent signature verdict false
for this matching spend, for every admitted consensus flag word. -/
theorem EncodingDecision.failedParse {coins : List Coin} {tx : Tx} {coin : Coin}
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    scriptCheck flags coins i tx = false := by
  rw [path.1, keyHashSignature_failedParse failed, Bool.false_and]

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
