import BtcLean.Impl.ISA.Spend.KeyHashParseAnswers
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParserResult
import BtcLean.Impl.ISA.X86.EngineWitnessFlagParserResult

/-!
  # The actual btcd byte parser returns and their linked error interfaces

  The key test and optional signature parse select real branches
  of parseBaseSigAndPubkey. The two checked returns reach their
  enclosing verifiers. A zero method byte remains distinguishable
  from an error by the separately returned interface.

  Checked claims:
  * Every continuation returns through its original link with the same
    flags and embedded transaction.
  * The method words agree and the error interfaces are nil together.
  * Either non-nil interface implies rejection by independent Script.

  The enclosing verifier and public Execute have not yet returned.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv r p a u w : Btcd.RiscV.State} {x g q b v y : X86.State}

/-- Every selected parser continuation retires its return instruction,
retains its receiver and reaches the actual link in the enclosing verifier. -/
structure ResultsReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The RV64 response and checked return keep the selected transaction. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w, RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        w.pc = btcdRV64ParseBaseSigVerifierBase + 134 ∧
        readLE w.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt w.mem (p.regs 16 + 8) i body
  /-- The x86-64 response and checked return keep the selected transaction. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ y, X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v y ∧
      y.pc = btcdAMD64ParseBaseSigVerifierBase + 118 ∧
      readLE y.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt y.mem (q.regs 9 + 8) i body

/-- Every computed response selects the linked parser return on
both architectures with the actual file-backed error still installed. -/
theorem AnswersReached.returns
    (answered : AnswersReached mr mx flags body i signature key method p q a b)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x) :
    ResultsReached mr mx flags body i signature key method p q a b := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  constructor
  · apply answered.rvPath.continueWith
    rintro u ⟨exit, flags, tx⟩
    obtain ⟨w, result⟩ := exit.returns parser.rvCall ri
    refine ⟨w, result, result.run.regs.1, ?_⟩
    rw [result.run.regs.2.2.2.1]
    exact ⟨flags, tx⟩
  apply answered.xPath.continueWith
  rintro v ⟨exit, flags, tx⟩
  obtain ⟨y, result⟩ := exit.returns parser.xCall xi
  refine ⟨y, result, result.run.regs.1, ?_⟩
  rw [result.run.regs.2.2.2.2.2.2.2.1]
  exact ⟨flags, tx⟩

/-- For every pair of actual returns the method words match, both
error interfaces are nil together, and a non-nil interface on either
machine implies that Script rejects the selected spend. -/
theorem EncodingDecision.parserAgreement {coins : List Coin} {tx : Tx} {coin : Coin}
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (rc : RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w)
    (xc : X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v y) :
    w.regs 10 = y.regs 0 ∧ (w.regs 11 = 0 ↔ y.regs 3 = 0) ∧
    (w.regs 11 ≠ 0 ∨ y.regs 3 ≠ 0 → scriptCheck flags coins i tx = false) := by
  refine ⟨rc.value.trans xc.value.symm, rc.accepted.trans xc.accepted.symm, ?_⟩
  intro err
  apply path.failedParse
  by_cases keyOk : keyParses key.data = true
  · right
    apply Bool.eq_false_iff.mpr
    intro sigOk
    exact err.elim (fun h => h (rc.accepted.mpr ⟨keyOk, sigOk⟩))
      (fun h => h (xc.accepted.mpr ⟨keyOk, sigOk⟩))
  exact Or.inl (Bool.eq_false_iff.mpr keyOk)

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
