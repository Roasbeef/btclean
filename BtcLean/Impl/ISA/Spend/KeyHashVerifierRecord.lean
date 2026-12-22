import BtcLean.Impl.ISA.Spend.KeyHashVerifierChoice
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRecord
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRecord

/-!
  # Both btcd verifier constructors return to the selected CHECKSIG

  The nested parser and constructor RETs preserve either the actual
  base-verifier record or the error and a cleared result. The script
  verdict remains open when both ECDSA inputs parse successfully.

  Checked claims:
  * Both opcode continuations see the original transaction and flags.
  * The two constructor errors are nil together. Either non-nil error
    implies rejection by independent Script on the selected spend.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- Both measured verifier constructor returns resume CHECKSIG with
the original flag word, selected transaction and actual result records. -/
structure RecordsReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The RV64 handler resumes at the instruction following its original call. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y c d, RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧
        RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d ∧
        d.pc = btcdRV64OpcodeCheckSigBase + 1728 ∧
        readLE d.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt d.mem (p.regs 16 + 8) i body
  /-- The x86-64 handler resumes at the instruction following its original call. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ w y c d, X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v w ∧
      X86.EngineWitness.KeyHash.VerifierSelected q w y ∧
      X86.EngineWitness.WithWitness.VerifierResult mx flags i signature key method q y c d ∧
      d.pc = btcdAMD64OpcodeCheckSigBase + 2010 ∧
      readLE d.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt d.mem (q.regs 9 + 8) i body

/-- The selected parser branches produce the measured constructor
returns with the same transaction, regardless of service scratch. -/
theorem ChoicesReached.build
    (choices : ChoicesReached mr mx flags body i signature key method p q a b)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x) :
    RecordsReached mr mx flags body i signature key method p q a b := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  constructor
  · apply choices.rvPath.continueWith
    rintro u ⟨w, y, result, choice, _⟩
    obtain ⟨c, d, back⟩ := result.build choice parser.rvCall
      (RV64.EngineWitness.WithWitness.parserData ri)
    refine ⟨w, y, c, d, result, choice, back, back.built.2.1, ?_⟩
    rw [parser.rvCall.engine]
    exact ⟨back.fields.argument,
      run.rvCaller.embedded back.fields (RV64.EngineWitness.KeyHash.transactionKept back.kept)⟩
  apply choices.xPath.continueWith
  rintro u ⟨w, y, result, choice, _⟩
  obtain ⟨c, d, back⟩ := result.build choice parser.xCall calls.xCall
    (X86.EngineWitness.WithWitness.parserData xi)
  refine ⟨w, y, c, d, result, choice, back, back.built.pc, ?_⟩
  rw [parser.xCall.engine]
  exact ⟨back.fields.argument,
    run.xCaller.embedded back.fields (X86.EngineWitness.KeyHash.transactionKept back.kept)⟩

/-- The two verifier constructors agree on nil. A parse error returned
by either constructor excludes acceptance by the selected Script rule. -/
theorem EncodingDecision.verifierAgreement {coins : List Coin} {tx : Tx} {coin : Coin}
    {w y c d : Btcd.RiscV.State} {j k l : X86.State}
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (rc : RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d)
    (xc : X86.EngineWitness.WithWitness.VerifierResult mx flags i signature key method q j k l) :
    (d.regs 10 = 0 ↔ l.regs 0 = 0) ∧
    (d.regs 10 ≠ 0 ∨ l.regs 0 ≠ 0 → scriptCheck flags coins i tx = false) := by
  refine ⟨rc.accepted.trans xc.accepted.symm, ?_⟩
  intro err
  apply path.failedParse
  have bad := err.elim (fun h => mt rc.accepted.mpr h) (fun h => mt xc.accepted.mpr h)
  by_cases good : keyParses key.data = true
  · exact Or.inr (Bool.eq_false_iff.mpr fun ok => bad ⟨good, ok⟩)
  exact Or.inl (Bool.eq_false_iff.mpr good)

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
