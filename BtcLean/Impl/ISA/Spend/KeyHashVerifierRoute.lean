import BtcLean.Impl.ISA.Spend.KeyHashVerifierRecord
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRoute
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute

/-!
  # The CHECKSIG calls selected by the two returned records

  The two copies retain each parser's interface. Success calls
  sigVerifier.Verify with the original engine and the measured
  slices. Failure reaches the explicit allocation and classifier
  requests and then the Boolean test, without invoking the verifier.

  Checked claims:
  * For every parser response both actual callers reach the selected call.
  * The two nil tests agree and either error implies Script rejection.
  * Success reaches both linked verifier entries with their saved links.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p a : Btcd.RiscV.State} {x xz xf g q b : X86.State}

/-- The CHECKSIG copies and call setup preserve the selected transaction
and engine while choosing a branch for each complete parser response. -/
structure RoutesReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (method : UInt8) (p : Btcd.RiscV.State) (q : X86.State)
    (a : Btcd.RiscV.State) (b : X86.State) : Prop where
  /-- The RV64 handler reaches its next call with the same engine. -/
  rvPath : RV64.EngineWitness.KeyHash.ParsedWith (btcdFlagArgument flags)
    p a method signature key fun u =>
      ∃ w y c d j k,
        RV64.EngineWitness.WithWitness.ParserResult mr flags i signature key method p u w ∧
        RV64.EngineWitness.KeyHash.VerifierSelected p w y ∧
        RV64.EngineWitness.WithWitness.VerifierResult mr flags i signature key method p w y c d ∧
        RV64.EngineWitness.WithWitness.HandlerRoute mr flags i signature key method p d j k ∧
        readLE k.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
        TxFixture.BodyAt k.mem (p.regs 16 + 8) i body
  /-- The x86-64 handler reaches its next call with the same engine. -/
  xPath : X86.EngineWitness.KeyHash.Parsed q b method signature key fun v =>
    ∃ w y c d j k,
      X86.EngineWitness.WithWitness.ParserResult mx flags i signature key method q v w ∧
      X86.EngineWitness.KeyHash.VerifierSelected q w y ∧
      X86.EngineWitness.WithWitness.VerifierResult mx flags i signature key method q y c d ∧
      X86.EngineWitness.WithWitness.HandlerRoute mx flags i signature key method q d j k ∧
      readLE k.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
      TxFixture.BodyAt k.mem (q.regs 9 + 8) i body

/-- Both actual constructor returns resume their callers, which copy
the records and call the verifier or the parse-error allocator. -/
theorem RecordsReached.route
    (records : RecordsReached mr mx flags body i signature key method p q a b)
    (parser : ParserReached mr mx flags body i signature key r g p q)
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x) :
    RoutesReached mr mx flags body i signature key method p q a b := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  obtain ⟨rd, xd⟩ := run.digestImages
  constructor
  · apply records.rvPath.continueWith
    rintro u ⟨w, y, c, d, result, choice, back, _⟩
    obtain ⟨j, k, route⟩ := back.route choice result parser.rvCall calls.rvCall check.rvPath ri rd
    refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_⟩
    rw [parser.rvCall.engine]
    exact ⟨route.fields.argument,
      run.rvCaller.embedded route.fields (RV64.EngineWitness.KeyHash.transactionKept route.kept)⟩
  apply records.xPath.continueWith
  rintro u ⟨w, y, c, d, result, choice, back, _⟩
  obtain ⟨j, k, route⟩ := back.route choice result parser.xCall calls.xCall check.xPath xi xd
  refine ⟨w, y, c, d, j, k, result, choice, back, route, ?_⟩
  rw [parser.xCall.engine]
  exact ⟨route.fields.argument,
    run.xCaller.embedded route.fields (X86.EngineWitness.KeyHash.transactionKept route.kept)⟩

/-- Either error implies that the selected Script input fails. Both
successful calls use the measured verifier addresses and links. -/
theorem EncodingDecision.routeAgreement {coins : List Coin} {tx : Tx} {coin : Coin}
    {d j k : Btcd.RiscV.State} {f l n : X86.State}
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (rc : RV64.EngineWitness.WithWitness.HandlerRoute mr flags i signature key method p d j k)
    (xc : X86.EngineWitness.WithWitness.HandlerRoute mx flags i signature key method q f l n) :
    (j.regs 13 = 0 ↔ l.regs 7 = 0) ∧
    (j.regs 13 ≠ 0 ∨ l.regs 7 ≠ 0 → scriptCheck flags coins i tx = false) ∧
    (j.regs 13 = 0 → k.pc = btcdRV64SigVerifierVerifyBase ∧
      k.regs 1 = btcdRV64OpcodeCheckSigBase + 2048 ∧ n.pc = btcdAMD64SigVerifierVerifyBase ∧
      readLE n.mem X86.EngineWitness.KeyHash.issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331) := by
  have iff := rc.classified.1.trans xc.classified.1.symm
  refine ⟨iff, ?_, ?_⟩
  · intro err
    apply path.failedParse
    have bad := err.elim (fun h => mt rc.classified.1.mpr h) (fun h => mt xc.classified.1.mpr h)
    by_cases good : keyParses key.data = true
    · exact Or.inr (Bool.eq_false_iff.mpr fun ok => bad ⟨good, ok⟩)
    exact Or.inl (Bool.eq_false_iff.mpr good)
  intro good
  have rv := rc.route.arm
  have x := xc.route.arm
  rw [ite_eq_left good] at rv
  rw [ite_eq_left (iff.mp good)] at x
  exact ⟨rv.1, rv.2.1, x.1, (xc.payload (iff.mp good)).1⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
