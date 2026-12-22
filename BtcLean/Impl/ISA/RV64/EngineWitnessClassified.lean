import BtcLean.Impl.ISA.RV64.EngineWitnessClassifyResume

/-!
  # The RV64 CHECKSIG branch determined by parsing

  Checked claims:
  * The original tag is nil exactly when both parsers succeed.
  * Either parse failure reaches the false result for all scratch choices.
  * All prior heap objects and live caller reads survive the two services.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r q p e : State} {scratch temp : Memory}

/-- Beyond the argument slots the failed branch retains all registered
caller reads, except the two words used to save the interface. -/
theorem Skipped.read (endState : Skipped signature p e) (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v) (issue : IssueCall z r)
    {x : Word} {n : Nat} (lo : (checkSigSP + 40).toNat ≤ x.toNat)
    (hi : x.toNat + n ≤ issuePtr.toNat)
    (tag : DisjointRead (checkSigSP + 384) 8 x n)
    (obj : DisjointRead (checkSigSP + 728) 8 x n) :
    readLE e.mem x n = readLE z.mem x n := by
  rw [endState.mem, answer.read call fresh lo hi, issue.2, savedIssue_read _ _ _ _ tag obj]

/-- The checked and external edges on failure preserve all the live
transaction and image ranges outside the original frame. -/
theorem Skipped.kept (endState : Skipped signature p e) (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v) (route : Routed z r) :
    Core.Heap.Preserved live old 296 z.mem e.mem := by
  have hold := answer.kept
  rw [call.mem] at hold
  rw [endState.mem]
  exact (route.kept.trans (issueExternal fresh.caller.2.2.2)).trans hold

/-- Parsing selects the verifier or a concrete failure continuation.
The independent ECDSA result on failure holds for every possible digest. -/
def Classified (signature key : Script.Token) (z r : State) : Prop :=
  (z.regs 13 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) ∧
  if z.regs 13 = 0 then SigVerifierCall z r else
    IssueCall z r ∧
    (∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false) ∧
    ∀ scratch temp, ∃ v q p e, FreshIssue scratch r v ∧ ClassifyCall v q ∧
      ClassAnswer temp q p ∧ Skipped signature p e

/-- Both parser outcomes reach their own branch on the selected
execution. The error path supplies zero without signature verification. -/
theorem Routed.classifiedWith {bits : Word} (route : Routed z r)
    (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (verifier : BaseVerifier sig signature key a s) (parser : ParserPath s t)
    (kept : Core.Heap.Preserved live old 296 m t.mem)
    (original : readLE t.mem (0x6000 + 16) 8 = 0x7000)
    (data : Segment.Installed m verifierData) :
    Classified signature key z r := by
  refine ⟨copy.acceptedWith built back run, ?_⟩
  split
  · rename_i ok
    exact (route.receiverWith copy built back run ok).1
  rename_i bad
  obtain ⟨issue, tag, obj, _, _, reject⟩ :=
    route.failureWith copy built back choice run kept data bad
  have hold := ((built.keptWith back choice run).trans copy.kept).trans route.kept
  have guard := (hold _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
    original
  obtain ⟨link, vm, size⟩ := copy.linksWith built back choice run verifier parser
  refine ⟨issue, reject, fun scratch temp => ?_⟩
  obtain ⟨v, fresh⟩ := issue.serve guard scratch
  obtain ⟨q, call⟩ := fresh.classify issue route.code tag obj guard data (kept.trans hold)
  obtain ⟨p, answer⟩ := call.serve temp
  obtain ⟨e, skip⟩ := answer.skip call fresh issue tag link vm size
  exact ⟨v, q, p, e, fresh, call, answer, skip⟩

/-- The original parser entry supplies all caller words for both checked branches. -/
theorem Routed.classified (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (data : Segment.Installed m verifierData) :
    Classified signature key z r :=
  route.classifiedWith copy built back choice run entry.receiver.context.call entry.path
    entry.kept entry.guard data

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
