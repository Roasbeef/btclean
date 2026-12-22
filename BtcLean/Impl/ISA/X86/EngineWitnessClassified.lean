import BtcLean.Impl.ISA.X86.EngineWitnessClassifyResume
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierRouted

/-!
  # The x86-64 parse classification on both outcomes

  Checked claims:
  * A successful parse reaches the actual signature verifier.
  * A failed parse bypasses verification after both concrete responses.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

/-- All protected bytes outside the original frame survive both
modeled responses and the checked caller on the failed arm. -/
theorem Skipped.kept (skip : Skipped signature p e) (answer : ClassAnswer temp c p)
    (call : ClassifyCall a c) (fresh : FreshIssue scratch r a) (route : Routed q r) :
    Core.Heap.Preserved live old 296 q.mem e.mem := by
  rw [skip.mem]
  exact ((route.kept.trans (issueExternal fresh.caller.2.2.2.2.2.2.2)).trans
    (classifyKept call.mem)).trans answer.kept

/-- The selected caller either reaches verification or produces zero
for all independent choices of allocator and classifier scratch.
Failure also excludes the independent ECDSA verifier for any digest. -/
def Classified (signature key : Script.Token) (q r : State) : Prop :=
  (q.regs 7 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) ∧
  if q.regs 7 = 0 then SigVerifierCall q r else
    IssueCall q r ∧
    (∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false) ∧
    ∀ scratch temp, ∃ a c p e, FreshIssue scratch r a ∧ ClassifyCall a c ∧
      ClassAnswer temp c p ∧ Skipped signature p e

/-- The actual parser operands and non-nil error determine both
external requests. A failed parse reaches the shared test with zero. -/
theorem Routed.classifiedWith (route : Routed q r) (copy : Copied signature d q)
    (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out)
    (kept : Core.Heap.Preserved live old 296 m out.mem)
    (original : readLE out.mem (0x6000 + 16) 8 = 0x7000)
    (call : CheckSigCall m sig h signature key z s)
    (data : Segment.Installed m verifierData) : Classified signature key q r := by
  refine ⟨copy.accepted built back choice run, ?_⟩
  split
  · rename_i ok
    exact (route.receiver copy built back choice run ok).1
  rename_i bad
  obtain ⟨issue, ret, tag, obj, _, _, reject⟩ :=
    route.failureWith copy built back choice run kept data bad
  have hold := ((built.kept back choice run).trans copy.kept).trans route.kept
  have guard := (hold _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
    original
  obtain ⟨vm, len, _, link⟩ := copy.linksWith built back choice run verifier parser call
  refine ⟨issue, reject, fun scratch temp => ?_⟩
  obtain ⟨a, fresh⟩ := route.serve issue ret guard scratch
  obtain ⟨c, site⟩ := fresh.classify route ret tag obj guard data (kept.trans hold)
  obtain ⟨p, answer⟩ := site.serve temp
  obtain ⟨e, skip⟩ := answer.skip site fresh issue tag link vm len
  exact ⟨a, c, p, e, fresh, site, answer, skip⟩

/-- The original parser entry supplies all caller words for both checked branches. -/
theorem Routed.classified (route : Routed q r) (copy : Copied signature d q)
    (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s)
    (data : Segment.Installed m verifierData) : Classified signature key q r :=
  route.classifiedWith copy built back choice run entry.context.call.path entry.path
    entry.kept entry.guard call data

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
