import BtcLean.Impl.ISA.X86.EngineWitnessRouted
import BtcLean.Impl.ISA.X86.EngineWitnessCopiedReceiver

/-!
  # x86-64 verifier inputs on the two real calls

  Checked claims:
  * The successful path reaches the selected object with both slice
    headers, the key, the full program and the parsed method.
  * The failing path retains the source error and a distinct target.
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

variable {method : UInt8} {b d q r : State}

/-- Both call setups confine their writes to the link and the
CHECKSIG frame. -/
theorem Routed.frame (route : Routed q r) : Framed q.mem r.mem issueSP 736 := by
  have arm := route.arm
  split at arm
  · rw [arm.2.2]
    intro x n away
    have gap : DisjointRead issueSP 8 x n := away.storeField 0 8 (by decide)
    exact gap.read_store _ _
  rw [arm.2.2]
  exact savedIssue_framed q

/-- At the verifier entry, the tag and all four slices are read
from the actual receiver argument. -/
theorem Routed.receiver (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (ok : q.regs 7 = 0) :
    SigVerifierCall q r ∧ readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331 ∧
    readLE r.mem (r.regs 0) 1 = 1 ∧
    VerifierFields out r.mem (r.regs 0 + 8) (method.toBitVec.zeroExtend 64) := by
  have arm := route.arm
  rw [ite_eq_left ok] at arm
  refine ⟨arm, ?_⟩
  rw [arm.2.2, arm.2.1, readLE_store64]
  refine ⟨rfl, ?_⟩
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [VerifierFields, SliceAt, DisjointRead.read_store]
  exact copy.fields built back choice run ok

/-- The locking program read through that receiver contains all
25 bytes from the selected output, including CHECKSIG. -/
theorem Routed.program (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) (ok : q.regs 7 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      r.mem (readLE r.mem (r.regs 0 + 88) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  obtain ⟨call, _, _, fields⟩ := route.receiver copy built back choice run ok
  have ptr := fields.2.2.2.2.1.1
  have src := (copy.fields built back choice run ok).2.2.2.2.2.1.1
  have bytes := copy.program built back choice run entry size ok
  rw [call.2.1] at ptr ⊢
  change readLE r.mem (resultSP + 512) 8 = 0x9000 at ptr
  change readLE q.mem (resultSP + 512) 8 = 0x9000 at src
  change ∀ j (hj : j < _), r.mem (readLE r.mem (resultSP + 512) 8 + word j) = _
  rw [src] at bytes
  rw [ptr]
  intro j hj
  have gap : DisjointRead issueSP 736 0x9000 25 :=
    separate (by decide) (by decide) (by decide)
  exact (route.frame.byte gap ((keyHashLength size) ▸ hj)).trans (bytes j hj)

/-- A failed parse preserves the measured interface, the full error
message and the distinct type needed by the classifier. -/
theorem Routed.failureWith (route : Routed q r) (copy : Copied signature d q)
    (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (kept : Core.Heap.Preserved live old 296 m out.mem)
    (data : Segment.Installed m verifierData) (bad : q.regs 7 ≠ 0) :
    IssueCall q r ∧
    readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2245 ∧
    readLE r.mem (issueSP + 384) 8 = btcdAMD64ErrorStringITabBase ∧
    readLE r.mem (issueSP + 728) 8 = btcdAMD64ECDSAParseErrorBase ∧
    ParseIssue r.mem ∧
    ScriptErrorInfo r.mem btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorPointerTypeBase
      btcdAMD64ErrorITabBase btcdAMD64ErrorStringITabBase ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false := by
  obtain ⟨tag, obj, _, rejected⟩ := copy.rejected built back choice run bad
  have call := route.arm
  rw [ite_eq_right bad] at call
  have hold := ((kept.trans (built.kept back choice run)).trans copy.kept).trans route.kept
  refine ⟨call, ?_, ?_, ?_, parseIssue data hold, route.code.info, rejected⟩
  all_goals
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [call.2.2, savedIssue, DisjointRead.read_store, readLE_store64, tag, obj]

/-- The clear-flag entry preserves the error data for the allocation call. -/
theorem Routed.failure (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (data : Segment.Installed m verifierData) (bad : q.regs 7 ≠ 0) :
    IssueCall q r ∧
    readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2245 ∧
    readLE r.mem (issueSP + 384) 8 = btcdAMD64ErrorStringITabBase ∧
    readLE r.mem (issueSP + 728) 8 = btcdAMD64ECDSAParseErrorBase ∧
    ParseIssue r.mem ∧
    ScriptErrorInfo r.mem btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorPointerTypeBase
      btcdAMD64ErrorITabBase btcdAMD64ErrorStringITabBase ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false :=
  route.failureWith copy built back choice run entry.kept data bad

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
