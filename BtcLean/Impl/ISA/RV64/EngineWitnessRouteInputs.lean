import BtcLean.Impl.ISA.RV64.EngineWitnessRouted

/-!
  # The selected RV64 verifier and error arguments

  Checked claims:
  * The successful call uses the actual object, script and transaction.
  * The failed parse reaches a distinct type request and rules out verification.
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

variable {y b d z r : State}

/-- On success the actual first argument of the linked method
addresses the measured local verifier, with all its selected fields. -/
theorem Routed.receiverWith {bits : Word} (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits) (ok : z.regs 13 = 0) :
    SigVerifierCall z r ∧ ActiveVerifier r.mem (r.regs 10) t method := by
  have call := route.arm
  rw [ite_eq_left ok] at call
  refine ⟨call, ?_⟩
  rw [call.2.2.2.2.1, call.2.2.2.2.2]
  exact copy.fieldsWith built back run ok

/-- A clear-flag parser result supplies the same verifier record. -/
theorem Routed.receiver (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key) (ok : z.regs 13 = 0) :
    SigVerifierCall z r ∧ ActiveVerifier r.mem (r.regs 10) t method :=
  route.receiverWith copy built back run ok

/-- The method's script pointer selects exactly the original
locking bytes, including the terminal CHECKSIG. -/
theorem Routed.program (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      r.mem (readLE r.mem (r.regs 10 + 88) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have call := (route.receiver copy built back run ok).1
  rw [call.2.2.2.2.1, call.2.2.2.2.2]
  exact copy.program built back choice run entry size ok

/-- The method receiver points to the engine that contains the
selected transaction and both complete record tables. -/
theorem Routed.transaction (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    TxFixture.BodyAt r.mem (readLE r.mem (r.regs 10 + 8) 8 + 8) i body := by
  obtain ⟨call, fields⟩ := route.receiver copy built back run ok
  rw [fields.2.1, call.2.2.2.2.2, entry.engine, ← copy.args.1]
  exact copy.transaction built back choice run entry bounds selected script unlock size

/-- A failed parse reaches the allocation request with the original
error spilled, the exact error message, and a distinct target type. -/
theorem Routed.failureWith {bits : Word} (route : Routed z r)
    (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key bits)
    (kept : Core.Heap.Preserved live old 296 m t.mem)
    (data : Segment.Installed m verifierData) (bad : z.regs 13 ≠ 0) :
    IssueCall z r ∧
    readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase ∧
    readLE r.mem (checkSigSP + 728) 8 = btcdRV64ECDSAParseErrorBase ∧
    ParseIssue r.mem ∧
    ScriptErrorInfo r.mem btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorPointerTypeBase
      btcdRV64ErrorITabBase btcdRV64ErrorStringITabBase ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false := by
  obtain ⟨tag, obj, _, rejects⟩ := copy.rejectedWith built back run bad
  have call := route.arm
  rw [ite_eq_right bad] at call
  have keep := ((kept.trans (built.keptWith back choice run)).trans copy.kept).trans route.kept
  refine ⟨call, ?_, ?_, parseIssue data keep, route.code.info, rejects⟩
  · rw [call.2, (savedIssue_words ..).1, tag]
  rw [call.2, (savedIssue_words ..).2, obj]

/-- The clear-flag entry preserves the error data for the allocation call. -/
theorem Routed.failure (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (data : Segment.Installed m verifierData) (bad : z.regs 13 ≠ 0) :
    IssueCall z r ∧
    readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase ∧
    readLE r.mem (checkSigSP + 728) 8 = btcdRV64ECDSAParseErrorBase ∧
    ParseIssue r.mem ∧
    ScriptErrorInfo r.mem btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorPointerTypeBase
      btcdRV64ErrorITabBase btcdRV64ErrorStringITabBase ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false :=
  route.failureWith copy built back choice run entry.kept data bad

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
