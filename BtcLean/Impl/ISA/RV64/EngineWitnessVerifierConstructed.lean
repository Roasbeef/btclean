import BtcLean.Impl.ISA.RV64.EngineWitnessConstructedFields

/-!
  # Returning the selected RV64 signature verifier to opcodeCheckSig

  Checked claims:
  * The measured constructor returns through its saved opcode link.
  * Failure forwards a parse error and rules out independent ECDSA
    verification for every digest. Success installs the verifier.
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

variable {y b d : State}

/-- On failure the two real return registers identify the linked
parse error. The independent verifier rejects every digest. -/
theorem Constructed.rejectedWith {bits : Word}
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits) (error : d.regs 10 ≠ 0) :
    d.regs 10 = btcdRV64ErrorStringITabBase ∧ d.regs 11 = btcdRV64ECDSAParseErrorBase ∧
      ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
        false := by
  rw [built.2.2.2.2.2.1] at error
  have failed : w.regs 11 ≠ 0 := fun good =>
    error ((back.acceptedWith run).mpr (run.acceptedWith.mp good))
  refine ⟨?_, ?_, back.rejectedWith run error⟩
  · rw [built.2.2.2.2.2.1, back.2.2.2.2.2.2.1, decide_eq_false failed]
    rfl
  rw [built.2.2.2.2.2.2, back.2.2.2.2.2.2.2, decide_eq_false failed]
  rfl

/-- The linked error pair excludes verification in the clear-flag call too. -/
theorem Constructed.rejected (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key) (error : d.regs 10 ≠ 0) :
    d.regs 10 = btcdRV64ErrorStringITabBase ∧ d.regs 11 = btcdRV64ECDSAParseErrorBase ∧
      ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
        false :=
  built.rejectedWith back run error

/-- The error interface and all forty-four bytes of its string
remain loaded when the constructor returns to opcodeCheckSig. -/
theorem Constructed.issue (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (data : Segment.Installed m verifierData) : ParseIssue d.mem :=
  parseIssue data (entry.kept.trans (built.kept back choice run))

/-- Both selected parse branches return to the opcode with the
actual constructor result and the measured error pair. -/
theorem verifierConstructed (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d) := by
  apply CheckSigThroughIn.continueWith (verifierRecord bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  exact ⟨s, t, u, out, method, entry,
    run.continueWith (fun _ ⟨w, done, y, choice, b, back⟩ =>
      ⟨w, done, y, choice, b, back, back.construct choice done entry.encoding.parser⟩)⟩

/-- A selected input in a block within the weight bound reaches the
same checked constructor return for every primitive scratch choice. -/
theorem verifierConstructed_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d) :=
  verifierConstructed (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
