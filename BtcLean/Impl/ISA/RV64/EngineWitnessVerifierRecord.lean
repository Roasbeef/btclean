import BtcLean.Impl.ISA.RV64.EngineWitnessRecordBack

/-!
  # The enclosing signature parser's checked RV64 return

  Checked claims:
  * A nil enclosing error corresponds exactly to successful key and
    signature parsing. Either parse failure rules out independent
    ECDSA verification for every digest.
  * Both results reach the constructor with the selected transaction
    and the same two unlocking slices.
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

variable {y b : State}

/-- The constructor receives a nil error exactly when both encoded
values parse, independently of the final hash-type byte. -/
theorem VerifierRecord.acceptedWith {bits : Word} (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits) :
    b.regs 22 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [← run.acceptedWith, back.2.2.2.2.2.2.1]
  by_cases ok : w.regs 11 = 0
  · rw [ok]
    exact iff_of_true rfl rfl
  rw [decide_eq_false ok]
  exact iff_of_false (by decide) ok

/-- The clear-flag call returns nil exactly on joint success. -/
theorem VerifierRecord.accepted (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key) :
    b.regs 22 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true :=
  back.acceptedWith run

/-- Either error return rules out independent verification for
every digest without specifying or assuming a signature hash. -/
theorem VerifierRecord.rejectedWith {bits : Word} (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits)
    (error : b.regs 22 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false :=
  run.rejectedWith (fun ok => error ((back.acceptedWith run).mpr (run.acceptedWith.mp ok)))
    digest

/-- For clear flags the non-nil return likewise rules out verification. -/
theorem VerifierRecord.rejected (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key)
    (error : b.regs 22 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false :=
  back.rejectedWith run error digest

/-- The selected input reaches the enclosing parser’s return
with its actual verifier fields and the original error pair. -/
theorem verifierRecord (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b) := by
  apply CheckSigThroughIn.continueWith (verifierSelected bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  exact ⟨s, t, u, out, method, entry,
    run.continueWith (fun _ ⟨w, done, y, choice⟩ =>
      ⟨w, done, y, choice, choice.record done entry.encoding.parser⟩)⟩

/-- A selected input in a block within the weight bound reaches the
same checked return for every primitive scratch choice. -/
theorem verifierRecord_of_weight {b : BtcLean.Block} {tx : Tx}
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
            ∃ b, VerifierRecord t w y b) :=
  verifierRecord (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
