import BtcLean.Impl.ISA.X86.EngineWitnessRecordInputs

/-!
  # The selected x86-64 record at the constructor return

  Checked claims:
  * The parser fills the record on success or preserves the original
    error on failure. A failed parse excludes verification for every digest.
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

variable {method : UInt8} {b : State}


/-- The constructor receives a nil interface exactly when both
arguments parse, even when the selected hash-type byte is zero. -/
theorem VerifierRecord.accepted (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    b.regs 0 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [back.error.1, choice.values.2]
  exact run.accepted

/-- A non-nil parse error excludes independent ECDSA verification
for every digest without assuming the transaction's signature hash. -/
theorem VerifierRecord.rejected (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (error : b.regs 0 ≠ 0) (digest : List UInt8) :
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false :=
  run.rejected (fun ok => error ((back.accepted choice run).mpr (run.accepted.mp ok))) digest

/-- The selected transaction and matching key hash reach the enclosing
parser's actual return for every choice of primitive scratch. -/
theorem verifierRecord (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b) := by
  apply CheckSigThroughIn.continueWith (verifierSelected bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, t, result, method, entry, run⟩
  exact ⟨v, out, t, result, method, entry,
    run.continueWith (fun _ ⟨w, done, y, choice⟩ =>
      ⟨w, done, y, choice, choice.returns done entry.encoding.parser⟩)⟩

/-- A matching legacy key hash at the selected block input reaches the
same return with all fields on success and both error words on failure. -/
theorem verifierRecord_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b) :=
  verifierRecord (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
