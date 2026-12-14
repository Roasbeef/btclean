import BtcLean.Impl.ISA.X86.EngineWitnessVerifierChoice

/-!
  # The selected x86-64 parser result in parseBaseSigVerifier

  Checked claims:
  * In the success case the original engine's second script supplies
    every locking byte. Both failures preserve the linked error.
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

/-- The selected transaction and matching key hash reach the parser's
record selection for every choice of primitive scratch. -/
theorem verifierSelected (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y) := by
  apply CheckSigThroughIn.continueWith (verifierReturned bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, t, result, method, entry, run⟩
  exact ⟨v, out, t, result, method, entry,
    run.continueWith (fun _ ⟨w, done⟩ =>
      ⟨w, done, done.choose entry.encoding.parser unlock size⟩)⟩

/-- A matching legacy key hash at the selected block input reaches the
same checked branch and, on success, the complete script suffix. -/
theorem verifierSelected_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y) :=
  verifierSelected (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
