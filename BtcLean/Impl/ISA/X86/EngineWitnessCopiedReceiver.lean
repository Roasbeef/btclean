import BtcLean.Impl.ISA.X86.EngineWitnessCopiedInputs

/-!
  # The transaction and active x86-64 verifier

  Checked claims:
  * The reloaded receiver still holds the original transaction.
  * The active script header addresses the selected locking program
    and the error interface retains its original message.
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

variable {method : UInt8} {b d q : State}

/-- The crossed call frames leave the eight transaction words and
both arrays of records accessible at the actual engine pointer. -/
theorem Copied.transaction (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt q.mem (q.regs 9 + 8) i body := by
  have hold := transactionKept (entry.kept.trans ((built.kept back choice run).trans copy.kept))
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  rw [copy.args.1]
  exact (copy.fixed built back choice run entry).moved tx hold

/-- The active verifier references exactly the 25-byte legacy
locking program on the parse-success path. -/
theorem Copied.program (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) (ok : q.regs 7 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      q.mem (readLE q.mem (resultSP + 512) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have nil := copy.error.1.symm.trans ok
  have bytes := built.program back choice run entry size nil
  have gap : DisjointRead (resultSP + 424) 592 0x9000 25 :=
    separate (by decide) (by decide) (by decide)
  have fromPtr := (built.fields back nil).2.2.2.2.2.1.1
  have toPtr := (copy.fields built back choice run ok).2.2.2.2.2.1.1
  change readLE q.mem (resultSP + 512) 8 = 0x9000 at toPtr
  rw [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] at fromPtr
  rw [fromPtr] at bytes
  intro j hj
  rw [toPtr]
  exact (copy.frame.byte gap ((keyHashLength size) ▸ hj)).trans (bytes j hj)

/-- The linked parse-error interface and message are still present. -/
theorem Copied.issue (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ParseIssue q.mem := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  exact parseIssue (verifierDataInstalled valid fit unlock size input)
    (entry.kept.trans ((built.kept back choice run).trans copy.kept))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
