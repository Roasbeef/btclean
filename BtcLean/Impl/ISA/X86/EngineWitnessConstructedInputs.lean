import BtcLean.Impl.ISA.X86.EngineWitnessConstructedResult

/-!
  # The original x86-64 script and transaction at CHECKSIG resumption

  Checked claims:
  * The referenced engine still holds the selected transaction.
  * On success the embedded script header addresses the exact
    locking program. On either path the linked error remains available.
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

variable {method : UInt8} {b d : State}

/-- The crossed call frames leave the eight transaction words and
both arrays of records accessible at the actual engine pointer. -/
theorem Constructed.transaction (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt d.mem (out.regs 9 + 8) i body := by
  have hold := transactionKept (entry.kept.trans (done.kept back choice run))
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  rw [entry.engine]
  exact (done.fixed back choice run entry).moved tx hold

/-- The returned verifier references all bytes of the
locking script, including the final CHECKSIG. -/
theorem Constructed.program (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) (ok : d.regs 0 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      d.mem (readLE d.mem (d.regs 4 + 8 + 80) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have nil := done.error.1.symm.trans ok
  have bytes := back.program choice run entry size nil
  have gap : DisjointRead (constructorSP + 168) 528 0x9000 25 :=
    separate (by decide) (by decide) (by decide)
  have fromPtr := (back.fields nil).2.2.2.2.1.1
  have toPtr := (done.fields back ok).2.2.2.2.2.1.1
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  rw [zero] at fromPtr toPtr
  rw [fromPtr] at bytes
  intro j hj
  rw [toPtr]
  exact (done.frame.byte gap ((keyHashLength size) ▸ hj)).trans (bytes j hj)

/-- The linked parse-error interface and message are still present. -/
theorem Constructed.issue (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ParseIssue d.mem := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  exact parseIssue (verifierDataInstalled valid fit unlock size input)
    (entry.kept.trans (done.kept back choice run))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
