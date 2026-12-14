import BtcLean.Impl.ISA.X86.EngineWitnessRecordFrame

/-!
  # Input data behind the returned x86-64 verifier

  Checked claims:
  * The receiver retains the selected transaction. Every locking byte
    is readable through the successful record's script pointer.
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


/-- The crossed call frames leave the eight transaction words and
both arrays of records accessible at the actual engine pointer. -/
theorem VerifierRecord.transaction (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key s v out)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt b.mem (out.regs 9 + 8) i body := by
  have hold := transactionKept (entry.kept.trans (back.kept choice run))
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  rw [entry.engine]
  exact (back.fixed choice run entry).moved tx hold

/-- The script pointer actually stored in a successful verifier
reads every byte of the selected locking program. -/
theorem VerifierRecord.program (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) (ok : b.regs 0 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      b.mem (readLE b.mem (b.regs 4 + 80) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have nil := choice.values.2.symm.trans (back.error.1.symm.trans ok)
  have arm := choice.arm
  rw [ite_eq_left nil] at arm
  have bytes := (choice.program run entry size nil).2.2
  rw [arm.2.2.1] at bytes
  have gap : DisjointRead (parserFrame + 80) 112 0x9000 25 :=
    separate (by decide) (by decide) (by decide)
  intro j hj
  have ptr := (back.fields ok).2.2.2.2.1.1
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  rw [zero] at ptr
  rw [ptr]
  exact (back.frame.byte gap ((keyHashLength size) ▸ hj)).trans (bytes j hj)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
