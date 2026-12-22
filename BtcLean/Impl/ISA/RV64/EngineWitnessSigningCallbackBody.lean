import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallbackData

/-!
  # Recovering the selected transaction from the closure memory

  Checked claims:
  * Both edited arrays survive through the initialized writer.
  * They and the original output bytes reconstruct the modified signing body.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

variable {script : Script}

/-- The serializer can read the working header, edited input and output
arrays and effective script bytes from one memory. -/
structure SerializerData (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word)
    (script : Script) (heap : Memory) : Prop where
  /-- The selected input exists. -/
  valid : i < body.inputs.val.length
  /-- The exceptional missing-output SINGLE path is excluded. -/
  regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)
  /-- The two slices and endpoint words belong to the modified transaction. -/
  fields : SigningView body i method heap
  /-- Both copied arrays carry the appropriate mode edits. -/
  data : SigningData body i ptr script.code.val.length body.inputs.val.length
    (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
    (TxCopy.blankCount i method.toUInt32) heap
  /-- The scriptCode at the selected source still contains all its bytes. -/
  program : ∀ j (hj : j < script.code.val.length),
    heap (ptr + word j) = script.code.val[j].toBitVec
  /-- The original output scripts remain readable at their earlier addresses. -/
  outputs : ∀ j (hj : j < body.outputs.val.length)
    k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
    heap (TxFixture.outputScript body j + word k) =
      body.outputs.val[j].scriptPubKey.code.val[k].toBitVec

/-- Reading the actual data reconstructs precisely the edited transaction. -/
theorem SerializerData.readBody (view : SerializerData body i method ptr script heap) :
    TxRead.body heap (signingSP + 72) =
      LegacySigning.modified body i script method.toUInt32 :=
  TxCopy.body_signing view.fields.version view.fields.lock view.valid view.regular
    view.data.1 view.data.2 view.fields.inputs view.fields.outputs view.program view.outputs

/-- The callback frame still describes exactly the transaction modified by the selected mode. -/
theorem TableFrame.transactionOfLayout {source : Memory}
    (frame : TableFrame x.mem heap) (held : SigningHeld w.mem x.mem)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SerializerData tx.body i method (u.regs 10)
      (LegacyInputs.keyHashScript h signature.data size) heap := by
  have keep := transactionKept
    (site.kept.trans (((ready.kept entry copied exit cut).trans held.kept).trans frame.kept))
  have source := layout.bodyAt selected script keep
  have data := ready.data.lower held.low (by decide)
  have program := held.program copied ready site.extent.1 exit.view.size.2
  exact ⟨copied.origin.valid, regular, frame.header (held.header ready.header),
    data.lower frame.low (by decide), frame.program site.extent.1 exit.view.size.2 program,
    fun n hn => (source.output n hn).2.2⟩

/-- The actual selected caller retains all transaction fields and scripts
through the two allocations and the writer assertion. -/
theorem TableFrame.transaction (frame : TableFrame x.mem heap) (held : SigningHeld w.mem x.mem)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SerializerData tx.body i method (u.regs 10)
      (LegacyInputs.keyHashScript h signature.data size) heap := by
  exact TableFrame.transactionOfLayout frame held site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
