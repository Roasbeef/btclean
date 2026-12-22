import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyData

/-!
  # The transaction passed to the encoder body

  Checked claims:
  * The live slice headers and the four edited arrays contain
    the specified signing transaction, including every script byte.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Script.Sighash

/-- The edited vectors and both possible program addresses are
available to the per-input and per-output encoder loops. -/
structure SerializerData (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (m : Memory) : Prop where
  /-- The original transaction supplies the nested output scripts. -/
  original : TxFixture.BodyAt m 0x2000 i tx.body
  /-- The stack-local transaction supplies the measured slice words. -/
  header : SigningHeader tx.body i method m (signingSP + 72)
  /-- Both pointer arrays and their copied records have all completed edits. -/
  arrays : SigningData tx.body i ptr (keyHashCode hash sig).length tx.body.inputs.val.length
    (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
    (TxCopy.blankCount i method.toUInt32) m
  /-- The script at the selected input is the exact scriptCode. -/
  program : ∀ j, ∀ hj : j < (keyHashCode hash sig).length,
    m (ptr + word j) = (keyHashCode hash sig)[j].toBitVec
  /-- The deletion outcome selects the backing store. -/
  address : ptr = if sig = hash then deletedPtr else 0x9000
  /-- Both possible scripts fit the original bound. -/
  limit : (keyHashCode hash sig).length ≤ 25

/-- The encoder retains the original output scripts and the edited transaction fields. -/
theorem HashFrame.serializerDataOfLayout {source : Memory}
    (writer : SigningWriter tx i hash signature.data method w g x)
    (frame : HashFrame x.mem heap 392)
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash) :
    SerializerData tx i hash signature.data method (u.regs 0) heap := by
  have keep := (site.kept.trans (entry.call.kept exit cut)).trans
    ((start.kept copy.kept).trans (ready.frame.kept.trans
      (writer.held.kept.trans (frame.kept (by decide)))))
  have original := layout.bodyAt selected rfl (transactionKept keep)
  have header := frame.serializerHeader (writer.held.header ready.fields)
  have data := frame.serializerArrays (writer.held.arrays ready.data)
  have before := writer.held.program copy ready site.extent.1 exit.view.size.2
  exact ⟨original, header, data, frame.serializerProgram site.extent.1 exit.view.size.2 before,
    site.extent.1, exit.view.size.2⟩

/-- The original selection and every intervening frame preserve
the complete encoder data through acquisition of the scratch slice. -/
theorem HashFrame.serializerData (writer : SigningWriter tx i hash signature.data method w g x)
    (frame : HashFrame x.mem heap 392)
    (site : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20) :
    SerializerData tx i hash signature.data method (u.regs 0) heap := by
  exact HashFrame.serializerDataOfLayout writer frame site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input)

/-- Reading both effective vectors recovers the independently edited
transaction for this ordinary signing mode. -/
theorem SerializerData.fields (data : SerializerData tx i hash sig method ptr m)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    TxRead.body m (signingSP + 72) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash sig size)
        method.toUInt32 :=
  TxCopy.body_signing (code := LegacyInputs.keyHashScript hash sig size)
    data.header.version data.header.lock data.original.valid regular
    data.arrays.inputs data.arrays.outputs data.header.inputSlice (data.header.outputSlice regular)
    data.program (fun n hn => (data.original.output n hn).2.2)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
