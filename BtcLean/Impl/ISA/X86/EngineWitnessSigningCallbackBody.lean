import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallbackData

/-!
  # The callback's captured signing body

  Checked claims:
  * Reading the edited message after the driver and assertion gives
    the original selected transaction modified by its full hash type.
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

/-- The hash frame contains the modified transaction for the selected input. -/
theorem HashFrame.signingBodyOfLayout {source : Memory}
    (writer : SigningWriter tx i hash signature.data method w g x)
    (frame : HashFrame x.mem heap 160)
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    TxRead.body heap (signingSP + 72) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash signature.data size)
        method.toUInt32 := by
  have keep := (site.kept.trans (entry.call.kept exit cut)).trans
    ((start.kept copy.kept).trans (ready.frame.kept.trans
      (writer.held.kept.trans (frame.kept (by decide)))))
  have original := layout.bodyAt selected rfl (transactionKept keep)
  have header := frame.header (writer.held.header ready.fields)
  have data := frame.arrays (writer.held.arrays ready.data)
  have before := writer.held.program copy ready site.extent.1 exit.view.size.2
  exact TxCopy.body_signing (code := LegacyInputs.keyHashScript hash signature.data size)
    header.version header.lock original.valid regular data.inputs data.outputs
    header.inputSlice (header.outputSlice regular)
    (frame.program site.extent.1 exit.view.size.2 before)
    (fun n hn => (original.output n hn).2.2)

/-- Reading the fields in the callback memory recovers the edited
transaction, including both arrays and all original output scripts. -/
theorem HashFrame.signingBody (writer : SigningWriter tx i hash signature.data method w g x)
    (frame : HashFrame x.mem heap 160)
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
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    TxRead.body heap (signingSP + 72) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash signature.data size)
        method.toUInt32 := by
  exact HashFrame.signingBodyOfLayout writer frame site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
