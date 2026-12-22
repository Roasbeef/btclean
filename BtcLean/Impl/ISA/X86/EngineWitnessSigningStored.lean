import BtcLean.Impl.ISA.X86.EngineWitnessSigningHeldBytes

/-!
  # The edited transaction across temporary writes

  Checked claims:
  * The reached inputs, outputs, version, lock time and saved
    method survive scratch and the permitted allocation changes.
    The independent preimage and digest are therefore unchanged.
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

open BtcLean.Script.Sighash

variable {tx : Tx} {input : TxIn} {hash : List UInt8} {signature key : Script.Token}
  {w : State}

/-- The signing frame retains all fields of the edited transaction body. -/
theorem SigningHeld.fieldsOfLayout {source : Memory} (held : SigningHeld w.mem heap)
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
    ((start.kept copy.kept).trans (ready.frame.kept.trans held.kept))
  have original := layout.bodyAt selected rfl (transactionKept keep)
  have header := held.header ready.fields
  have data := held.arrays ready.data
  exact TxCopy.body_signing (code := LegacyInputs.keyHashScript hash signature.data size)
    header.version header.lock original.valid regular data.inputs data.outputs
    header.inputSlice (header.outputSlice regular)
    (held.program copy ready site.extent.1 exit.view.size.2)
    (fun n hn => (original.output n hn).2.2)

/-- The complete body still reads back from the measured slices
and scripts in any memory preserving the caller's working regions. -/
theorem SigningHeld.fields (held : SigningHeld w.mem heap)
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
  exact SigningHeld.fieldsOfLayout held site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular

/-- The saved four-byte method remains the one received by the
caller before either of its transaction-copy loops. -/
theorem SigningHeld.methodWord (held : SigningHeld w.mem heap)
    (copy : CloneCopied body i method ptr code a b z)
    (ready : SigningReady body i method ptr code.length z w) :
    (readLE heap (signingSP + 280) 4).truncate 32 = method.toUInt32.toBitVec := by
  rw [held.read (Or.inr (by decide))]
  exact (ready.frame.slots copy.slots).2.2.2.2.2.2.1

/-- The live signing word and bytes agree with the legacy preimage for the selected transaction. -/
theorem SigningHeld.preimageOfLayout {source : Memory} (held : SigningHeld w.mem heap)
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
    SigningPreimage tx i hash signature.data method heap := by
  have fields := held.fieldsOfLayout site cut exit entry start copy ready selected layout size
    regular
  have actual := held.methodWord copy ready
  exact ⟨congrArg UInt32.ofBitVec actual,
    TxCopy.body_preimage size entry.tx.valid regular actual fields,
    TxCopy.body_digest (tx := tx) size entry.tx.valid regular actual fields⟩

/-- The complete independent signing preimage remains available
even after the allocator returns, without using any digest from it. -/
theorem SigningHeld.preimage (held : SigningHeld w.mem heap)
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
    SigningPreimage tx i hash signature.data method heap := by
  exact SigningHeld.preimageOfLayout held site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
