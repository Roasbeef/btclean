import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHeldData

/-!
  # Ordinary signing data in the writer's caller

  Checked claims:
  * Reading the two effective slices in the retained caller gives
    exactly the selected transaction with its signing edits.
  * The method, preimage and independent legacy digest still agree.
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

variable {y z j s w : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

/-- The signing frame retains all fields of the edited transaction body. -/
theorem SigningHeld.fieldsOfLayout {source : Memory} (held : SigningHeld w.mem heap)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    TxRead.body heap (signingSP + 72) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript h signature.data size)
        method.toUInt32 := by
  have keep := transactionKept
    (site.kept.trans ((ready.kept entry copied exit cut).trans held.kept))
  have source := layout.bodyAt selected script keep
  have header := held.header ready.header
  have data := ready.data.lower held.low (by decide)
  exact TxCopy.body_signing (code := LegacyInputs.keyHashScript h signature.data size)
    header.version header.lock copied.origin.valid regular data.1 data.2
    header.inputs header.outputs (held.program copied ready site.extent.1 exit.view.size.2)
    (fun n hn => (source.output n hn).2.2)

/-- The effective slices in the retained header select the correct
edited records, with actual script lengths and payloads. -/
theorem SigningHeld.fields (held : SigningHeld w.mem heap)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    TxRead.body heap (signingSP + 72) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript h signature.data size)
        method.toUInt32 := by
  exact SigningHeld.fieldsOfLayout held site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) size regular

/-- The live signing word and bytes agree with the legacy preimage for the selected transaction. -/
theorem SigningHeld.preimageOfLayout {source : Memory} (held : SigningHeld w.mem heap)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SigningPreimage tx i h signature.data method heap := by
  have actual : (readLE heap (signingSP + 272) 4).truncate 32 = method.toUInt32.toBitVec := by
    rw [held.read (.inr (by decide))]
    exact (ready.frame.slots copied.slots).2.2.2.2.2.1
  have fields := held.fieldsOfLayout site cut exit entry copied ready selected script layout size
    regular
  exact ⟨congrArg UInt32.ofBitVec actual,
    TxCopy.body_preimage size copied.origin.valid regular actual fields,
    TxCopy.body_digest (tx := tx) size copied.origin.valid regular actual fields⟩

/-- The same independent legacy signing preimage and hash follow
from the retained transaction and saved method. -/
theorem SigningHeld.preimage (held : SigningHeld w.mem heap)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SigningPreimage tx i h signature.data method heap := by
  exact SigningHeld.preimageOfLayout held site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
