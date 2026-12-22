import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBytes

/-!
  # The RV64 transaction and hash type supplied to the signing codec

  Checked claims:
  * Reading the edited header yields the independent signing body.
  * Encoding that transaction and the saved method word supplies
    the exact preimage and its Lean digest before client serialization.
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

open BtcLean.Script.Sighash BtcLean.Serialize

variable {y z j s w : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

/-- The Lean codec applied to the actual edited header and saved
method gives the preimage and digest for the original selected input. -/
def SigningPreimage (tx : Tx) (i : Nat) (hash sig : List UInt8)
    (method : UInt8) (m : Memory) : Prop :=
  let actual := TxRead.body m (signingSP + 72)
  let tag := UInt32.ofBitVec ((readLE m (signingSP + 272) 4).truncate 32)
  let bytes := Codec.encode actual ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode hash sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode hash sig) tx i method.toUInt32

/-- The live signing word and bytes agree with the legacy preimage for the selected transaction. -/
theorem SigningReady.preimageOfLayout {source : Memory}
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SigningPreimage tx i h signature.data method w.mem := by
  have actual : (readLE w.mem (signingSP + 272) 4).truncate 32 = method.toUInt32.toBitVec :=
    (ready.frame.slots copied.slots).2.2.2.2.2.1
  have fields := TxCopy.body_signing (code := LegacyInputs.keyHashScript h signature.data size)
    ready.header.version ready.header.lock copied.origin.valid regular ready.data.1 ready.data.2
    ready.header.inputs ready.header.outputs (ready.program copied site.extent.1 exit.view.size.2)
    (ready.outputBytesOfLayout site cut exit entry copied selected script layout)
  exact ⟨congrArg UInt32.ofBitVec actual,
    TxCopy.body_preimage size copied.origin.valid regular actual fields,
    TxCopy.body_digest (tx := tx) size copied.origin.valid regular actual fields⟩

/-- Both table slices, every surviving script and the full method
come from this same checked state after all edits. -/
theorem SigningReady.preimage
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    SigningPreimage tx i h signature.data method w.mem := by
  exact SigningReady.preimageOfLayout site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
