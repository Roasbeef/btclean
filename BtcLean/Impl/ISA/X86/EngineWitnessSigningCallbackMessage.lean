import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallbackBody

/-!
  # The signing message through the linked callback

  Checked claims:
  * The measured callback argument reconstructs the signed
    transaction and its full method, preimage and digest.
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

/-- The callback captures the selected method and the exact transaction preimage. -/
theorem CallbackCall.messageOfLayout {source : Memory}
    (call : CallbackCall x e c) (state : TableState x e)
    (writer : SigningWriter tx i hash signature.data method w g x)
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
    (∀ h : hash.length = 20, TxRead.body c.mem (readLE c.mem (c.regs 2 + 8) 8) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash signature.data h)
        method.toUInt32) ∧ SigningMessage tx i hash signature.data method c.mem (c.regs 2) := by
  have fields := (call.frame state).signingBodyOfLayout writer site cut exit entry start copy ready
    selected layout size regular
  obtain ⟨_, addr, tag⟩ := call.capture state writer
  unfold SigningMessage
  dsimp only
  rw [addr]
  exact ⟨fun _ => fields, congrArg UInt32.ofBitVec tag,
    TxCopy.body_preimage size entry.tx.valid regular tag fields,
    TxCopy.body_digest (tx := tx) size entry.tx.valid regular tag fields⟩

/-- The measured transaction and tag from this closure supply
the preimage for the original input and nonexceptional method. -/
theorem CallbackCall.message (call : CallbackCall x e c) (state : TableState x e)
    (writer : SigningWriter tx i hash signature.data method w g x)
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
    (∀ h : hash.length = 20, TxRead.body c.mem (readLE c.mem (c.regs 2 + 8) 8) =
      LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash signature.data h)
        method.toUInt32) ∧ SigningMessage tx i hash signature.data method c.mem (c.regs 2) := by
  exact CallbackCall.messageOfLayout call state writer site cut exit entry start copy ready
    selected (.fixture site.tx unlock size input) size regular

/-- The result buffer pointer saved before entering DoubleHashRaw
is still available above the active driver frame. -/
theorem CallbackCall.buffer (call : CallbackCall x e c) (state : TableState x e)
    (writer : SigningWriter tx i hash sig method w g x) :
    readLE c.mem (signingSP + 232) 8 = singlePtr := by
  have saved := writer.capture.2.2.2.2
  rw [writer.call.caller.1] at saved
  exact ((call.frame state).read (by decide) (by decide) (by decide)).trans saved

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
