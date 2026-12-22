import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashFrame

/-!
  # The digest descriptors survive to the actual driver

  Checked claims:
  * Both the existing allocator and all new driver resources
    remain installed throughout the signing path. The reached
    assertion and allocator use the same original image.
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

/-- The signing writer calls the installed hash driver with its original argument. -/
theorem SigningWriter.askOfLayout {source : Memory}
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash)
    (writer : SigningWriter tx i hash signature.data method w g x) :
    ∃ k, HashRequest x k := by
  have base := layout.digest
  have image := signingCode base (signingInstalledIn layout.verifier)
  have methods := DriverImages.initial (driverInstalledIn layout.verifier)
  have first := site.kept.trans (entry.call.kept exit cut)
  have rest := (start.kept copy.kept).trans (ready.frame.kept.trans writer.held.kept)
  exact writer.request (image.after (first.trans rest)) (methods.after (first.trans rest))

/-- The measured message and its full execution history supply
the digest allocation request with all original type descriptors. -/
theorem SigningWriter.ask
    (site : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20)
    (writer : SigningWriter tx i hash signature.data method w g x) :
    ∃ k, HashRequest x k := by
  exact SigningWriter.askOfLayout site cut exit entry start copy ready
    (.fixture site.tx unlock size input) writer

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
