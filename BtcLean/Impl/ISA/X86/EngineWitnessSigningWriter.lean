import BtcLean.Impl.ISA.X86.EngineWitnessSigningMessage

/-!
  # The reached double-hash driver

  Checked claims:
  * Both executable targets, the saved caller, the live
    closure fields and their independent digest agree at the
    reached driver entry. No writer response is assumed.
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

variable {tx : Tx} {hash sig : List UInt8} {w : State} {input : TxIn}
  {signature key : Script.Token}

/-- Execution at the driver entry retains the measured closure
and its callees and the original caller's signing data. -/
structure SigningWriter (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (w g x : State) : Prop where
  /-- The checked call starts at the actual allocator return. -/
  call : SigningInvocation g x
  /-- The frame covers allocation and closure preparation together. -/
  held : SigningHeld w.mem x.mem
  /-- The serialization routines are installed in this same memory. -/
  linked : SigningSerial x.mem
  /-- The callee retains the active thread's stack guard. -/
  guard : readLE x.mem (0x6000 + 16) 8 = 0x7000
  /-- The callback, transaction and method are read from the live argument. -/
  capture : SigningCapture method x
  /-- The two captured values reconstruct the original signing preimage. -/
  message : SigningMessage tx i hash sig method x.mem (x.regs 0)

/-- The signing caller reaches the linked serializer with the selected transaction and hash mode. -/
theorem SigningGrant.writerOfLayout {source : Memory}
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
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (req : SigningRequest w k) (grant : SigningGrant scratch k g) :
    ∃ x, SigningWriter tx i hash signature.data method w g x := by
  have linked : SigningSerial source :=
    signingSerial (serializerInstalledIn layout.verifier)
  have before : SigningSerial a.mem := linked.after (site.kept.trans (entry.call.kept exit cut))
  obtain ⟨x, call⟩ := grant.invoke entry start copy ready req
  have prior := grant.held req
  have held := prior.trans call.held
  obtain ⟨images, guard⟩ := held.resources entry start copy ready before
  have capture := call.capture (prior.methodWord copy ready)
  have pre := held.preimageOfLayout site cut exit entry start copy ready selected layout size
    regular
  exact ⟨x, call, held, images, guard, capture, capture.message pre⟩

/-- The earlier actual input choice, grant and captures supply the
callback's complete signing data in the reached driver memory. -/
theorem SigningGrant.writer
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
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (req : SigningRequest w k) (grant : SigningGrant scratch k g) :
    ∃ x, SigningWriter tx i hash signature.data method w g x := by
  exact SigningGrant.writerOfLayout site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular req grant

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
