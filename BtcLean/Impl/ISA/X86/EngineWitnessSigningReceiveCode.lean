import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveSlots

/-!
  # The allocator image behind the empty receive

  Checked claims:
  * The original loaded byte descriptor, makeslice and legacy
    helper images are still present at entry to the receive.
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

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

/-- The static resources are outside the receive's stack. -/
theorem ReceiveCall.kept (call : ReceiveCall y k) :
    Core.Heap.Preserved live old 296 y.mem k.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

/-- The channel receive site retains the installed allocation helpers and element descriptors. -/
theorem ReceiveCall.codeOfLayout {source : Memory} (call : ReceiveCall y k)
    (enc : SigningEncoder tx i hash signature.data method x c y)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash) :
    PatternCode k.mem := by
  have images := layout.digest
  have legacy := legacyInstalledIn layout.verifier
  have keep := (site.kept.trans (entry.call.kept exit cut)).trans
    ((start.kept copy.kept).trans (ready.frame.kept.trans
      (writer.held.kept.trans ((enc.frame.kept (by decide)).trans call.kept))))
  obtain ⟨typ, elem⟩ := DigestLayout.typesIn images
  have alloc : Loaded live old source
      btcdAMD64MakeSliceBase btcdAMD64MakeSlice
      (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size) :=
    DigestLayout.codeIn images 15 rfl (by decide +kernel)
  exact ⟨alloc.after keep, elem.after keep, DigestInfo.amd64 (typ.after keep).1 (elem.after keep).1,
    (fun idx loc => (legacyCode legacy idx loc).after keep),
    (DigestLayout.hashesIn images).2.after keep⟩

/-- All earlier grants and the encoder frame preserve the linked
allocator and its byte descriptor through the receive request. -/
theorem ReceiveCall.code (call : ReceiveCall y k)
    (enc : SigningEncoder tx i hash signature.data method x c y)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20) : PatternCode k.mem := by
  exact ReceiveCall.codeOfLayout call enc writer site cut exit entry start copy ready
    (.fixture site.tx unlock size input)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
