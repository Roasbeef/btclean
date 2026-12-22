import BtcLean.Impl.ISA.RV64.EngineWitnessSigningMessage

/-!
  # Ordinary driver entry after the real result allocation

  Checked claims:
  * The actual caller reaches the double-hash method with the
    serialization callback, preserved links, guard and preimage.
  * All thirteen serializer code regions remain mapped and executable.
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

/-- The same signing invocation carries both preimage reads, the
actual closure and all serialization images. -/
structure SigningWriter (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (w b x : State) : Prop where
  /-- The checked driver call starts at the returned allocator state. -/
  call : SigningInvocation b x
  /-- The earlier memory stays available outside the reserved ranges. -/
  held : SigningHeld w.mem x.mem
  /-- The serialization group is installed in the reached memory. -/
  linked : SigningSerial x.mem
  /-- The thread keeps the initial guard. -/
  guard : readLE x.mem (0x6000 + 16) 8 = 0x7000
  /-- The closure and both saved caller words are readable. -/
  capture : SigningCapture method x
  /-- Reading through the argument gives the expected body and method. -/
  message : SigningMessage tx i h sig method x.mem (x.regs 10)

/-- The signing caller reaches the linked serializer with the selected transaction and hash mode. -/
theorem SigningGrant.writerOfLayout {source : Memory}
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (ask : SigningRequest w a) (grant : SigningGrant scratch a b) :
    ∃ x, SigningWriter tx i h signature.data method w b x := by
  have images : SigningSerial source :=
    signingSerial (serializerPlacedIn layout.verifier)
  obtain ⟨x, call⟩ := grant.invoke entry copied ready ask
  have prior := grant.held ask
  have held := prior.trans call.held
  have keep := (ready.kept entry copied exit cut).trans held.kept
  have link : readLE b.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76 :=
    (grant.caller.2.2.2.read (bufferCaller (by decide) (by decide) (by decide))).trans ask.saved
  have tag : (readLE b.mem (signingSP + 272) 4).truncate 32 = method.toUInt32.toBitVec := by
    rw [prior.read (.inr (by decide))]
    exact (ready.frame.slots copied.slots).2.2.2.2.2.1
  have capture := call.capture link tag
  have pre := held.preimageOfLayout site cut exit entry copied ready selected script layout size
    regular
  exact ⟨x, call, held, images.after (site.kept.trans keep),
    (keep _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans site.guard,
    capture, capture.message pre⟩

/-- The ordinary path with this allocation response reaches the
mapped entry with the same input and measured signing fields. -/
theorem SigningGrant.writer
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (ask : SigningRequest w a) (grant : SigningGrant scratch a b) :
    ∃ x, SigningWriter tx i h signature.data method w b x := by
  exact SigningGrant.writerOfLayout site cut exit entry copied ready selected script
    (.fixture site.tx unlock size input) size regular ask grant

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
