import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoderState

/-!
  # The edited body at RV64 transaction encoder entry

  Checked claims:
  * The measured argument and method spill determine the signing bytes.
  * The actual arguments identify the writer and the initialized digest.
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

variable {d e f g k : State}

open BtcLean.Serialize

/-- The independent codec uses the header addressed by the first
argument and the method saved through the current stack register. -/
def EncoderMessage (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (g : State) : Prop :=
  let header := TxRead.body g.mem (g.regs 10)
  let tag := UInt32.ofBitVec ((readLE g.mem (g.regs 2 + 56) 4).truncate 32)
  let bytes := Codec.encode header ++ Codec.encode tag
  tag = method.toUInt32 ∧
  bytes = legacyPreimage (keyHashCode h sig) tx.body i method.toUInt32 ∧
  digest bytes = legacy (keyHashCode h sig) tx i method.toUInt32

/-- The linked encoder starts with the actual selected body, saved method,
writer and empty SHA receiver, all in the same memory. -/
structure EncoderAt (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (x f g : State) : Prop where
  /-- The checked callback executes the prologue and real call. -/
  call : EncoderCall method f g
  /-- The installed code, earlier links and guard survive the call. -/
  state : EncoderState x g
  /-- The original commitment has 20 bytes. -/
  size : h.length = 20
  /-- The two arrays and effective scripts refer to the selected transaction. -/
  data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) g.mem
  /-- The first writer word locates the dynamic method table. -/
  words : WriterWords g.mem (g.regs 11)
  /-- The second writer word points to the still-empty digest. -/
  initial : HashInitial g.mem (g.regs 12)
  /-- The actual argument and tag determine the independent legacy preimage. -/
  message : EncoderMessage tx i h sig method g
  /-- The original signing caller still owns the allocated result. -/
  output : readLE g.mem (signingSP + 232) 8 = singlePtr
  /-- The signing routine remains installed across the transaction edits and callback. -/
  signer : Loaded live old g.mem btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash
    (TextAccess permissions btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)

/-- The actual arguments and spill read back the independent preimage
and its digest. This does not assume a client serialization result. -/
theorem EncoderCall.message {size : h.length = 20} (call : EncoderCall method f g)
    (data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) g.mem) :
    EncoderMessage tx i h sig method g := by
  unfold EncoderMessage
  dsimp only
  rw [call.body, call.caller.1]
  exact ⟨congrArg UInt32.ofBitVec call.tag,
    TxCopy.body_preimage size data.valid data.regular call.tag data.readBody,
    TxCopy.body_digest (tx := tx) size data.valid data.regular call.tag data.readBody⟩

/-- The callback reaches the encoder with the same edited transaction. -/
theorem CallbackAt.encoderOfLayout {source : Memory}
    (start : CallbackAt tx i h signature.data method (u.regs 10) e f)
    (state : TableState x e) (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ g, EncoderAt tx i h signature.data method (u.regs 10) x f g := by
  obtain ⟨g, call⟩ := start.invoke state
  have now := call.state start state
  have data := now.frame.transactionOfLayout writer.held site cut exit entry copied ready
    selected script layout size regular
  refine ⟨g, call, now, size, data, call.writerWords start, call.initial start,
    call.message data, ?_, site.code.after ((ready.kept entry copied exit cut).trans
      (writer.held.kept.trans now.frame.kept))⟩
  rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), start.output]

/-- The same selected callback reaches the transaction serializer with
both actual arguments and the original modified transaction in memory. -/
theorem CallbackAt.encoder (start : CallbackAt tx i h signature.data method (u.regs 10) e f)
    (state : TableState x e) (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ g, EncoderAt tx i h signature.data method (u.regs 10) x f g := by
  exact CallbackAt.encoderOfLayout start state writer site cut exit entry copied ready selected
    script (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
