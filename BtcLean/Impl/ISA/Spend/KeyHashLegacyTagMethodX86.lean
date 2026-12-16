import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagBufferX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagMethod

/-!
  # The x86-64 little-endian signing call

  Checked claims:
  * The original arguments and grant lead to the actual linked PutUint32 call.
  * The measured value and both slice bounds agree with the complete signing method.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- Keep each allocator stack choice while extending the measured
fast encoder entry. -/
theorem XTagBufferThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XTagBufferThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z b : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      TagReady q.mem (hashAccess done.ctx.space.outputs.grant) method
        (Codec.encode done.ctx.effective) b →
      P ptr w g x q z done b → Q ptr w g x q z done b) :
    XTagBufferThrough tx i input hash signature key method verdict Q := by
  unfold XTagBufferThrough at path ⊢
  apply XTagCallThrough.advance path
  intro ptr w g x q z s done _ tail
  obtain ⟨a, u, v, k, call, query, jump, ret, measured, steps, req, fs, reply⟩ := tail
  refine ⟨a, u, v, k, call, query, jump, ret, measured, steps, req, fs, ?_⟩
  intro scratch
  obtain ⟨b, grant, ready, kept, rest⟩ := reply scratch
  exact ⟨b, grant, ready, kept, more ready rest⟩

/-- The binary writer calls the fast encoder and then PutUint32
with the measured argument under the original four grants. -/
def XTagMethodThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XTagBufferThrough tx i input hash signature key method verdict fun ptr w g x q z done b =>
    let access := hashAccess done.ctx.space.outputs.grant
    ∃ k, X86.CheckedTrace access b k ∧
      TagMethod q.mem access method (Codec.encode done.ctx.effective) k ∧ k.fsBase = b.fsBase ∧
      next ptr w g x q z done k

/-- The actual method entry receives the four-byte destination
and the full signing value, with the earlier SHA state intact. -/
def XLegacyTagMethod (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XTagMethodThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done k =>
    k.pc = btcdAMD64PutUint32Base ∧ readLE k.mem (k.regs 4) 8 = btcdAMD64BinaryFastBase + 1187 ∧
    k.regs 0 = btcdAMD64ZeroBase ∧ k.regs 3 = tagPtr ∧ k.regs 1 = 4 ∧ k.regs 7 = 4 ∧
    (k.regs 6).truncate 32 = method.toUInt32.toBitVec ∧
    ShaStream.At k.mem hashPtr (Codec.encode done.ctx.effective)

/-- The checked call passes the selected uint32 word and allocated
four-byte slice to the measured little-endian method. -/
theorem xLegacyTagMethod (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagMethod tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyTagBuffer bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyTagBuffer at path
  unfold XLegacyTagMethod XTagMethodThrough
  apply XTagBufferThrough.advance path
  intro ptr w g x q z b done ready _
  obtain ⟨k, steps, call, fs⟩ := ready.invoke done.ctx.space
  exact ⟨k, steps, call, fs, call.pc, by rw [call.caller.1, call.link], call.order,
    call.slice.1, call.slice.2.1, call.slice.2.2, call.value, call.live.held.data.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyTagMethod_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagMethod tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTagMethod (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
