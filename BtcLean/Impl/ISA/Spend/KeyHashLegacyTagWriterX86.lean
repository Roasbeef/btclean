import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagMethodX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagWriter

/-!
  # The x86-64 signing suffix at the linked SHA writer

  Checked claims:
  * The final field of the preimage comes from the actual uint32 store and method call.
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

/-- Keep both preceding grants and the same little-endian invocation. -/
theorem XTagMethodThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XTagMethodThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z k : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      TagMethod q.mem (hashAccess done.ctx.space.outputs.grant) method
        (Codec.encode done.ctx.effective) k →
      P ptr w g x q z done k → Q ptr w g x q z done k) :
    XTagMethodThrough tx i input hash signature key method verdict Q := by
  unfold XTagMethodThrough at path ⊢
  apply XTagBufferThrough.advance path
  intro ptr w g x q z b done _ tail
  obtain ⟨k, steps, call, fs, rest⟩ := tail
  exact ⟨k, steps, call, fs, more call rest⟩

/-- The actual uint32 method returns through the fast encoder before
the original writer reloads the receiver and slice and calls SHA. -/
def XTagWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XTagMethodThrough tx i input hash signature key method verdict fun ptr w g x q z done k =>
    let access := hashAccess done.ctx.space.outputs.grant
    ∃ s u v t, X86.CheckedTrace access k s ∧ X86.Returns access s (· = u) ∧
      X86.Returns access u (· = v) ∧ X86.CheckedTrace access v t ∧
      TagWriter q.mem access method (Codec.encode done.ctx.effective) t ∧
      t.fsBase = k.fsBase ∧ next ptr w g x q z done t

/-- The submitted SHA slice is the encoding of the original method.
The receiver still represents the full encoded transaction. -/
def XLegacyTagWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XTagWriterThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done t =>
    t.pc = btcdAMD64ShaWriteBase ∧ readLE t.mem (t.regs 4) 8 = btcdAMD64BinaryWriteBase + 215 ∧
    t.regs 0 = hashPtr ∧ t.regs 3 = tagPtr ∧ t.regs 1 = 4 ∧ t.regs 7 = 4 ∧
    ShaReply.argument t.mem (t.regs 3) (t.regs 1) = Codec.encode method.toUInt32 ∧
    ShaStream.At t.mem (t.regs 0) (Codec.encode done.ctx.effective)

/-- The checked writer receives exactly the four measured bytes
to append to the transaction under the same caller choices. -/
theorem xLegacyTagWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyTagMethod bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyTagMethod at path
  unfold XLegacyTagWriter XTagWriterThrough
  apply XTagMethodThrough.advance path
  intro ptr w g x q z k done entry _
  obtain ⟨s, u, v, t, run, ret, back, send, call, fs⟩ := entry.write done.ctx.space
  exact ⟨s, u, v, t, run, ret, back, send, call, fs, call.pc, by rw [call.caller.1, call.link],
    call.args.1, call.args.2.1, call.args.2.2.1, call.args.2.2.2, call.bytes,
    by rw [call.args.1]; exact call.held.data.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyTagWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTagWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
