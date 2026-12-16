import BtcLean.Impl.ISA.Spend.KeyHashLegacyReleasedX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagCall

/-!
  # The x86-64 binary signing-method call

  Checked claims:
  * The checked callback enters BinaryWrite with the full method and paired writer.
  * The actual four bytes and little-endian method slot agree with the independent codec.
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

/-- Extend the reached callback for every choice of private send stack. -/
theorem XReleasedThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XReleasedThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z v : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      EncoderReturned q.mem method (Codec.encode done.ctx.effective) v →
      P ptr w g x q z done v → Q ptr w g x q z done v) :
    XReleasedThrough tx i input hash signature key method verdict Q := by
  unfold XReleasedThrough at path ⊢
  apply XDeferThrough.advance path
  intro ptr w g x q z k done _ children _ scratch
  obtain ⟨t, u, v, send, back, ret, state, fs, tail⟩ := children scratch
  exact ⟨t, u, v, send, back, ret, state, fs, more state tail⟩

/-- The measured method is passed by pointer through the linked
binary writer call under the same four transaction allocations. -/
def XTagCallThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XReleasedThrough tx i input hash signature key method verdict fun ptr w g x q z done v =>
    ∃ s, X86.CheckedTrace (hashAccess done.ctx.space.outputs.grant) v s ∧
      TagEntry q.mem method (Codec.encode done.ctx.effective) s ∧ s.fsBase = v.fsBase ∧
      next ptr w g x q z done s

/-- The actual arguments select the measured little-endian method and
hold the independent four-byte encoding of the original signing tag. -/
def XLegacyTagCall (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XTagCallThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done s =>
    s.pc = btcdAMD64BinaryWriteBase ∧
    readLE s.mem (s.regs 4) 8 = btcdAMD64CalcSignatureHashFuncBase + 118 ∧
    readLE s.mem (s.regs 1 + 32) 8 = btcdAMD64PutUint32Base ∧
    ShaReply.argument s.mem (s.regs 8) 4 = Codec.encode method.toUInt32 ∧
    ShaStream.At s.mem (s.regs 3) (Codec.encode done.ctx.effective)

/-- The actual binary writer receives the full signing method under
the same paired writer that encoded the complete edited transaction. -/
theorem xLegacyTagCall (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagCall tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyReleased bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyReleased at path
  unfold XLegacyTagCall XTagCallThrough
  apply XReleasedThrough.advance path
  intro ptr w g x q z v done state _
  obtain ⟨s, steps, entry, fs⟩ := state.tagCall (wirePrior done.ctx.space)
  refine ⟨s, steps, entry, fs, entry.pc, ?_, entry.slot, entry.argument, ?_⟩
  · rw [entry.caller.1, entry.link]
  rw [entry.writer.2]
  exact entry.data.ready.stream

/-- This result also follows under block weight and membership. -/
theorem xLegacyTagCall_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagCall tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTagCall (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
