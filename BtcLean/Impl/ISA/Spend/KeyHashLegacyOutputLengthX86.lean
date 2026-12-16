import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputAmountX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputCounted

/-!
  # The first x86-64 output length in SHA

  Checked claims:
  * The script count follows the first active amount under its own scratch choice.
  * All empty vectors retain their checked exit.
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

/-- Continue a reached output write without requiring a nonempty vector. -/
theorem XOutputAmountThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XOutputAmountThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q v : X86.State},
      AmountWritten tx i hash signature.data method ptr q 0 v →
      P ptr w g x q v → Q ptr w g x q v) :
    XOutputAmountThrough tx i input hash signature key method verdict Q := by
  unfold XOutputAmountThrough at path ⊢
  apply XOutputWriterThrough.advance path
  intro ptr w g x q s _ rest
  obtain ⟨cur, t, run, done | ⟨active, next⟩⟩ := rest
  · exact ⟨cur, t, run, .inl done⟩
  refine ⟨cur, t, run, .inr ⟨active, ?_⟩⟩
  intro scratch
  obtain ⟨v, update, sent, post⟩ := next scratch
  exact ⟨v, update, sent, more sent post⟩

/-- Each reached amount write is followed by its script length. -/
def XOutputLengthThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputAmountThrough tx i input hash signature key method verdict fun ptr w g x q s =>
    ∀ scratch, ∃ v, OutputLengthUpdate tx i hash signature.data method ptr q 0 scratch s v ∧
      OutputCounted tx i hash signature.data method ptr q 0 v ∧ next ptr w g x q v

/-- An active first output contributes the measured script length after its amount. -/
def XLegacyOutputLength (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputLengthThrough tx i input hash signature key method verdict fun ptr _ _ _ q v =>
    v.pc = btcdAMD64WriteVarBytesBufBase + 61 ∧ v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    ∃ sent : OutputCounted tx i hash signature.data method ptr q 0 v,
      ShaStream.At v.mem hashPtr (sent.held.amountBytes ++
        CompactSize.encode (UInt64.ofNat sent.held.item.scriptPubKey.code.val.length))

/-- The measured nested length call extends the output stream with the
canonical script length under every private stack choice. -/
theorem xLegacyOutputLength (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputLength tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutputAmount bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutputAmount at path
  unfold XLegacyOutputLength XOutputLengthThrough
  apply XOutputAmountThrough.advance path
  intro ptr w g x q s port _ scratch
  obtain ⟨v, update, sent⟩ := port.transmitLength scratch
  exact ⟨v, update, sent, sent.state.pc, sent.state.result.1, sent.state.result.2,
    sent, sent.state.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputLength_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputLength tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputLength (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
