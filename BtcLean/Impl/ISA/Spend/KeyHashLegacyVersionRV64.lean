import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyRV64

/-!
  # The first RV64 SHA-256 call from the transaction writer

  Checked claims:
  * The selected transaction supplies the four version bytes at the actual writer.
  * Each private stack choice keeps both caller frames and the initial digest.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

open BtcLean.Serialize

/-- The body and its scratch grant are the ones that supplied this entry. -/
theorem RVBodyThrough.advance {P Q : Word → State → State → State → State → Prop}
    (path : RVBodyThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x a r d : State} {second : Memory},
      ScratchGrant second a r → SerializerBody x.mem tx i hash signature.data method ptr r d →
      P ptr w b x d → Q ptr w b x d) :
    RVBodyThrough tx i input hash signature key method verdict Q := by
  unfold RVBodyThrough at path ⊢
  apply RVScratchThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant _ ⟨d, body, prior⟩
  exact ⟨d, body, more grant body prior⟩

/-- Extend the reached transaction body at the first writer invocation. -/
def RVVersionThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVBodyThrough tx i input hash signature key method verdict fun ptr w b x d =>
    ∃ t, VersionAt x.mem method tx.body.version d t ∧ next ptr w b x d t

/-- The indirect SHA-256 call presents the exact version slice and
the initialized receiver, before any writer response. -/
def RVLegacyVersion (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVVersionThrough tx i input hash signature key method verdict fun _ _ _ _ _ t =>
    t.pc = btcdRV64ShaWriteBase ∧ t.regs 1 = btcdRV64TxEncodeBodyBase + 136 ∧
    t.regs 5 = btcdRV64ShaWriteBase ∧ Text.Mapped t.pc btcdRV64ShaWrite t.mem ∧
    t.regs 11 = SerializerChannel.buffer ∧ t.regs 12 = 4 ∧ t.regs 13 = 8 ∧
    HashInitial t.mem (t.regs 10) ∧
    ShaReply.argument t.mem (t.regs 11) (t.regs 12) = Codec.encode tx.body.version

/-- The ordinary selected mode reaches the linked writer with the
original version, scratch pointer, slice length and receiver. -/
theorem rvLegacyVersion (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyVersion tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyBody bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyBody at path
  unfold RVLegacyVersion RVVersionThrough
  apply RVBodyThrough.advance path
  intro ptr w b x a r d second grant body _
  obtain ⟨t, state⟩ := body.version grant
  have mapped := state.methods.shaWrite.1
  rw [← state.call.pc] at mapped
  exact ⟨t, state, state.call.pc, state.call.link, state.call.target, mapped,
    state.call.args.2.1, state.call.args.2.2.1, state.call.args.2.2.2, state.initial,
    state.argument⟩

/-- Block weight supplies the transaction size bounds for the same writer entry. -/
theorem rvLegacyVersion_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyVersion tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyVersion (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
