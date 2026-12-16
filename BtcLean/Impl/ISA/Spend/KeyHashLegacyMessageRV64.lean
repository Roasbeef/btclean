import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireMessage
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagWriterRV64

/-!
  # The complete RV64 ordinary signing stream

  Checked claims:
  * The actual SHA writer receives the method after the complete modified body.
  * The callback returns to the original driver with the exact legacy preimage.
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

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- Every continuation starts at the same checked method writer. -/
theorem RVTagWriterThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVTagWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d t : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagWriter x.mem method (Codec.encode body) t →
      P ptr w b x d t → Q ptr w b x d t) :
    RVTagWriterThrough tx i input hash signature key method verdict Q := by
  unfold RVTagWriterThrough at path ⊢
  apply RVTagMethodThrough.advance path
  intro ptr w b x d k size body call choice
  obtain ⟨t, steps, hx, state, rest⟩ := choice
  exact ⟨t, steps, hx, state, more state rest⟩

/-- The last write uses the current state and the measured method
bytes. Each allowed response resumes the same callback and driver. -/
def RVMessageThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVTagWriterThrough tx i input hash signature key method verdict fun ptr w b x d t =>
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      let link := btcdRV64BinaryWriteBase + 134
      ShaWriteRequest link (Codec.encode body) (Codec.encode method.toUInt32) t ∧
      ∀ scratch, ∃ u v,
        ShaWriteGrant scratch link (Codec.encode body) (Codec.encode method.toUInt32) t u ∧
        CheckedTrace permissions u v ∧
        MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
          tx.body i method.toUInt32) v ∧ next ptr w b x d v

/-- The checked callback returns nil to the original double-hash driver.
Its receiver represents the independent signing preimage. Mathematically
finalizing and hashing again gives the selected legacy digest. -/
def RVLegacyMessage (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVMessageThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64DoubleHashRawBase + 176 ∧ v.regs 10 = 0 ∧ v.regs 11 = 0 ∧
    let code := keyHashCode hash signature.data
    let ptr := readLE v.mem (v.regs 2 + 96) 8
    ShaStream.At v.mem ptr (Sighash.legacyPreimage code tx.body i method.toUInt32) ∧
      Sha256.sha256 (ShaStream.finish v.mem ptr) = (Sighash.legacy code tx i method.toUInt32).val

/-- The measured SHA update appends the method to the serialized body
before both real returns. The stored receiver agrees with the
independent signing message for every nonexceptional mode. -/
theorem rvLegacyMessage (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyMessage tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyTagWriter bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyTagWriter at path
  unfold RVLegacyMessage RVMessageThrough
  apply RVTagWriterThrough.advance path
  intro ptr w b x d t hx body writer _
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have req := writer.request (signingMethodRoom bounds hx)
  refine ⟨hx, req, ?_⟩
  intro scratch
  obtain ⟨u, grant⟩ := req.grant scratch
  obtain ⟨v, steps, state⟩ := writer.message hx valid regular grant
  refine ⟨u, v, grant, steps, state, state.pc, state.result.1, state.result.2, ?_⟩
  rw [state.caller.1]
  exact state.digest valid regular

/-- Block weight and membership supply the same complete signing stream. -/
theorem rvLegacyMessage_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyMessage tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyMessage (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
