import BtcLean.Impl.ISA.RV64.EngineWitnessPatternFind
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPatternRV64

/-!
  # The measured RV64 deletion operands on the selected transaction

  Checked claims:
  * Every allowed allocator scratch gives the encoder's actual
    return and the linked findAndDelete call.
  * The input pattern contains exactly the independent Script
    push of the entire signature including its hash type.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The selected input reaches the deletion helper with the actual
program and encoded signature for any allocator scratch bytes. -/
def RVLegacyFind (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
    ∀ scratch, ∃ u v w y z f,
      PatternAllocation scratch signature.data l u ∧ PatternFilled j signature.data u v ∧
      PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
      PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
      findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
        (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data

/-- After encoding the full signature, the removal helper calls the
deletion routine with exactly the inputs to legacy script signing. -/
theorem rvLegacyFind (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyFind tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply RVLegacyThrough.advance (rvLegacyPattern bounds ordered selected spent unlock locking
    size same passed)
  rintro m t x j call ⟨k, l, start, ask⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, grant⟩ := ask.allocate call.input.2.2.2.2 scratch
  obtain ⟨v, fill⟩ := grant.fill call start ask
  obtain ⟨w, move⟩ := fill.transfer call start ask grant
  obtain ⟨y, copy⟩ := move.copy (move.source call start ask grant fill) fill.limit
  obtain ⟨z, result⟩ := copy.finish call start ask grant fill move
  obtain ⟨f, find⟩ := result.find call copy size
  exact ⟨u, v, w, y, z, f, grant, fill, move, copy, result, find, find.inputs size fill.limit⟩

/-- A selected transaction within the block weight bound reaches
the same two deletion operands under the explicit runtime services. -/
theorem rvLegacyFind_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyFind tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvLegacyFind (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
