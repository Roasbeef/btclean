import BtcLean.Impl.ISA.X86.EngineWitnessPatternHeader
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPatternX86

/-!
  # The checked signature header at the legacy append

  Checked claims:
  * The guarded allocator reply leads to exactly the Script header
    for every signature width and every allowed private stack.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The actual request fixes the live signature length and the allocator
response precedes the checked stores at the corresponding return site. -/
def XLegacyHeader (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
      PatternSaved signature j k ∧ PatternCode k.mem ∧
      ∀ scratch, ∃ g o, BufferGrant patternAllocSP patternPtr
        (X86.Execute.patternLink signature.data.length) scratch k g ∧
        PatternHeader signature g o

/-- For each admitted runtime scratch state the encoder writes exactly
the independent header and reaches its common append instruction. -/
theorem xLegacyHeader (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyHeader tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply XLegacyThrough.advance (xLegacyPattern bounds ordered selected spent unlock locking size
    same passed)
  rintro r x j t _ _ ⟨l, k, start, request, saved, images⟩
  refine ⟨l, k, start, request, saved, images, ?_⟩
  intro scratch
  obtain ⟨g, grant⟩ := request.grant saved images scratch
  obtain ⟨o, header⟩ := request.header saved images grant
  exact ⟨g, o, grant, header⟩

/-- Every selected transaction within the weight limit reaches this
same header for all admitted runtime choices. -/
theorem xLegacyHeader_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyHeader tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyHeader (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
