import BtcLean.Impl.ISA.X86.EngineWitnessCloneInput
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTypedX86

/-!
  # X86-64 transaction copy to the first input test

  Checked claims:
  * Each choice of private scratch reaches the original input count,
    actual fresh input array and measured local header.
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

/-- The first input test follows three distinct typed grants and
two intervening checked paths, with a live prefix of length zero. -/
def XLegacyInputs (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCloneThrough tx i input hash signature key method verdict fun _ a b =>
    CloneTypes a.mem ∧ ∃ space : TxCopy.Buffers permissions tx.body,
      ∀ first second third : Memory, ∃ c d e f g z,
        CloneLaunch tx.body space first second third b c d e f g ∧
        CloneCursor tx.body g z ∧ CloneInput tx.body i a b 0 z

/-- The checked path reaches the input loop with both live tables and
all three typed replies, for every independent choice of scratch. -/
theorem xLegacyInputs (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputs tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XCloneThrough.advance (xLegacyTyped bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro ptr t a b entry start ⟨sizes, space, firstGrant⟩
  refine ⟨sizes, space, ?_⟩
  intro first second third
  obtain ⟨c, inputs⟩ := firstGrant first
  obtain ⟨d, e, pair⟩ := inputs.pair entry sizes start second
  obtain ⟨f, g, launch⟩ := pair.launch entry sizes start third
  obtain ⟨z, cursor⟩ := launch.cursor entry start
  exact ⟨c, d, e, f, g, z, launch, cursor, cursor.beginInputs start launch⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputs_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputs tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputs (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
