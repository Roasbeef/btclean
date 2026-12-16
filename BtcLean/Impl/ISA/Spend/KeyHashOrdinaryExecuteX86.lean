import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryVerdictX86

/-!
  # Both ordinary x86-64 CHECKSIG outcomes at the public caller

  Checked claims:
  * The independently computed decision determines the actual nil test and stack depth.
  * The positive and negative paths use the same measured operands and reply rule.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8} {verdict : Bool}

/-- The checked ECDSA reply to the reached call continues through
the active stack and the public return for each final stack choice. -/
def XOrdinaryExecute (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  XOrdinaryVerdictThrough tx i input hash signature key method verdict fun a t =>
    ∀ scratch, ∃ last result, DispatchPublished m i sig hash signature verdict scratch a t last ∧
      DispatchOutcome m verdict last result

/-- The two pushes parse, the key matches and the regular digest path
applies. The actual nil test then agrees with Script after every
admitted private stack choice, for both ECDSA outcomes. -/
theorem xOrdinaryExecute (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XOrdinaryExecute tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacySigner bounds ordered selected spent unlock locking size same passed
    last regular
  have agrees : Ecdsa.verifyEncoded false key.data signature.data.dropLast
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val =
        scriptCheck .none coins i tx := by
    rw [scriptCheck_keyHash ordered selected spent unlock locking size, decide_eq_true same,
      Bool.true_and, keyHashSignature_code size last]
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply path.reply unlock valid fit size agrees
  dsimp only
  intro z a t call code fixed entered bit scratch
  exact entered.finish call code fixed bit ok unlock size scratch

/-- Block weight gives the layout bounds for both public outcomes. -/
theorem xOrdinaryExecute_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XOrdinaryExecute tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xOrdinaryExecute (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
