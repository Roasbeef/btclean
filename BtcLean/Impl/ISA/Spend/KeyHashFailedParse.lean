import BtcLean.Impl.ISA.Spend.KeyHashVerdict
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # Legacy key-hash rejection on either parser failure

  The signature parser receives the DER body after removing the
  method byte. It rejects out-of-range scalars even when lax DER
  parsing succeeds.

  Checked claims:
  * Either failed parse rules out the legacy signature check.
  * The selected input fails with clear flags for every commitment.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {sig pub hash : List UInt8}

/-- Failure of either the public key parser or the signature parser
rules out verification for the selected legacy digest. -/
theorem keyHashSignature_failedParse
    (failed : keyParses pub = false ∨ signatureParses sig.dropLast = false) :
    keyHashSignature tx i hash sig pub = false := by
  unfold keyHashSignature
  cases sig.getLast? with
  | none => rfl
  | some method => exact verifyEncoded_of_failed_parse failed

/-- With flags clear, the selected key-hash spend fails if either parser
rejects, including when the key matches the locking commitment. -/
theorem scriptCheck_failedParse (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    scriptCheck .none coins i tx = false := by
  rw [scriptCheck_keyHash ordered selected spent unlock locking size,
    keyHashSignature_failedParse failed, Bool.and_false]

end BtcLean.Impl.ISA.Spend
