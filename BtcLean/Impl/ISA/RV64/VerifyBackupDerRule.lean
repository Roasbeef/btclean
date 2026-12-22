import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Flags
import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError

/-!
  # Signature encoding rejection for the selected input

  A failed signature encoding is independent of the hash type, witness
  and signature verifier. Remove exactly the last byte before checking
  the strict encoding rule.

  Checked claims:
  * The consensus flags and bytes select Core's rejection branch.
  * The independent Script verdict rejects the same selected input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {signature key : Script.Token}

open BtcLean.Secp256k1

/-- The signature encoding test fails exactly when DERSIG is enabled
and the nonempty push has a non-strict body before its hash type. -/
theorem encodingFails (flags : Flags) (ne : left ≠ []) :
    KeyHash.Bip66.allowed flags left = false ↔
      flags.derSig = true ∧ Der.isStrict left.dropLast = false := by
  have equality := KeyHash.Bip66.rule_result flags left
  rw [Spend.keyHash_encoding flags ne] at equality
  cases bit : flags.derSig <;> cases body : Der.isStrict left.dropLast <;>
    cases answer : KeyHash.Bip66.allowed flags left <;> simp_all

/-- A non-strict signature push under DERSIG makes Script reject the
selected input, whatever its witness or cryptographic decision. -/
theorem scriptFailsEncoding (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (onFlag : flags.derSig = true)
    (invalid : Der.isStrict signature.data.dropLast = false) :
    Script.scriptCheck flags coins i tx = false := by
  rw [Spend.scriptCheck_keyHashFlags flags ordered selected spent seq lock size, onFlag, invalid]
  simp

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
