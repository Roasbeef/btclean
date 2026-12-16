import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxRefusal

/-!
  # Two witnessed public failures under lax DER

  Checked claims:
  * Each rejection follows the selected signing path and returns to its original public caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.Legacy (caller)
open LegacyWriter LegacyWriter.Modes
open BtcLean.Script.Sighash (isSingle)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {hash : List UInt8} {coins : List Coin} {b : BtcLean.Block} {method : UInt8}

/-- On a malformed signature or failed key parse, the ordinary
path witnesses zero and evaluation status two at the public caller. -/
theorem existsRegularRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : Spend.keyParses key.data = false ∨ Der.parseLax token.data.dropLast = none) :
    ∃ final, Rejection encode tx i coin hash token.data key.data method final := by
  obtain ⟨verdict, run⟩ := rejectRegular_of_weight encode weight member ordered selected spent
    seq pk size same shape last regular bad
  rw [verdict] at run
  exact run.witness shape

/-- On a malformed signature or failed key parse, the missing-output SINGLE
path witnesses zero and evaluation status two at the public caller. -/
theorem existsSingleRejection_of_weight (encode : Point → Vector UInt8 64)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (bad : Spend.keyParses key.data = false ∨ Der.parseLax token.data.dropLast = none) :
    ∃ ptr address array s final,
      SingleRejection encode tx i coin hash token.data key.data method ptr address array s
        final := by
  obtain ⟨verdict, run⟩ := rejectSingle_of_weight encode weight member ordered selected spent
    seq pk size same shape last single missing bad
  rw [verdict] at run
  exact run.witness shape

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
