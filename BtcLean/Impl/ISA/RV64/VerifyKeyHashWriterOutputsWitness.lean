import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputsReach

/-!
  # The complete output prefix in RV64 signing

  The lock-time load follows the last original output, or the
  output count if there are none. Exactly the four-byte lock time
  and four-byte method remain.

  Checked claims:
  * The buffered receiver contains the independent preimage except its last eight bytes.
  * The count word measures that same prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}


/-- The last output leaves exactly eight bytes before the end
of the independently specified method-one signing preimage. -/
theorem outputs_length {body : TxBody} {sig : List UInt8}
    (valid : i < body.inputs.val.length) (size : hash.length = 20) :
    (outputBytes body i body.outputs.val.length hash sig size).length =
      (Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig) body i 1).length - 8 := by
  have lock : (Codec.encode body.lockTime).length = 4 := encodeBitVecLE_length _ _
  have method : (Codec.encode (1 : UInt32)).length = 4 := encodeBitVecLE_length _ _
  rw [← Core.Legacy.outputs_complete (sig := sig) valid size, List.length_append,
    List.length_append, lock, method, outputBytes]
  omega

/-- Some checked execution reaches the lock-time load with the
count word and buffered SHA state for all preceding signing bytes. -/
theorem existsOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let preimage := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data)
      tx.body i 1
    let n := preimage.length - 8
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 710 ∧
      readLE out.mem (context + 96) 8 = word n ∧
      Core.Sha.Buffered out.mem context (preimage.take n) := by
  intro preimage n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachOutputs_of_weight weight member ordered selected spent seq pk size same shape
      last).witness
  have len : (outputBytes tx.body i tx.body.outputs.val.length hash signature.data size).length =
      n := outputs_length valid size
  have take := Core.Legacy.outputs_take (sig := signature.data) valid size (le_refl _)
  dsimp only at take
  unfold outputBytes at len
  rw [len] at take
  have count := live.stream.count
  rw [outputBytes, len] at count
  exact ⟨entry, out, origin, test, pc, count, by rw [take]; exact live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
