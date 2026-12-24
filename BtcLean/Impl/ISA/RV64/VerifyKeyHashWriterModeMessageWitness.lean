import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeMessageReach

/-!
  # A reached SHA state determines the regular digest

  The measured byte count and buffered state identify the
  independent preimage before the actual digest setup.

  Checked claims:
  * Finalizing this state and hashing again gives the selected legacy digest.
  * The measured receiver is reached from a selected input under the weight bound.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
variable {tx : Tx} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {size : hash.length = 20} {verdict : Bool}
  {P Q : State → State → Prop}
open Core.Legacy (outputCount)

open BtcLean.Sha256
open BtcLean.Script.Sighash

/-- Completing the measured SHA state and hashing its digest
once more yields the independent legacy signature hash. -/
theorem message_digest {sig : List UInt8} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (stream : Core.Sha.Buffered m context (message tx.body i (Spend.keyHashCode hash sig) method)) :
    sha256 (stateBytes (Core.Sha.finish m context)) =
      (Script.Sighash.legacy (Spend.keyHashCode hash sig) tx i method.toUInt32).bytes := by
  rw [stream.finish, legacy_eq_digest _ tx valid
    (fun h => Nat.lt_of_not_ge fun le => regular ⟨h, le⟩)]
  rfl

/-- One execution reaches +740 with the measured count, exact
message and a receiver that determines the independent digest. -/
theorem existsMessage_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let code := Spend.keyHashCode hash token.data
    let bytes := legacyPreimage code tx.body i method.toUInt32
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 740 ∧
      readLE out.mem (context + 96) 8 = word bytes.length ∧
      Core.Sha.Buffered out.mem context bytes ∧
      sha256 (stateBytes (Core.Sha.finish out.mem context)) =
        (Script.Sighash.legacy code tx i method.toUInt32).bytes := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachMessage_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  exact ⟨entry, out, origin, test, pc, live.stream.count, live.stream,
    message_digest valid regular live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
