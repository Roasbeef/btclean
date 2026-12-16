import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterMessageReach

/-!
  # The RV64 signing receiver determines the legacy digest

  The receiver was populated by measured calls on the actual
  transaction and signing script. Resuming the SHA computation
  mathematically from that memory determines the legacy hash.

  Checked claims:
  * Finishing the receiver and hashing its result gives the independent digest.
  * The loaded byte counter and live receiver represent the complete preimage.
  * The execution here ends just before the digest destination is cleared.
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


open BtcLean.Sha256
open BtcLean.Script.Sighash

/-- Completing the measured SHA state and hashing its digest
once more yields the independent legacy signature hash. -/
theorem message_digest {sig : List UInt8} (valid : i < tx.body.inputs.val.length)
    (stream : Core.Sha.Buffered m context (message tx.body i hash sig)) :
    sha256 (stateBytes (Core.Sha.finish m context)) =
      (Script.Sighash.legacy (Spend.keyHashCode hash sig) tx i 1).bytes := by
  rw [stream.finish, legacy_eq_digest _ tx valid
    (fun h => False.elim ((by decide : ¬ isSingle (1 : UInt32)) h))]
  rfl

/-- One execution reaches +740 with the measured count, exact
message and a receiver that determines the independent digest. -/
theorem existsMessage_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let code := Spend.keyHashCode hash signature.data
    let bytes := legacyPreimage code tx.body i 1
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 740 ∧
      readLE out.mem (context + 96) 8 = word bytes.length ∧
      Core.Sha.Buffered out.mem context bytes ∧
      sha256 (stateBytes (Core.Sha.finish out.mem context)) =
        (Script.Sighash.legacy code tx i 1).bytes := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachMessage_of_weight weight member ordered selected spent seq pk size same shape
      last).witness
  exact ⟨entry, out, origin, test, pc, live.stream.count, live.stream,
    message_digest valid live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
