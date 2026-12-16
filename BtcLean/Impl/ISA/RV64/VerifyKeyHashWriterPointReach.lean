import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPointPath
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountWitness

/-!
  # RV64 Core reaches the script test after the first outpoint

  The hash caller fixes the transaction and the selected row.
  The first row need not be selected. The two checked requests
  consume exactly its transaction ID and output number.

  Checked claims:
  * The input loop reaches +588 after writing the first outpoint.
  * The receiver holds the exact method-one prefix at that point.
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


/-- A matching input selects the original transaction. Every allowed
prefix execution then writes its first outpoint before testing which
script to serialize. -/
theorem reachPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let valid := (List.getElem?_eq_some_iff.mp selected).choose
    let active : 0 < tx.body.inputs.val.length := Nat.zero_lt_of_lt valid
    let bytes := inputBytes tx.body i 0 hash signature.data size
    let x := tx.body.inputs.val[0]
    CountThrough tx i coin input hash signature key 1 (Script.scriptCheck .none coins i tx)
      fun entry out => ∃ start, CheckedTrace permissions out start ∧
        start.pc = coreRV64SignatureHashBase + 312 ∧
        PointThrough bytes x start fun t =>
          t.pc = coreRV64SignatureHashBase + 588 ∧
          InputCursor entry tx.body i 0 (pointBytes bytes x) t ∧
          Core.Sha.Buffered t.mem context
            ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
              1).take ((inputPrefix tx.body 1).length + 36)) := by
  intro valid active bytes x
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachCount_of_weight weight member ordered selected spent seq pk size same shape
    last (fun h => (by decide : ¬ Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1)).extend
  intro ptr address array r q v entry out hashCall _ ready _
  have image := hashCall.memory.inputs.image
  obtain ⟨start, path, pc, cursor⟩ := ready.beginAll image size valid signature.data
  refine ⟨start, path, pc, (cursor.writePoint size image limits selected active pc).extend ?_⟩
  rintro t ⟨back, live⟩
  refine ⟨back, live, ?_⟩
  have preimage := point_prefix size valid active live
  rw [inputBytes, ← Core.Legacy.inputPrefix_eq valid] at preimage
  exact preimage

/-- The selected caller reaches a concrete receiver holding the
preimage through row zero, with both position registers intact. -/
theorem existsPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    ∃ entry t : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      t.pc = coreRV64SignatureHashBase + 588 ∧ t.regs 22 = 0 ∧ t.regs 27 = word i ∧
      readLE t.mem (context + 96) 8 = word ((inputPrefix tx.body 1).length + 36) ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          1).take ((inputPrefix tx.body 1).length + 36)) := by
  obtain ⟨entry, _, _, _, _, origin, test, _, _, _, _, _, _, _, _, point⟩ :=
    (reachPoint_of_weight weight member ordered selected spent seq pk size same shape last).witness
  obtain ⟨_, _, _, _, _, second⟩ := WriteThrough.witness point
  obtain ⟨_, t, _, _, _, back, live, preimage⟩ := second.witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, _, chosen⟩ := live.regs
  refine ⟨entry, t, origin, test, back, walk, chosen, ?_, preimage⟩
  have count := live.stream.count
  rw [pointBytes_length, inputBytes, ← Core.Legacy.inputPrefix_eq
    (List.getElem?_eq_some_iff.mp selected).choose] at count
  exact count

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
