import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModePoint
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptSource

/-!
  # From the selected RV64 hash entry to the first outpoint

  ANYONECANPAY starts directly at the signed row. Otherwise the
  first row is original input zero. The same weighted caller and
  protocol supply all four writes through the first outpoint.

  Checked claims:
  * All responses to the measured requests preserve the independent prefix.
  * A concrete response sequence reaches the appropriate continuation.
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

variable {tx : Tx} {coin : Coin} {input : TxIn} {key token : Script.Token}
    {coins : List Coin} {b : BtcLean.Block}

/-- Every regular mode reaches the first measured outpoint through
the original caller and all previous SHA responses. -/
theorem reachPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let valid := (List.getElem?_eq_some_iff.mp selected).choose
    let active := Nat.zero_lt_of_lt (Core.Legacy.selectedInput_valid valid method.toUInt32)
    let bytes := records tx.body i 0 method (Spend.LegacyInputs.keyHashScript hash token.data size)
    let pos := Core.Legacy.inputSource_valid valid active
    let x := tx.body.inputs.val[inputSource i 0 method.toUInt32]'pos
    CountThrough tx i coin input hash token key method (Script.scriptCheck .none coins i tx)
      fun entry out => ∃ start, CheckedTrace permissions out start ∧
        start.pc = coreRV64SignatureHashBase + 312 ∧
        PairThrough bytes x method start fun t =>
          t.pc = pointReturn method ∧
          (anyoneCanPay method.toUInt32 → readLE t.mem hashFrame 8 = word (104 * i)) ∧
          Cursor entry tx.body i 0 method (pointBytes bytes x) t ∧
          Core.Sha.Buffered t.mem context
            ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data) tx.body i
              method.toUInt32).take ((inputPrefix tx.body method.toUInt32).length + 36)) := by
  intro valid active bytes pos x
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  apply (reachCount_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry out hashCall _ ready _
  have image := hashCall.memory.inputs.image
  obtain ⟨start, path, pc, cursor, off⟩ := firstCursor ready image size valid
    (Spend.LegacyInputs.keyHashScript hash token.data size)
  refine ⟨start, path, pc,
    (cursor.writePoint size image limits (scriptSource hashCall size).held.1.bound
      selected active pc (fun _ => off)).extend ?_⟩
  rintro t ⟨back, saved, live⟩
  refine ⟨back, saved, live, ?_⟩
  have preimage := point_prefix size valid regular active live
  rw [records, ← Core.Legacy.inputPrefix_eq valid] at preimage
  exact preimage

/-- One admitted response sequence has the measured first outpoint
and both caller indices at the actual script decision. -/
theorem existsPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ entry t : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      t.pc = pointReturn method ∧ t.regs 22 = 0 ∧ t.regs 27 = word i ∧
      readLE t.mem (context + 96) 8 =
        word ((inputPrefix tx.body method.toUInt32).length + 36) ∧
      Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data) tx.body i
          method.toUInt32).take ((inputPrefix tx.body method.toUInt32).length + 36)) := by
  obtain ⟨entry, _, _, _, _, origin, test, _, _, _, _, _, _, _, _, point⟩ :=
    (reachPoint_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  obtain ⟨t, back, _, live, preimage⟩ := point.witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, _, chosen⟩ := live.regs
  refine ⟨entry, t, origin, test, back, walk, chosen, ?_, preimage⟩
  have count := live.stream.count
  rw [pointBytes_length, records, ← Core.Legacy.inputPrefix_eq
    (List.getElem?_eq_some_iff.mp selected).choose] at count
  exact count

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
