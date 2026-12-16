import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputReach

/-!
  # The RV64 method-one output count in the SHA stream

  Recover the actual receiver counter and identify its prefix
  by the number of completed inputs and width of the count.

  Checked claims:
  * The output count register matches the original vector.
  * The written prefix ends just before the first output.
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


/-- The prefix through the output count contains the completed
input vector followed by the original output count encoding. -/
theorem outputCount_length {body : TxBody} {sig : List UInt8}
    (valid : i < body.inputs.val.length) (size : hash.length = 20) :
    (outputBytes body i 0 hash sig size).length =
      (inputPrefix body 1).length + 41 * body.inputs.val.length +
        (Spend.keyHashCode hash sig).length +
        (CompactSize.encode (UInt64.ofNat body.outputs.val.length)).length := by
  have len := Core.Legacy.records_length (sig := sig) valid size (le_refl _)
  dsimp only at len
  rw [ite_eq_left valid] at len
  rw [outputBytes_start valid, List.length_append, inputBytes, len]

/-- One linked return from the count writer carries the exact
independent prefix, byte counter and original output count. -/
theorem existsOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let n := (inputPrefix tx.body 1).length + 41 * tx.body.inputs.val.length +
      (Spend.keyHashCode hash signature.data).length +
        (CompactSize.encode (UInt64.ofNat tx.body.outputs.val.length)).length
    ∃ entry out : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 1126 ∧ out.regs 18 = word tx.body.outputs.val.length ∧
      readLE out.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered out.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          1).take n) := by
  intro n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachOutputCount_of_weight weight member ordered selected spent seq pk size same shape
      last).witness
  have len : (outputBytes tx.body i 0 hash signature.data size).length = n :=
    outputCount_length valid size
  have take := Core.Legacy.outputs_take (sig := signature.data) valid size (Nat.zero_le _)
  dsimp only at take
  unfold outputBytes at len
  rw [len] at take
  have count := live.stream.count
  rw [outputBytes, len] at count
  exact ⟨entry, out, origin, test, pc, live.args.1, count, by rw [take]; exact live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
