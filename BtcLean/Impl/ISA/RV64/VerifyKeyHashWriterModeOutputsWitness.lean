import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsReach

/-!
  # RV64 measured bytes through all effective outputs

  The measured length is the independent preimage length less
  the lock time and method. Each of those contributes four bytes.

  Checked claims:
  * The receiver length excludes exactly the final eight bytes.
  * A reached stream agrees with the whole independent prefix.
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

/-- The remaining lock time and method account for exactly eight
bytes of the regular signing preimage. -/
theorem outputs_length (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20) :
    (outputs body i (outputCount body i method.toUInt32) method
      (Spend.LegacyInputs.keyHashScript hash signature size)).length =
      (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
        method.toUInt32).length - 8 := by
  have lock : (Codec.encode body.lockTime).length = 4 := encodeBitVecLE_length _ _
  have tag : (Codec.encode method.toUInt32).length = 4 := encodeBitVecLE_length _ _
  rw [← Core.Legacy.output_complete (sig := signature) valid regular size, List.length_append,
    List.length_append, lock, tag, outputs]
  omega

/-- A concrete response path reaches the lock-time load with
all preceding signing bytes and the measured receiver count. -/
theorem existsOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬ (isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let preimage := Script.Sighash.legacyPreimage (Spend.keyHashCode hash token.data)
      tx.body i method.toUInt32
    let n := preimage.length - 8
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64SignatureHashBase + 710 ∧
      readLE out.mem (context + 96) 8 = word n ∧
      Core.Sha.Buffered out.mem context (preimage.take n) := by
  intro preimage n
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨entry, out, origin, test, pc, live, _⟩ :=
    (reachOutputs_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  have len := outputs_length (signature := token.data) valid regular size
  have take := Core.Legacy.output_take (sig := token.data) valid regular size le_rfl
  dsimp only at take
  unfold outputs at len
  rw [len] at take
  have count := live.stream.count
  rw [outputs, len] at count
  exact ⟨entry, out, origin, test, pc, count, by rw [take]; exact live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
