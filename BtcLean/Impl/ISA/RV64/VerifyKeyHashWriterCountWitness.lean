import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountReach

/-!
  # RV64 input-count readback for the selected spend

  Taking a permitted response at each call produces a concrete
  reached state and a receiver holding the correct signing prefix.

  Checked claims:
  * The input loop admits an execution through the actual count helper.
  * Its receiver contains the leading bytes of the independent
    preimage for the selected checker code.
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

/-- A continuation that holds for all service choices holds for a
reached state after the count write, with the same checker and link. -/
theorem CountThrough.witness
    (h : CountThrough tx i coin input hash signature key method verdict P) :
    ∃ entry s call back out, SelectedHash tx i coin hash signature.data method entry ∧
      localTest entry = verdict ∧ AtCount tx.body i method entry s ∧
      CountSite tx.body i method entry s call ∧
      CompactPost call (countLink method) (inputPrefix tx.body method.toUInt32) back ∧
      CheckedTrace permissions back out ∧ AtInputs tx.body i method entry out ∧ P entry out := by
  obtain ⟨entry, _, _, s, origin, test, _, _, _, _, _, start, call, site, paths⟩ :=
    VersionThrough.witness h
  obtain ⟨back, post, out, run, live, result⟩ := paths.witness
  exact ⟨entry, s, call, back, out, origin, test, start, site, post, run, live, result⟩

/-- The selected matching input reaches +274 with the prefix of
the signing preimage for the original CHECKSIG operands. -/
theorem existsCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ entry s call back out, SelectedHash tx i coin hash signature.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧ AtCount tx.body i method entry s ∧
      CountSite tx.body i method entry s call ∧
      CompactPost call (countLink method) (inputPrefix tx.body method.toUInt32) back ∧
      CheckedTrace permissions back out ∧ AtInputs tx.body i method entry out ∧
      Core.Sha.Buffered out.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          method.toUInt32).take (inputPrefix tx.body method.toUInt32).length) := by
  obtain ⟨entry, s, call, back, out, origin, test, start, site, post, run, live, _⟩ :=
    (reachCount_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨entry, s, call, back, out, origin, test, start, site, post, run, live,
    live.prefix valid _⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
