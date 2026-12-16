import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeMessageExamples

/-!
  # Reading the returned RV64 digest on three regular paths

  The actual pointer supplies all 32 bytes. The same calls
  restore the original stack, saves and return address.

  Checked claims:
  * The measured result equals the independent digest at +316.
  * Each weighted example realizes a complete return.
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

/-- The actual linked regular hash return restores the caller
and points to all 32 bytes of the independently defined digest. -/
theorem existsHash_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ entry out : State, SelectedHash tx i coin hash token.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      out.pc = coreRV64CheckECDSASignatureBase + 316 ∧ GetOp.Restored entry.regs out.regs ∧
      out.regs 10 = hashResult ∧ ResultWrites entry.mem out.mem ∧
      ShaReply.argument out.mem (out.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes := by
  obtain ⟨entry, out, origin, test, post, _⟩ :=
    (reachHash_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  exact ⟨entry, out, origin, test, post.pc, post.restored, post.result, post.frame, post.digest⟩
open Spend.LegacyHashExample

/-- The reached return pointer and the original method give the same digest. -/
def ExampleHash (tx : Tx) (f : Fixture) (method : UInt8) : Prop :=
  ∃ entry out : State, SelectedHash tx 2 f.coin f.hash f.signature.data method entry ∧
    localTest entry = Script.scriptCheck .none [f.coin, f.coin, f.coin] 2 tx ∧
    out.pc = coreRV64CheckECDSASignatureBase + 316 ∧ GetOp.Restored entry.regs out.regs ∧
    out.regs 10 = hashResult ∧ ResultWrites entry.mem out.mem ∧
    ShaReply.argument out.mem (out.regs 10) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode f.hash f.signature.data) tx 2 method.toUInt32).bytes

/-- The actual fixture supplies a weighted witness at the checker return. -/
theorem Case.atHash {f : Fixture} {length : Nat} (c : Case tx f method length) :
    ExampleHash tx f method := by
  obtain ⟨b, weight, member⟩ := c.weighted
  let coins := [f.coin, f.coin, f.coin]
  have ordered : coins.length = tx.body.inputs.val.length := c.rows.symm
  exact existsHash_of_weight weight member ordered c.selected (by rfl) f.seq f.pk f.size f.same
    f.good c.last c.regular

/-- The isolated input, NONE and present SINGLE all return their
own independent digest at the original signature checker. -/
theorem hashExamples :
    ExampleHash bulk.tx bulk 0x81 ∧ ExampleHash noOutputs.tx noOutputs 2 ∧
      ExampleHash present presentSource 3 :=
  ⟨isolatedCase.atHash, noneCase.atHash, presentCase.atHash⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
