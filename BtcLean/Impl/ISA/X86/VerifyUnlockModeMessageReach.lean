import BtcLean.Impl.ISA.X86.VerifyUnlockModeTrailerWritten
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsWitness

/-!
  # The complete signing preimage

  The same decision and effective vectors reach both final calls
  under every private writer assignment.

  Checked claims:
  * All signing bytes are in the measured receiver before Finalize.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

/-- The two remaining responses are independent of all earlier
writer scratch choices. -/
def ModeMessageThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (size : hash.length = 20)
    (next : State → State → State → Prop) : Prop :=
  ModeOutputsThrough method tx i input coin hash sig pub size (fun d _ endRows =>
    ∀ lock tag, ∃ message,
      ModeTrailerWritten method tx.body i coin hash sig.data size endRows message lock tag ∧
      next d endRows message)

/-- The decision and both checked loops precede every trailer response. -/
theorem reachModeMessage (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second
        choices finish one two ready rows endRows lock tag message},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      ModeCountWritten method tx i hash sig.data s start out first second →
      ModeInputsWritten method tx.body i coin hash sig.data size choices out finish →
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two →
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready endRows →
      ModeTrailerWritten method tx.body i coin hash sig.data size endRows message lock tag →
        next d endRows message) :
    ModeMessageThrough method tx i input coin hash sig pub size next := by
  apply reachModeOutputs limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready rows endRows version count inputs outputCount outputs lock tag
  obtain ⟨message, written⟩ := outputs.trailer regular lock tag
  exact ⟨message, written, after version count inputs outputCount outputs written⟩

/-- For every regular weighted spend the actual SHA receiver and byte
count agree with the independent preimage through the method word. -/
theorem reachModeMessage_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let bytes := Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data)
      tx.body i method.toUInt32
    ModeMessageThrough method tx i input coin hash sig pub size (fun d _ endState =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      endState.pc = coreAMD64SignatureHashBase + 1045 ∧
      readLE endState.mem (writerContext + 96) 8 = word bytes.length ∧
      Core.Sha.Buffered endState.mem writerContext bytes) := by
  intro bytes
  apply reachModeMessage (Spend.TxLimits.of_weight weight member) selected seq pk size same
    good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready rows endRows lock tag message
    version count inputs outputCount outputs written
  exact ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    written.pc, written.stream.count, written.stream⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
