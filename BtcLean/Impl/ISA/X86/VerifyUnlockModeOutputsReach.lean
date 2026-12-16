import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsWritten
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCountWitness

/-!
  # The complete effective output vector

  Each independent assignment of scratch stays tied to one selected
  transaction through the two checked loops.

  Checked claims:
  * The receiver reaches lock time with the exact preimage prefix.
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

/-- All count responses admit every private reply for the measured
output rows. The final state and count return feed the next stage. -/
def ModeOutputsThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (size : hash.length = 20)
    (next : State → State → State → Prop) : Prop :=
  ModeOutputCountThrough method tx i input coin hash sig pub size (fun d _ ready =>
    ∀ rows, ∃ last,
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready last ∧
      next d ready last)

/-- The next stage can use both observed loops from the original decision. -/
theorem reachModeOutputs (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second
        choices finish one two ready rows endRows},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      ModeCountWritten method tx i hash sig.data s start out first second →
      ModeInputsWritten method tx.body i coin hash sig.data size choices out finish →
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two →
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready endRows →
        next d ready endRows) :
    ModeOutputsThrough method tx i input coin hash sig pub size next := by
  apply reachModeOutputCount limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready version count inputs outputCount rows
  obtain ⟨endRows, active⟩ := outputCount.writeOutputs regular rows
  exact ⟨endRows, active, after version count inputs outputCount active⟩

/-- Under the block weight bound the receiver always reaches the
lock-time block with the exact prefix through every output. -/
theorem reachModeOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let code := Spend.keyHashCode hash sig.data
    let n := (modeOutputBytes method tx.body i hash sig.data size
      (Core.Legacy.outputCount tx.body i method.toUInt32)).length
    ModeOutputsThrough method tx i input coin hash sig pub size (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + 981 ∧
      readLE out.mem (writerContext + 96) 8 = word n ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take n)) := by
  intro code n
  apply reachModeOutputs (Spend.TxLimits.of_weight weight member) selected seq pk size same
    good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready rows endRows prior count inputs outputCount written
  exact ⟨prior.decision.agrees weight member ordered selected spent seq pk size same good,
    written.pc, written.live.prefix regular le_rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
