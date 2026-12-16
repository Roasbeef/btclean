import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCount

/-!
  # The live output count after the complete input path

  Any continuation after the count observes the same transaction
  and all earlier service choices.

  Checked claims:
  * All ordinary matching callers submit exactly the selected count.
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

/-- Every admitted input path leads through both possible output
count writes under arbitrary independent writer scratch. -/
def ModeOutputCountThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (size : hash.length = 20)
    (next : State → State → State → Prop) : Prop :=
  ModeInputsThrough method tx i input coin hash sig pub size (fun d _ _ finish =>
    ∀ one two, ∃ ready,
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      next d finish ready)

/-- The next stage can use the original decision and each prior
write together with the reached count state. -/
theorem reachModeOutputCount (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second
        choices finish one two ready},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      ModeCountWritten method tx i hash sig.data s start out first second →
      ModeInputsWritten method tx.body i coin hash sig.data size choices out finish →
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two →
        next d finish ready) :
    ModeOutputCountThrough method tx i input coin hash sig pub size next := by
  apply reachModeInputs limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    work finish version count inputs one two
  have source := inputs.outputSource version count (seq.bounds sig (by simp)).2
  obtain ⟨ready, result⟩ := inputs.writeOutputCount source regular one two
  exact ⟨ready, result, after version count inputs result⟩

/-- The receiver contains the exact prefix through the output
count after every regular weighted caller and every private reply. -/
theorem reachModeOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let code := Spend.keyHashCode hash sig.data
    let n := (modeOutputBytes method tx.body i hash sig.data size 0).length
    ModeOutputCountThrough method tx i input coin hash sig pub size (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + outputResume method ∧
      readLE out.mem (writerContext + 96) 8 = word n ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take n)) := by
  intro code n
  apply reachModeOutputCount (Spend.TxLimits.of_weight weight member) selected seq pk size same
    good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish one two ready prior count inputs written
  exact ⟨prior.decision.agrees weight member ordered selected spent seq pk size same good,
    written.pc, written.live.prefix regular (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
