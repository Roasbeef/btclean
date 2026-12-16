import BtcLean.Impl.ISA.X86.VerifyUnlockModeInputs

/-!
  # The output branch after the actual input writes

  The continuation shares its earlier decision and version and count
  states with the reached output branch.

  Checked claims:
  * Every effective vector agrees with the independent signing prefix.
  * The decision uses the selected caller for every writer response.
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


/-- Each version and count call leads to a complete input traversal
with independent private scratch for each call at each position. -/
def ModeInputsThrough (method : UInt8) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (size : hash.length = 20)
    (next : State → State → State → State → Prop) : Prop :=
  ModeCountThrough method tx i input coin hash sig pub (fun d s out =>
    ∀ choices, ∃ finish,
      ModeInputsWritten method tx.body i coin hash sig.data size choices out finish ∧
      next d s out finish)

/-- The next stage receives the measured states from the same
constructor, initial words, and effective input loop. -/
theorem reachModeInputs (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second
        choices finish},
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      ModeCountWritten method tx i hash sig.data s start out first second →
      ModeInputsWritten method tx.body i coin hash sig.data size choices out finish →
        next d s out finish) :
    ModeInputsThrough method tx i input coin hash sig pub size next := by
  apply reachModeCount limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second prior count work
  obtain ⟨finish, written⟩ :=
    count.writeInputs prior limits selected size (seq.bounds sig (by simp)).2 work
  exact ⟨finish, written, after prior count written⟩

/-- The reached receiver contains all effective inputs in wire order,
with the selected script and the sequences required by the method. -/
theorem reachModeInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let code := Spend.keyHashCode hash sig.data
    let n := (inputPrefix tx.body method.toUInt32).length +
      41 * inputCount tx.body method.toUInt32 + code.length
    ModeInputsThrough method tx i input coin hash sig pub size (fun d _ _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      out.pc = coreAMD64SignatureHashBase + 960 ∧
      out.regs 14 = word (inputCount tx.body method.toUInt32) ∧
      readLE out.mem (writerContext + 96) 8 = word n ∧
      Core.Sha.Buffered out.mem writerContext
        ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take n)) := by
  intro code n
  apply reachModeInputs (Spend.TxLimits.of_weight weight member) selected seq pk size same good
    last regular
  intro ptr address array v u t d ctor back call scratch s start out first second
    choices finish prior count written
  exact ⟨prior.decision.agrees weight member ordered selected spent seq pk size same good,
    written.pc, written.live.regs.2.2.1, written.live.inputPrefix written.live.source.valid
      regular size⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
