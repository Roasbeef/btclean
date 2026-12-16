import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputsReach

/-!
  # A witnessed path through all outputs

  The scratch choices are explicit so the same state can be
  recovered for all earlier stages.

  Checked claims:
  * The exact prefix is observed at the checked lock-time entry.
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

/-- The complete output path can be recovered for every assignment
of scratch to both loops and the version and count calls. -/
theorem ModeOutputsThrough.witness {next : State → State → State → Prop}
    (run : ModeOutputsThrough method tx i input coin hash sig pub size next)
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) (one two : Memory)
    (rows : Nat → Fin 4 → Memory) :
    ∃ ptr address array v u t d ctor back call s start out finish ready endRows,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready endRows ∧
      next d ready endRows := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, ready,
      version, count, inputs, submitted, send⟩ :=
    ModeOutputCountThrough.witness run scratch first second work one two
  obtain ⟨endRows, written, result⟩ := send rows
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, ready,
    endRows, version, count, inputs, submitted, written, result⟩

/-- Every regular weighted invocation has a linked trace
through all effective outputs, even if there are none. -/
theorem existsModeOutputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) (one two : Memory)
    (rows : Nat → Fin 4 → Memory) :
    let code := Spend.keyHashCode hash sig.data
    let n := (modeOutputBytes method tx.body i hash sig.data size
      (Core.Legacy.outputCount tx.body i method.toUInt32)).length
    ∃ ptr address array v u t d ctor back call s start out finish ready endRows,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready endRows ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      endRows.pc = coreAMD64SignatureHashBase + 981 ∧
      readLE endRows.mem (writerContext + 96) 8 = word n ∧
      Core.Sha.Buffered endRows.mem writerContext
        ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take n) :=
  (reachModeOutputs_of_weight weight member ordered selected spent seq pk size same good last
    regular).witness scratch first second work one two rows

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
