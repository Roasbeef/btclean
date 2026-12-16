import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCountReach
import BtcLean.Impl.ISA.X86.VerifyUnlockModeInputsExample

/-!
  # A concrete output count path

  The count run and its reader use the actual state at +960.

  Checked claims:
  * Every choice of writer scratch yields a reached count state.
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

/-- The output count and each prior write can be recovered
together under any particular choices of writer scratch. -/
theorem ModeOutputCountThrough.witness {next : State → State → State → Prop}
    (run : ModeOutputCountThrough method tx i input coin hash sig pub size next)
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) (one two : Memory) :
    ∃ ptr address array v u t d ctor back call s start out finish ready,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      next d finish ready := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, version,
      count, inputs, send⟩ := ModeInputsThrough.witness run scratch first second work
  obtain ⟨ready, written, result⟩ := send one two
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, ready,
    version, count, inputs, written, result⟩

/-- Every regular weighted invocation reaches the linked output-count
return with the measured count and exact processed prefix. -/
theorem existsModeOutputCount_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) (one two : Memory) :
    let code := Spend.keyHashCode hash sig.data
    let n := (modeOutputBytes method tx.body i hash sig.data size 0).length
    ∃ ptr address array v u t d ctor back call s start out finish ready,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ready.pc = coreAMD64SignatureHashBase + outputResume method ∧
      readLE ready.mem (writerContext + 96) 8 = word n ∧
      Core.Sha.Buffered ready.mem writerContext
        ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take n) :=
  (reachModeOutputCount_of_weight weight member ordered selected spent seq pk size same good last
    regular).witness scratch first second work one two

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
