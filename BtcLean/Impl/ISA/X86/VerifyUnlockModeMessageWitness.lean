import BtcLean.Impl.ISA.X86.VerifyUnlockModeMessageReach

/-!
  # A reached complete preimage

  The witness records every chosen reply and each measured state.

  Checked claims:
  * Any private reply choices reach the complete original signing message.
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

/-- The writer choices from both loops and the two final calls
select a single trace to the SHA receiver. -/
theorem ModeMessageThrough.witness {next : State → State → State → Prop}
    (run : ModeMessageThrough method tx i input coin hash sig pub size next)
    (scratch first second : Memory) (work : Nat → Fin 5 → Memory) (one two : Memory)
    (rows : Nat → Fin 4 → Memory) (lock tag : Memory) :
    ∃ ptr address array v u t d ctor back call s start out finish ready endRows message,
      ModeWritten method tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s ∧
      ModeCountWritten method tx i hash sig.data s start out first second ∧
      ModeInputsWritten method tx.body i coin hash sig.data size work out finish ∧
      ModeOutputCount method tx.body i coin hash sig.data size finish ready one two ∧
      ModeOutputsWritten method tx.body i coin hash sig.data size rows ready endRows ∧
      ModeTrailerWritten method tx.body i coin hash sig.data size endRows message lock tag ∧
      next d endRows message := by
  obtain ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, ready,
      endRows, version, count, inputs, submitted, outputs, send⟩ :=
    ModeOutputsThrough.witness run scratch first second work one two rows
  obtain ⟨message, written, result⟩ := send lock tag
  exact ⟨ptr, address, array, v, u, t, d, ctor, back, call, s, start, out, finish, ready,
    endRows, message, version, count, inputs, submitted, outputs, written, result⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
