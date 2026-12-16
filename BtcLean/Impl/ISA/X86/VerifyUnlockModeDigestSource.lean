import BtcLean.Impl.ISA.X86.VerifyUnlockModeMessageWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockDigestSource

/-!
  # The common serializer frame and original IV

  The version, counts, two vectors and remaining fields lie in a
  single interval. This interval excludes the original IV.

  Checked claims:
  * All fields outside the existing frame remain available at Finalize.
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

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- All substitutions, nested scratch and the two final slots remain
inside the original 4944-byte interval. -/
theorem ModeTrailerWritten.serializer
    (h : ModeTrailerWritten method tx.body i coin hash signature size
      endRows message lock tag)
    (version : ModeWritten method tx i coin hash signature key ptr address array
      v u t d ctor back call scratch s)
    (count : ModeCountWritten method tx i hash signature s start out first second)
    (inputs : ModeInputsWritten method tx.body i coin hash signature size choices out finish)
    (outputCount : ModeOutputCount method tx.body i coin hash signature size finish ready one two)
    (outputs : ModeOutputsWritten method tx.body i coin hash signature size rows ready endRows) :
    SerializerFrame d.mem message.mem := by
  intro a n gap
  have outer : DisjointRead (scratchAt compactLink) 4896 a n :=
    gap.storeField 48 4896 (by decide)
  have prior : DisjointRead (scratchAt writerLink) 4832 a n :=
    gap.storeField 112 4832 (by decide)
  exact (h.frame.span _ _ outer).trans ((outputs.frame _ _ gap).trans
    ((outputCount.frame.span _ _ gap).trans ((inputs.frame _ _ outer).trans
      ((count.frame _ _ outer).trans (version.frame _ _ prior)))))

/-- The original signing transaction supplies the measured SHA
initialization words, disjoint from the full writer frame. -/
theorem SerializerFrame.modeIV (frame : SerializerFrame d.mem s.mem)
    (choice : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem := by
  let _ := Core.Legacy.caller tx i coin
  have iv := (choice.memory size bound).source.writerIV size
  exact Scan.Framed.mapped frame (separate (by decide) (by decide) (by decide)) iv

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
